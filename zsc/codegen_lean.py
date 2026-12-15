"""Idiomatic Lean 4 Model, Stateful Transition Semantics & Proof Suite Generator for Zs-0.

Maps `.zs` 1-to-1 into Lean 4:
  - `BitVec 64` exact machine-word arithmetic and `Bool` refinement predicates (`abbrev`)
  - Pure loop-free helper functions as transparent `abbrev` definitions (for `bv_decide`)
  - All stateful, reference-using (`#` / `@`), loop-containing (`while`), and `ext fn`-calling
    functions as executable `MemState` state-transition functions (`Option (Ret × MemState)`)
  - Explicit Lean 4 theorem obligations for every `must(...)`, precondition call site,
    postcondition, loop invariant, UB safety guard, and `must(false)` unreachable branch.
"""

from __future__ import annotations
from typing import Callable, Dict, List, Optional, Set, Tuple
from .ast_nodes import (
    AssignStmt,
    BinaryExpr,
    BoolLit,
    CallExpr,
    ConstDecl,
    Expr,
    ExprStmt,
    ExtFnDecl,
    FnDecl,
    FnType,
    Ident,
    IfStmt,
    IndexExpr,
    IntLit,
    LetStmt,
    MemDecl,
    MustStmt,
    NamedType,
    PredDecl,
    RefType,
    ReturnStmt,
    Stmt,
    TypeExpr,
    UnaryExpr,
    WhileStmt,
)
from .sema import BOOL_TYPE, U64_TYPE, CheckedProgram, FnContract, ProofObligation, byte_view, free_idents

_BUILTIN_TYPE_TAGS: Dict[str, int] = {
    "u64": 1,
    "Word": 1,
    "bool": 2,
    "Type": 3,
}


class LeanEmitter:
    def __init__(
        self,
        checked: CheckedProgram,
        module_name: str = "ZsModule",
        import_prefix: str = "",
        source_label: Optional[str] = None,
        source_sha256: Optional[str] = None,
    ):
        self.checked = checked
        self.module_name = module_name
        self.import_prefix = import_prefix
        self.source_label = source_label.replace("\\", "/") if source_label else None
        self.source_sha256 = source_sha256
        self.emitted_pure_fns: Set[str] = set()
        self.stateful_fns: Set[str] = set()
        self.fuel_fns: Set[str] = set()
        self.ext_fns: Set[str] = {
            nm for nm, c in self.checked.fn_contracts.items() if c.is_ext
        }

        self.has_local_cells: bool = any(
            bool(c.referenced_locals) for c in self.checked.fn_contracts.values()
        )
        self.has_ext_fns: bool = any(
            c.is_ext for c in self.checked.fn_contracts.values()
        )
        self.has_ref_types: bool = self._program_uses_refs()
        self.has_mem_state: bool = (
            bool(self.checked.mems)
            or self.has_local_cells
            or self.has_ext_fns
            or self.has_ref_types
        )

        self._tmp_counter: int = 0
        self._cur_ref_locals: Set[str] = set()
        self._cur_fn_has_fuel: bool = False
        self._cur_fn_has_ext: bool = False

    def _fresh_id(self, prefix: str) -> str:
        n = self._tmp_counter
        self._tmp_counter += 1
        return f"__{prefix}_{n}"

    def _program_uses_refs(self) -> bool:
        for c in self.checked.fn_contracts.values():
            if any(isinstance(pt, RefType) for pt in c.param_phys_types):
                return True
            if isinstance(c.ret_phys_type, RefType):
                return True
            if any(isinstance(lt, RefType) for lt in c.local_phys_types.values()):
                return True
        return False

    def emit_spec(self) -> str:
        # Pre-classify which `FnDecl`s are pure `abbrev` vs stateful transitions
        fn_decls: List[FnDecl] = [
            d for d in self.checked.program.decls if isinstance(d, FnDecl)
        ]
        pure_defs: Dict[str, str] = {}
        for fn in fn_decls:
            c = self.checked.fn_contracts[fn.name]
            pdef = self._try_emit_pure_fn(fn, c)
            if pdef is not None:
                self.emitted_pure_fns.add(fn.name)
                pure_defs[fn.name] = pdef
            else:
                self.stateful_fns.add(fn.name)
                if self._stmts_have_while(fn.body):
                    self.fuel_fns.add(fn.name)

        if self.stateful_fns:
            self.has_mem_state = True

        # Propagate fuel and `ext` dependency across call / `#fn` reference graph
        changed = True
        while changed:
            changed = False
            for fn in fn_decls:
                if fn.name in self.stateful_fns and fn.name not in self.fuel_fns:
                    callees = self._stmts_direct_callees(fn.body)
                    if any(cal in self.fuel_fns for cal in callees):
                        self.fuel_fns.add(fn.name)
                        changed = True
                if fn.name in self.stateful_fns and fn.name not in self.ext_fns:
                    refs = self._stmts_callees_or_fn_refs(fn.body)
                    if any(cal in self.ext_fns for cal in refs):
                        self.ext_fns.add(fn.name)
                        changed = True

        needs_exec_step = any(
            self._stmts_need_exec_step(fn.body)
            for fn in fn_decls
            if fn.name in self.stateful_fns
        )

        lines: List[str] = [
            f"/- Auto-generated Lean 4 formal model, stateful semantics, and proof obligations for `{self.module_name}`.",
            "   Every `must(...)`, contract boundary, and UB-safety check in `.zs` becomes",
            "   an explicit Lean 4 theorem obligation below. -/",
        ]
        if self.source_label or self.source_sha256:
            lines.append("/- @generated by zsc — DO NOT EDIT")
            if self.source_label:
                lines.append(f"   source : {self.source_label}")
            if self.source_sha256:
                lines.append(f"   sha256 : {self.source_sha256}")
            lines.append("-/")
        for imp_mod in self.checked.imported_modules:
            lines.append(f"import Gen.{imp_mod.module_name}")
        lines.extend(
            [
                "",
                f"namespace {self.module_name}",
                "",
                "set_option linter.unusedVariables false",
                "",
                "abbrev Word := BitVec 64",
                "",
            ]
        )

        if self.has_mem_state:
            lines.extend(
                [
                    "/-- First-class functional lens for Zs `#` / `@` references (`u64#`). -/",
                    "structure MemRef (M : Type) (α : Type) where",
                    "  get : M → α",
                    "  set : M → α → M",
                    "",
                ]
            )

        if needs_exec_step:
            lines.extend(
                [
                    "/-- Structured control-flow outcome for join-points and fuel-bounded loops. -/",
                    "inductive ExecStep (R : Type) (S : Type) where",
                    "  | next : S → ExecStep R S",
                    "  | done : R → ExecStep R S",
                    "",
                ]
            )

        # Constants (`abbrev` so `bv_decide` and `simp` unfold transparently to `BitVec 64` literals)
        for d in self.checked.program.decls:
            if isinstance(d, ConstDecl):
                lt = self._lean_type(self.checked.consts[d.name][0])
                lines.append(f"abbrev {d.name} : {lt} := {self._emit_expr(d.value)}")
        if self.checked.consts:
            lines.append("")

        # Memory array model (pure functional map `Word -> elem` + local `#x` cell store when needed)
        if self.has_mem_state:
            lines.append("/-- Contiguous module memory state record. -/")
            lines.append("structure MemState where")
            if not self.checked.mems and not self.has_local_cells:
                lines.append("  _unit : Unit := ()")
            for m in self.checked.mems.values():
                et = self._lean_type(m.elem_type)
                lines.append(f"  {m.name} : Word → {et}")
            if self.has_local_cells:
                lines.append("  _cells : Nat → Word := fun _ => (0#64)")
                lines.append("  _next_cell : Nat := 0")
            lines.append("")

            for m in self.checked.mems.values():
                et = self._lean_type(m.elem_type)
                lines.extend(
                    [
                        f"@[simp] def MemState.set_{m.name} (m : MemState) (idx : Word) (val : {et}) : MemState :=",
                        f"  {{ m with {m.name} := fun i => if i == idx then val else m.{m.name} i }}",
                        "",
                        f"@[simp] def MemState.ref_{m.name} (idx : Word) : MemRef MemState {et} :=",
                        f"  {{ get := fun m => m.{m.name} idx, set := fun m v => m.set_{m.name} idx v }}",
                        "",
                    ]
                )

            if any(byte_view(pt) for fc in self.checked.fn_contracts.values() for pt in fc.param_phys_types):
                lines.extend([
                    "structure ByteSlice where",
                    "  get : MemState → Word → Option Word",
                    "",
                    "structure MutByteSlice extends ByteSlice where",
                    "  set : MemState → Word → Word → Option MemState",
                    "",
                ])
                for m in self.checked.mems.values():
                    if m.is_byte:
                        lines.extend([
                            f"def MemState.slice_{m.name} (off len : Word) : MutByteSlice :=",
                            f"  {{ get := fun m i => if i < len then some (m.{m.name} (off + i) &&& (255#64)) else none",
                            f"    set := fun m i v => if i < len && v < 256 then some (m.set_{m.name} (off + i) v) else none }}",
                            "",
                        ])

            total_host_fields = len(self.checked.mems) + (
                2 if self.has_local_cells else (1 if not self.checked.mems else 0)
            )
            for imp_mod in self.checked.imported_modules:
                imp_em = LeanEmitter(imp_mod.checked, f"Gen.{imp_mod.module_name}")
                for imp_d in imp_mod.checked.program.decls:
                    if isinstance(imp_d, FnDecl):
                        imp_c = imp_mod.checked.fn_contracts[imp_d.name]
                        if imp_em._try_emit_pure_fn(imp_d, imp_c) is not None:
                            imp_em.emitted_pure_fns.add(imp_d.name)
                        else:
                            imp_em.stateful_fns.add(imp_d.name)
                if imp_em.stateful_fns:
                    imp_em.has_mem_state = True
                if imp_em.has_mem_state:
                    dep_mem_ty = f"Gen.{imp_mod.module_name}.MemState"
                    if not imp_mod.checked.mems and not imp_em.has_local_cells:
                        lines.extend(
                            [
                                f"@[simp] def MemState.to{imp_mod.module_name} (_m : MemState) : {dep_mem_ty} :=",
                                "  { _unit := () }",
                                "",
                                f"@[simp] def MemState.with{imp_mod.module_name} (m : MemState) (_sub : {dep_mem_ty}) : MemState :=",
                                "  m",
                                "",
                            ]
                        )
                    else:
                        proj_assigns = [f"{mn} := m.{mn}" for mn in imp_mod.checked.mems]
                        inj_assigns = [f"{mn} := sub.{mn}" for mn in imp_mod.checked.mems]
                        if imp_em.has_local_cells:
                            proj_assigns.extend(["_cells := m._cells", "_next_cell := m._next_cell"])
                            inj_assigns.extend(["_cells := sub._cells", "_next_cell := sub._next_cell"])
                        if len(inj_assigns) >= total_host_fields:
                            inj_body = f"  {{ {', '.join(inj_assigns)} }}"
                        else:
                            inj_body = f"  {{ m with {', '.join(inj_assigns)} }}"
                        lines.extend(
                            [
                                f"@[simp] def MemState.to{imp_mod.module_name} (m : MemState) : {dep_mem_ty} :=",
                                f"  {{ {', '.join(proj_assigns)} }}",
                                "",
                                f"@[simp] def MemState.with{imp_mod.module_name} (m : MemState) (sub : {dep_mem_ty}) : MemState :=",
                                inj_body,
                                "",
                            ]
                        )

        if self.has_ext_fns:
            lines.append("/-- External hardware / assembly hook environment (`ext fn` boundary). -/")
            lines.append("structure ExtEnv where")
            for d in self.checked.program.decls:
                if isinstance(d, ExtFnDecl):
                    ec = self.checked.fn_contracts[d.name]
                    pts = ["MemState"] + [
                        self._exec_type(pt) for pt in ec.param_phys_types
                    ]
                    rt = self._exec_type(ec.ret_phys_type)
                    dom = " → ".join(pts)
                    lines.append(f"  {d.name} : {dom} → ({rt} × MemState)")
            lines.append("")

        # Predicates (`abbrev` so `bv_decide` and `simp` unfold predicates transparently)
        for d in self.checked.program.decls:
            if isinstance(d, PredDecl):
                params_s = " ".join(
                    f"({p.name} : {self._lean_type(self._param_phys(p.type_ann))})"
                    for p in d.params
                )
                lines.append(f"abbrev {d.name} {params_s} : Bool :=")
                lines.append(f"  {self._emit_expr(d.body)}")
                lines.append("")

        # Emit EVERY function in declaration order: pure `abbrev` or stateful `MemState` transition `def`
        for d in self.checked.program.decls:
            if isinstance(d, FnDecl):
                c = self.checked.fn_contracts[d.name]
                fn_lbl = (
                    c.source_file.replace("\\", "/")
                    if c.source_file
                    else self.source_label
                )
                if fn_lbl and d.span.line > 0:
                    lines.append(f"-- @zs-span {fn_lbl}:{d.span.line}:{d.span.col} fn {d.name}")
                if d.name in pure_defs:
                    lines.append(pure_defs[d.name])
                    lines.append("")
                else:
                    lines.append(self._emit_stateful_fn(d, c))
                    lines.append("")

        # Proof Obligations (`Prop` definitions + bundled `ProofSuite` record)
        all_obs: List[ProofObligation] = []
        for c in self.checked.fn_contracts.values():
            all_obs.extend(c.obligations)

        lines.append("/- =========================================================================")
        lines.append("   Extracted Proof Obligations (`must`, Preconditions, Postconditions, UB-Free)")
        lines.append("   ========================================================================= -/")
        lines.append("")

        for ob in all_obs:
            c = self.checked.fn_contracts[ob.fn_name]
            if self.source_label and ob.span.line > 0:
                lines.append(
                    f"-- @zs-span {self.source_label}:{ob.span.line}:{ob.span.col} [{ob.kind}] {ob.id}"
                )
            lines.append(f"/-- [{ob.kind}] at {ob.span}: {ob.description} -/")
            lines.append(self._emit_obligation_prop(ob, c))
            lines.append("")

        lines.append("/-- Complete module proof gate: every obligation must be inhabited without `sorry`. -/")
        lines.append("structure ProofSuite : Prop where")
        if not self.checked.imported_modules and not all_obs:
            lines.append("  trivial_gate : True")
        else:
            for imp_mod in self.checked.imported_modules:
                lines.append(
                    f"  dep_{imp_mod.module_name}_verified : Gen.{imp_mod.module_name}.ProofSuite"
                )
            for ob in all_obs:
                lines.append(f"  {ob.id}_holds : {ob.id}_Prop")
        lines.append("")
        lines.append(f"end {self.module_name}")
        return "\n".join(lines) + "\n"

    def emit_proof_template(self) -> str:
        # Run spec classification pass so `emitted_pure_fns` is populated identically
        for d in self.checked.program.decls:
            if isinstance(d, FnDecl):
                c = self.checked.fn_contracts[d.name]
                if self._try_emit_pure_fn(d, c) is not None:
                    self.emitted_pure_fns.add(d.name)

        all_obs: List[ProofObligation] = []
        for c in self.checked.fn_contracts.values():
            all_obs.extend(c.obligations)

        imp_mod = f"{self.import_prefix}{self.module_name}"
        use_zensin_tactics = self.import_prefix.startswith("Zensin.")
        lines: List[str] = [
            f"/- Companion Lean 4 Proof Suite for `{self.module_name}`.",
            "   Verified by the Lean 4 kernel (`lake build`) and `#print axioms` gate in `zsc audit`. -/",
            "import Std.Tactic.BVDecide",
        ]
        if use_zensin_tactics:
            lines.append("import Zensin.Tactics")
        lines.extend(
            [
                f"import {imp_mod}",
                "",
                f"namespace {self.module_name}Proofs",
                f"open {self.module_name}",
            ]
        )
        if use_zensin_tactics:
            lines.append("open Zensin.Tactics")
        lines.append("")

        if not use_zensin_tactics:
            lines.extend(
                [
                    "macro \"zs_discharge\" : tactic =>",
                    "  `(tactic| (",
                    "    intros",
                    "    first | assumption | bv_decide | simp_all))",
                    "",
                ]
            )

        for ob in all_obs:
            lines.append(f"/-- Discharges [{ob.kind}] ({ob.span}): {ob.description} -/")
            lines.append(f"theorem {ob.id}_proof : {ob.id}_Prop := by")
            lines.append("  zs_discharge")
            lines.append("")

        lines.append(f"theorem verified_module : {self.module_name}.ProofSuite where")
        if not all_obs:
            lines.append("  trivial_gate := True.intro")
        else:
            for ob in all_obs:
                lines.append(f"  {ob.id}_holds := {ob.id}_proof")
        lines.append("")
        lines.append(f"end {self.module_name}Proofs")
        return "\n".join(lines) + "\n"

    # -----------------------------------------------------------------------
    # Type Lowering (Pure Spec Types vs Stateful Execution Types)
    # -----------------------------------------------------------------------

    def _param_phys(self, t: Optional[TypeExpr]) -> TypeExpr:
        if t is None:
            return U64_TYPE
        if isinstance(t, NamedType) and t.name in self.checked.preds:
            first = self.checked.preds[t.name].params[0].type_ann
            return self._param_phys(first)
        return t

    def _lean_type(self, t: Optional[TypeExpr]) -> str:
        if t is None:
            return "Unit"
        if isinstance(t, NamedType):
            if t.name in ("u64", "Word"):
                return "Word"
            if t.name == "bool":
                return "Bool"
            if t.name == "Type":
                return "Nat"
            if t.name in self.checked.preds:
                return self._lean_type(self._param_phys(t))
        if isinstance(t, RefType):
            if isinstance(t.target, FnType):
                pts = " → ".join(self._lean_type(pt) for pt in t.target.param_types) or "Unit"
                rt = self._lean_type(t.target.return_type)
                return f"({pts} → {rt})"
            return self._lean_type(t.target)
        return "Word"

    def _exec_type(self, t: Optional[TypeExpr]) -> str:
        if isinstance(t, NamedType) and t.name in ("bytes", "mut_bytes"):
            return "ByteSlice" if t.name == "bytes" else "MutByteSlice"
        if t is None:
            return "Unit"
        if isinstance(t, NamedType):
            if t.name in ("u64", "Word"):
                return "Word"
            if t.name == "bool":
                return "Bool"
            if t.name == "Type":
                return "Nat"
            if t.name in self.checked.preds:
                return self._exec_type(self._param_phys(t))
        if isinstance(t, RefType):
            if isinstance(t.target, FnType):
                pts = ["MemState"] + [
                    self._exec_type(self._param_phys(pt))
                    for pt in t.target.param_types
                ]
                rt = self._exec_type(
                    self._param_phys(t.target.return_type)
                    if t.target.return_type is not None
                    else None
                )
                dom = " → ".join(pts)
                return f"({dom} → Option ({rt} × MemState))"
            inner = self._exec_type(self._param_phys(t.target))
            return f"(MemRef MemState {inner})"
        return "Word"

    def _default_exec_val(self, t: Optional[TypeExpr]) -> str:
        if t is None:
            return "()"
        if isinstance(t, NamedType):
            if t.name == "bool":
                return "false"
            if t.name == "Type":
                return "0"
            if t.name in self.checked.preds:
                return self._default_exec_val(self._param_phys(t))
            return "(0#64)"
        if isinstance(t, RefType):
            if isinstance(t.target, FnType):
                n_args = 1 + len(t.target.param_types)
                underscores = " ".join("_" for _ in range(n_args))
                return f"(fun {underscores} => none)"
            inner_def = self._default_exec_val(self._param_phys(t.target))
            return f"{{ get := fun _ => {inner_def}, set := fun m _ => m }}"
        return "(0#64)"

    # -----------------------------------------------------------------------
    # Pure Function Lowering (`abbrev`)
    # -----------------------------------------------------------------------

    def _try_emit_pure_fn(self, fn: FnDecl, c: FnContract) -> Optional[str]:
        if c.reads_mem or c.writes_mem or c.referenced_locals or c.indirect_calls:
            return None
        if any(isinstance(pt, RefType) for pt in c.param_phys_types):
            return None
        if isinstance(c.ret_phys_type, RefType):
            return None
        if self._stmts_have_while(fn.body):
            return None
        callees = self._stmts_direct_callees(fn.body)
        if any(cal not in self.emitted_pure_fns for cal in callees):
            return None
        body_s = self._try_emit_pure_stmts(fn.body, indent=1)
        if body_s is None:
            return None
        params_s = " ".join(
            f"({p.name} : {self._lean_type(pt)})"
            for p, pt in zip(fn.params, c.param_phys_types)
        )
        ret_s = self._lean_type(c.ret_phys_type)
        header = (
            f"abbrev {fn.name} {params_s} : {ret_s} :="
            if params_s
            else f"abbrev {fn.name} : {ret_s} :="
        )
        return f"{header}\n{body_s}"

    def _try_emit_pure_stmts(self, stmts: Tuple[Stmt, ...], indent: int) -> Optional[str]:
        pad = "  " * indent
        if not stmts:
            return f"{pad}()"
        first, rest = stmts[0], stmts[1:]
        if isinstance(first, MustStmt):
            if first.expr == BoolLit(False):
                return None
            return self._try_emit_pure_stmts(rest, indent)
        if isinstance(first, LetStmt) and first.init is not None:
            if isinstance(first.type_ann, RefType):
                return None
            rest_s = self._try_emit_pure_stmts(rest, indent)
            if rest_s is None:
                return None
            return f"{pad}let {first.name} := {self._emit_expr(first.init)}\n{rest_s}"
        if isinstance(first, ReturnStmt):
            if first.value is None:
                return f"{pad}()"
            return f"{pad}{self._emit_expr(first.value)}"
        if isinstance(first, IfStmt):
            if first.else_body and not rest:
                t_s = self._try_emit_pure_stmts(first.then_body, indent + 1)
                e_s = self._try_emit_pure_stmts(first.else_body, indent + 1)
                if t_s is None or e_s is None:
                    return None
                return f"{pad}if {self._emit_expr(first.cond)} = true then\n{t_s}\n{pad}else\n{e_s}"
            if not first.else_body and rest and self._branch_always_returns(first.then_body):
                t_s = self._try_emit_pure_stmts(first.then_body, indent + 1)
                e_s = self._try_emit_pure_stmts(rest, indent + 1)
                if t_s is None or e_s is None:
                    return None
                return f"{pad}if {self._emit_expr(first.cond)} = true then\n{t_s}\n{pad}else\n{e_s}"
        return None

    # -----------------------------------------------------------------------
    # Stateful Function Lowering (`MemState -> ... -> Option (Ret × MemState)`)
    # -----------------------------------------------------------------------

    def _emit_stateful_fn(self, fn: FnDecl, c: FnContract) -> str:
        self._tmp_counter = 0
        self._cur_ref_locals = set(c.referenced_locals)
        self._cur_fn_has_fuel = fn.name in self.fuel_fns
        self._cur_fn_has_ext = fn.name in self.ext_fns

        binders: List[str] = []
        if self._cur_fn_has_ext:
            binders.append("(ext : ExtEnv)")
        binders.append("(mem : MemState)")
        for p, pt in zip(fn.params, c.param_phys_types):
            binders.append(f"({p.name} : {self._exec_type(pt)})")
        if self._cur_fn_has_fuel:
            binders.append("(fuel : Nat := 1024)")

        ret_exec = self._exec_type(c.ret_phys_type)
        ret_pair = f"({ret_exec} × MemState)"
        header = f"def {fn.name} {' '.join(binders)} : Option {ret_pair} :="

        # Initial in-scope locals (parameters that might be reassigned or referenced)
        in_scope: List[Tuple[str, Optional[TypeExpr]]] = []
        prefix_lines: List[str] = []
        for p, pt in zip(fn.params, c.param_phys_types):
            if p.name in self._cur_ref_locals:
                cell_v = f"{p.name}_cell"
                ref_v = f"{p.name}_ref"
                et = self._exec_type(pt)
                prefix_lines.extend(
                    [
                        f"  let {cell_v} : Nat := mem._next_cell",
                        f"  let {ref_v} : MemRef MemState {et} :=",
                        f"    {{ get := fun m => m._cells {cell_v}",
                        f"    , set := fun m v => {{ m with _cells := fun k => if k == {cell_v} then v else m._cells k }} }}",
                        f"  let mem : MemState := {{ ({ref_v}.set mem {p.name}) with _next_cell := {cell_v} + 1 }}",
                    ]
                )
            else:
                in_scope.append((p.name, pt))

        def top_k(indent: int) -> str:
            pad = "  " * indent
            if c.ret_phys_type is None:
                return f"{pad}some ((), mem)"
            return f"{pad}none"

        body_s = self._emit_exec_stmts(
            fn.body,
            c=c,
            in_scope=in_scope,
            ret_pair=ret_pair,
            indent=1,
            fuel_var="fuel",
            on_fallthrough=top_k,
        )
        if prefix_lines:
            return "\n".join([header] + prefix_lines + [body_s])
        return f"{header}\n{body_s}"

    def _emit_exec_stmts(
        self,
        stmts: Tuple[Stmt, ...],
        c: FnContract,
        in_scope: List[Tuple[str, Optional[TypeExpr]]],
        ret_pair: str,
        indent: int,
        fuel_var: str,
        on_fallthrough: Callable[[int], str],
    ) -> str:
        pad = "  " * indent
        if not stmts:
            return on_fallthrough(indent)

        first, rest = stmts[0], stmts[1:]

        if isinstance(first, MustStmt):
            if first.expr == BoolLit(False):
                return f"{pad}none"
            return self._emit_exec_expr(
                first.expr,
                indent,
                fuel_var,
                lambda cond_s, ind: (
                    f"{'  ' * ind}if !({cond_s} = true) then none else\n"
                    + self._emit_exec_stmts(
                        rest, c, in_scope, ret_pair, ind, fuel_var, on_fallthrough
                    )
                ),
            )

        if isinstance(first, LetStmt):
            pt = c.local_phys_types.get(
                first.name,
                self._param_phys(first.type_ann) if first.type_ann is not None else U64_TYPE,
            )
            lt = self._exec_type(pt)

            def bind_let(val_s: str, ind: int) -> str:
                p = "  " * ind
                if first.name in self._cur_ref_locals:
                    cell_v = f"{first.name}_cell"
                    ref_v = f"{first.name}_ref"
                    lines = [
                        f"{p}let {cell_v} : Nat := mem._next_cell",
                        f"{p}let {ref_v} : MemRef MemState {lt} :=",
                        f"{p}  {{ get := fun m => m._cells {cell_v}",
                        f"{p}  , set := fun m v => {{ m with _cells := fun k => if k == {cell_v} then v else m._cells k }} }}",
                        f"{p}let mem : MemState := {{ ({ref_v}.set mem {val_s}) with _next_cell := {cell_v} + 1 }}",
                    ]
                    next_s = self._emit_exec_stmts(
                        rest, c, in_scope, ret_pair, ind, fuel_var, on_fallthrough
                    )
                    return "\n".join(lines + [next_s])
                else:
                    new_scope = list(in_scope) + [(first.name, pt)]
                    next_s = self._emit_exec_stmts(
                        rest, c, new_scope, ret_pair, ind, fuel_var, on_fallthrough
                    )
                    return f"{p}let {first.name} : {lt} := {val_s}\n{next_s}"

            if first.init is None:
                return bind_let(self._default_exec_val(pt), indent)
            return self._emit_exec_expr(first.init, indent, fuel_var, bind_let)

        if isinstance(first, AssignStmt):
            tgt = first.target
            if isinstance(tgt, Ident):
                pt = c.local_phys_types.get(tgt.name, U64_TYPE)
                lt = self._exec_type(pt)
                return self._emit_exec_expr(
                    first.value,
                    indent,
                    fuel_var,
                    lambda val_s, ind: (
                        (
                            f"{'  ' * ind}let mem : MemState := {tgt.name}_ref.set mem {val_s}\n"
                            if tgt.name in self._cur_ref_locals
                            else f"{'  ' * ind}let {tgt.name} : {lt} := {val_s}\n"
                        )
                        + self._emit_exec_stmts(
                            rest, c, in_scope, ret_pair, ind, fuel_var, on_fallthrough
                        )
                    ),
                )
            if isinstance(tgt, IndexExpr) and isinstance(tgt.base, Ident):
                arr_name = tgt.base.name
                return self._emit_exec_expr(
                    self.checked.slot_index(tgt),
                    indent,
                    fuel_var,
                    lambda idx_s, ind1: self._emit_exec_expr(
                        first.value,
                        ind1,
                        fuel_var,
                        lambda val_s, ind2: (
                            f"{'  ' * ind2}let mem : MemState := mem.set_{arr_name} {idx_s} {val_s}\n"
                            + self._emit_exec_stmts(
                                rest, c, in_scope, ret_pair, ind2, fuel_var, on_fallthrough
                            )
                        ),
                    ),
                )
            if isinstance(tgt, UnaryExpr) and tgt.op == "@":
                return self._emit_exec_expr(
                    tgt.operand,
                    indent,
                    fuel_var,
                    lambda ptr_s, ind1: self._emit_exec_expr(
                        first.value,
                        ind1,
                        fuel_var,
                        lambda val_s, ind2: (
                            f"{'  ' * ind2}let mem : MemState := ({ptr_s}).set mem {val_s}\n"
                            + self._emit_exec_stmts(
                                rest, c, in_scope, ret_pair, ind2, fuel_var, on_fallthrough
                            )
                        ),
                    ),
                )

        if isinstance(first, ExprStmt):
            return self._emit_exec_expr(
                first.expr,
                indent,
                fuel_var,
                lambda _unused, ind: self._emit_exec_stmts(
                    rest, c, in_scope, ret_pair, ind, fuel_var, on_fallthrough
                ),
            )

        if isinstance(first, ReturnStmt):
            if first.value is None:
                return f"{pad}some ((), mem)"
            return self._emit_exec_expr(
                first.value,
                indent,
                fuel_var,
                lambda val_s, ind: f"{'  ' * ind}some ({val_s}, mem)",
            )

        if isinstance(first, IfStmt):
            # Case 1: Tail `if / else` (no remaining statements in this block)
            if not rest:
                return self._emit_exec_expr(
                    first.cond,
                    indent,
                    fuel_var,
                    lambda cond_s, ind: (
                        f"{'  ' * ind}if {cond_s} = true then\n"
                        + self._emit_exec_stmts(
                            first.then_body,
                            c,
                            in_scope,
                            ret_pair,
                            ind + 1,
                            fuel_var,
                            on_fallthrough,
                        )
                        + f"\n{'  ' * ind}else\n"
                        + self._emit_exec_stmts(
                            first.else_body,
                            c,
                            in_scope,
                            ret_pair,
                            ind + 1,
                            fuel_var,
                            on_fallthrough,
                        )
                    ),
                )

            # Case 2: Early-return guard `if cond { ...; return ... }` with no `else`
            if not first.else_body and self._branch_always_returns(first.then_body):
                return self._emit_exec_expr(
                    first.cond,
                    indent,
                    fuel_var,
                    lambda cond_s, ind: (
                        f"{'  ' * ind}if {cond_s} = true then\n"
                        + self._emit_exec_stmts(
                            first.then_body,
                            c,
                            in_scope,
                            ret_pair,
                            ind + 1,
                            fuel_var,
                            lambda i_dead: f"{'  ' * i_dead}none",
                        )
                        + f"\n{'  ' * ind}else\n"
                        + self._emit_exec_stmts(
                            rest,
                            c,
                            in_scope,
                            ret_pair,
                            ind + 1,
                            fuel_var,
                            on_fallthrough,
                        )
                    ),
                )

            # Case 3: Both branches unconditionally return/abort (`rest` is dead)
            if first.else_body and self._branch_always_returns(first.then_body) and self._branch_always_returns(first.else_body):
                return self._emit_exec_expr(
                    first.cond,
                    indent,
                    fuel_var,
                    lambda cond_s, ind: (
                        f"{'  ' * ind}if {cond_s} = true then\n"
                        + self._emit_exec_stmts(
                            first.then_body,
                            c,
                            in_scope,
                            ret_pair,
                            ind + 1,
                            fuel_var,
                            lambda i_dead: f"{'  ' * i_dead}none",
                        )
                        + f"\n{'  ' * ind}else\n"
                        + self._emit_exec_stmts(
                            first.else_body,
                            c,
                            in_scope,
                            ret_pair,
                            ind + 1,
                            fuel_var,
                            lambda i_dead: f"{'  ' * i_dead}none",
                        )
                    ),
                )

            # Case 4: Fall-through `if / else` joining into `rest` via `ExecStep`
            mutated = self._assigned_vars(first.then_body) | self._assigned_vars(first.else_body)
            carried = [
                (vn, vt) for (vn, vt) in in_scope if vn in mutated
            ]
            state_ty = self._state_tuple_type(carried)
            state_val = self._state_tuple_expr(carried)
            state_pat = self._state_tuple_pat(carried)

            def emit_if_join(cond_s: str, ind: int) -> str:
                p = "  " * ind
                step_k = lambda i_end: f"{'  ' * i_end}some (ExecStep.next {state_val})"
                then_s = self._emit_exec_block_as_step(
                    first.then_body, c, in_scope, ret_pair, state_ty, ind + 2, fuel_var, step_k
                )
                else_s = self._emit_exec_block_as_step(
                    first.else_body, c, in_scope, ret_pair, state_ty, ind + 2, fuel_var, step_k
                )
                rest_s = self._emit_exec_stmts(
                    rest, c, in_scope, ret_pair, ind + 1, fuel_var, on_fallthrough
                )
                return "\n".join(
                    [
                        f"{p}match (",
                        f"{p}  if {cond_s} = true then",
                        then_s,
                        f"{p}  else",
                        else_s,
                        f"{p}) with",
                        f"{p}| none => none",
                        f"{p}| some (ExecStep.done __ret) => some __ret",
                        f"{p}| some (ExecStep.next {state_pat}) =>",
                        rest_s,
                    ]
                )

            return self._emit_exec_expr(first.cond, indent, fuel_var, emit_if_join)

        if isinstance(first, WhileStmt):
            loop_fn = self._fresh_id("loop")
            next_fuel = self._fresh_id("fuel")
            mutated = self._assigned_vars(first.body)
            carried = [
                (vn, vt) for (vn, vt) in in_scope if vn in mutated
            ]
            state_ty = self._state_tuple_type(carried)
            state_val = self._state_tuple_expr(carried)
            state_pat = self._state_tuple_pat(carried)

            ext_param = ["(ext : ExtEnv)"] if self._cur_fn_has_ext else []
            ext_arg_l = ["ext"] if self._cur_fn_has_ext else []
            loop_params = (
                [f"({next_fuel}_in : Nat)"]
                + ext_param
                + ["(mem : MemState)"]
                + [f"({vn} : {self._exec_type(vt)})" for (vn, vt) in carried]
            )
            loop_args_init = " ".join([fuel_var] + ext_arg_l + ["mem"] + [vn for (vn, _) in carried])
            loop_args_rec = " ".join([next_fuel] + ext_arg_l + ["mem"] + [vn for (vn, _) in carried])

            step_k = lambda i_end: f"{'  ' * i_end}some (ExecStep.next {state_val})"
            body_step_s = self._emit_exec_block_as_step(
                first.body, c, in_scope, ret_pair, state_ty, indent + 4, next_fuel, step_k
            )

            def loop_cond_cont(cond_s: str, ind_c: int) -> str:
                pc = "  " * ind_c
                return "\n".join(
                    [
                        f"{pc}if {cond_s} = true then",
                        f"{pc}  match (",
                        body_step_s,
                        f"{pc}  ) with",
                        f"{pc}  | none => none",
                        f"{pc}  | some (ExecStep.done __ret) => some (ExecStep.done __ret)",
                        f"{pc}  | some (ExecStep.next {state_pat}) => {loop_fn} {loop_args_rec}",
                        f"{pc}else",
                        f"{pc}  some (ExecStep.next {state_val})",
                    ]
                )

            cond_check_s = self._emit_exec_expr(
                first.cond, indent + 3, next_fuel, loop_cond_cont
            )
            rest_s = self._emit_exec_stmts(
                rest, c, in_scope, ret_pair, indent + 1, fuel_var, on_fallthrough
            )

            return "\n".join(
                [
                    f"{pad}let rec {loop_fn} {' '.join(loop_params)} : Option (ExecStep {ret_pair} {state_ty}) :=",
                    f"{pad}  match {next_fuel}_in with",
                    f"{pad}  | 0 => none",
                    f"{pad}  | {next_fuel} + 1 =>",
                    cond_check_s,
                    f"{pad}match {loop_fn} {loop_args_init} with",
                    f"{pad}| none => none",
                    f"{pad}| some (ExecStep.done __ret) => some __ret",
                    f"{pad}| some (ExecStep.next {state_pat}) =>",
                    rest_s,
                ]
            )

        return on_fallthrough(indent)

    def _emit_exec_block_as_step(
        self,
        stmts: Tuple[Stmt, ...],
        c: FnContract,
        in_scope: List[Tuple[str, Optional[TypeExpr]]],
        ret_pair: str,
        outer_state_ty: str,
        indent: int,
        fuel_var: str,
        on_fallthrough: Callable[[int], str],
    ) -> str:
        """Emits a block whose early `return`s are wrapped in `ExecStep.done`."""
        raw = self._emit_exec_stmts_step_mode(
            stmts, c, in_scope, ret_pair, outer_state_ty, indent, fuel_var, on_fallthrough
        )
        return raw

    def _emit_exec_stmts_step_mode(
        self,
        stmts: Tuple[Stmt, ...],
        c: FnContract,
        in_scope: List[Tuple[str, Optional[TypeExpr]]],
        ret_pair: str,
        outer_state_ty: str,
        indent: int,
        fuel_var: str,
        on_fallthrough: Callable[[int], str],
    ) -> str:
        """Identical to `_emit_exec_stmts`, except `ReturnStmt` wraps in `ExecStep.done`."""
        pad = "  " * indent
        if not stmts:
            return on_fallthrough(indent)

        first, rest = stmts[0], stmts[1:]

        if isinstance(first, ReturnStmt):
            if first.value is None:
                return f"{pad}some (ExecStep.done ((), mem))"
            return self._emit_exec_expr(
                first.value,
                indent,
                fuel_var,
                lambda val_s, ind: f"{'  ' * ind}some (ExecStep.done ({val_s}, mem))",
            )

        if isinstance(first, MustStmt):
            if first.expr == BoolLit(False):
                return f"{pad}none"
            return self._emit_exec_expr(
                first.expr,
                indent,
                fuel_var,
                lambda cond_s, ind: (
                    f"{'  ' * ind}if !({cond_s} = true) then none else\n"
                    + self._emit_exec_stmts_step_mode(
                        rest, c, in_scope, ret_pair, outer_state_ty, ind, fuel_var, on_fallthrough
                    )
                ),
            )

        if isinstance(first, LetStmt):
            pt = c.local_phys_types.get(
                first.name,
                self._param_phys(first.type_ann) if first.type_ann is not None else U64_TYPE,
            )
            lt = self._exec_type(pt)

            def bind_let(val_s: str, ind: int) -> str:
                p = "  " * ind
                if first.name in self._cur_ref_locals:
                    cell_v = f"{first.name}_cell"
                    ref_v = f"{first.name}_ref"
                    lines = [
                        f"{p}let {cell_v} : Nat := mem._next_cell",
                        f"{p}let {ref_v} : MemRef MemState {lt} :=",
                        f"{p}  {{ get := fun m => m._cells {cell_v}",
                        f"{p}  , set := fun m v => {{ m with _cells := fun k => if k == {cell_v} then v else m._cells k }} }}",
                        f"{p}let mem : MemState := {{ ({ref_v}.set mem {val_s}) with _next_cell := {cell_v} + 1 }}",
                    ]
                    next_s = self._emit_exec_stmts_step_mode(
                        rest, c, in_scope, ret_pair, outer_state_ty, ind, fuel_var, on_fallthrough
                    )
                    return "\n".join(lines + [next_s])
                else:
                    new_scope = list(in_scope) + [(first.name, pt)]
                    next_s = self._emit_exec_stmts_step_mode(
                        rest, c, new_scope, ret_pair, outer_state_ty, ind, fuel_var, on_fallthrough
                    )
                    return f"{p}let {first.name} : {lt} := {val_s}\n{next_s}"

            if first.init is None:
                return bind_let(self._default_exec_val(pt), indent)
            return self._emit_exec_expr(first.init, indent, fuel_var, bind_let)

        if isinstance(first, AssignStmt):
            tgt = first.target
            if isinstance(tgt, Ident):
                pt = c.local_phys_types.get(tgt.name, U64_TYPE)
                lt = self._exec_type(pt)
                return self._emit_exec_expr(
                    first.value,
                    indent,
                    fuel_var,
                    lambda val_s, ind: (
                        (
                            f"{'  ' * ind}let mem : MemState := {tgt.name}_ref.set mem {val_s}\n"
                            if tgt.name in self._cur_ref_locals
                            else f"{'  ' * ind}let {tgt.name} : {lt} := {val_s}\n"
                        )
                        + self._emit_exec_stmts_step_mode(
                            rest, c, in_scope, ret_pair, outer_state_ty, ind, fuel_var, on_fallthrough
                        )
                    ),
                )
            if isinstance(tgt, IndexExpr) and isinstance(tgt.base, Ident):
                arr_name = tgt.base.name
                return self._emit_exec_expr(
                    self.checked.slot_index(tgt),
                    indent,
                    fuel_var,
                    lambda idx_s, ind1: self._emit_exec_expr(
                        first.value,
                        ind1,
                        fuel_var,
                        lambda val_s, ind2: (
                            f"{'  ' * ind2}let mem : MemState := mem.set_{arr_name} {idx_s} {val_s}\n"
                            + self._emit_exec_stmts_step_mode(
                                rest, c, in_scope, ret_pair, outer_state_ty, ind2, fuel_var, on_fallthrough
                            )
                        ),
                    ),
                )
            if isinstance(tgt, UnaryExpr) and tgt.op == "@":
                return self._emit_exec_expr(
                    tgt.operand,
                    indent,
                    fuel_var,
                    lambda ptr_s, ind1: self._emit_exec_expr(
                        first.value,
                        ind1,
                        fuel_var,
                        lambda val_s, ind2: (
                            f"{'  ' * ind2}let mem : MemState := ({ptr_s}).set mem {val_s}\n"
                            + self._emit_exec_stmts_step_mode(
                                rest, c, in_scope, ret_pair, outer_state_ty, ind2, fuel_var, on_fallthrough
                            )
                        ),
                    ),
                )

        if isinstance(first, ExprStmt):
            return self._emit_exec_expr(
                first.expr,
                indent,
                fuel_var,
                lambda _unused, ind: self._emit_exec_stmts_step_mode(
                    rest, c, in_scope, ret_pair, outer_state_ty, ind, fuel_var, on_fallthrough
                ),
            )

        if isinstance(first, IfStmt):
            if not rest:
                return self._emit_exec_expr(
                    first.cond,
                    indent,
                    fuel_var,
                    lambda cond_s, ind: (
                        f"{'  ' * ind}if {cond_s} = true then\n"
                        + self._emit_exec_stmts_step_mode(
                            first.then_body,
                            c,
                            in_scope,
                            ret_pair,
                            outer_state_ty,
                            ind + 1,
                            fuel_var,
                            on_fallthrough,
                        )
                        + f"\n{'  ' * ind}else\n"
                        + self._emit_exec_stmts_step_mode(
                            first.else_body,
                            c,
                            in_scope,
                            ret_pair,
                            outer_state_ty,
                            ind + 1,
                            fuel_var,
                            on_fallthrough,
                        )
                    ),
                )

            if not first.else_body and self._branch_always_returns(first.then_body):
                return self._emit_exec_expr(
                    first.cond,
                    indent,
                    fuel_var,
                    lambda cond_s, ind: (
                        f"{'  ' * ind}if {cond_s} = true then\n"
                        + self._emit_exec_stmts_step_mode(
                            first.then_body,
                            c,
                            in_scope,
                            ret_pair,
                            outer_state_ty,
                            ind + 1,
                            fuel_var,
                            lambda i_dead: f"{'  ' * i_dead}none",
                        )
                        + f"\n{'  ' * ind}else\n"
                        + self._emit_exec_stmts_step_mode(
                            rest,
                            c,
                            in_scope,
                            ret_pair,
                            outer_state_ty,
                            ind + 1,
                            fuel_var,
                            on_fallthrough,
                        )
                    ),
                )

            mutated = self._assigned_vars(first.then_body) | self._assigned_vars(first.else_body)
            carried = [(vn, vt) for (vn, vt) in in_scope if vn in mutated]
            state_ty = self._state_tuple_type(carried)
            state_val = self._state_tuple_expr(carried)
            state_pat = self._state_tuple_pat(carried)

            def emit_if_join_step(cond_s: str, ind: int) -> str:
                p = "  " * ind
                step_k = lambda i_end: f"{'  ' * i_end}some (ExecStep.next {state_val})"
                then_s = self._emit_exec_block_as_step(
                    first.then_body, c, in_scope, ret_pair, state_ty, ind + 2, fuel_var, step_k
                )
                else_s = self._emit_exec_block_as_step(
                    first.else_body, c, in_scope, ret_pair, state_ty, ind + 2, fuel_var, step_k
                )
                rest_s = self._emit_exec_stmts_step_mode(
                    rest, c, in_scope, ret_pair, outer_state_ty, ind + 1, fuel_var, on_fallthrough
                )
                return "\n".join(
                    [
                        f"{p}match (",
                        f"{p}  if {cond_s} = true then",
                        then_s,
                        f"{p}  else",
                        else_s,
                        f"{p}) with",
                        f"{p}| none => none",
                        f"{p}| some (ExecStep.done __ret) => some (ExecStep.done __ret)",
                        f"{p}| some (ExecStep.next {state_pat}) =>",
                        rest_s,
                    ]
                )

            return self._emit_exec_expr(first.cond, indent, fuel_var, emit_if_join_step)

        if isinstance(first, WhileStmt):
            loop_fn = self._fresh_id("loop")
            next_fuel = self._fresh_id("fuel")
            mutated = self._assigned_vars(first.body)
            carried = [(vn, vt) for (vn, vt) in in_scope if vn in mutated]
            state_ty = self._state_tuple_type(carried)
            state_val = self._state_tuple_expr(carried)
            state_pat = self._state_tuple_pat(carried)

            ext_param = ["(ext : ExtEnv)"] if self._cur_fn_has_ext else []
            ext_arg_l = ["ext"] if self._cur_fn_has_ext else []
            loop_params = (
                [f"({next_fuel}_in : Nat)"]
                + ext_param
                + ["(mem : MemState)"]
                + [f"({vn} : {self._exec_type(vt)})" for (vn, vt) in carried]
            )
            loop_args_init = " ".join([fuel_var] + ext_arg_l + ["mem"] + [vn for (vn, _) in carried])
            loop_args_rec = " ".join([next_fuel] + ext_arg_l + ["mem"] + [vn for (vn, _) in carried])

            step_k = lambda i_end: f"{'  ' * i_end}some (ExecStep.next {state_val})"
            body_step_s = self._emit_exec_block_as_step(
                first.body, c, in_scope, ret_pair, state_ty, indent + 4, next_fuel, step_k
            )

            def loop_cond_cont(cond_s: str, ind_c: int) -> str:
                pc = "  " * ind_c
                return "\n".join(
                    [
                        f"{pc}if {cond_s} = true then",
                        f"{pc}  match (",
                        body_step_s,
                        f"{pc}  ) with",
                        f"{pc}  | none => none",
                        f"{pc}  | some (ExecStep.done __ret) => some (ExecStep.done __ret)",
                        f"{pc}  | some (ExecStep.next {state_pat}) => {loop_fn} {loop_args_rec}",
                        f"{pc}else",
                        f"{pc}  some (ExecStep.next {state_val})",
                    ]
                )

            cond_check_s = self._emit_exec_expr(
                first.cond, indent + 3, next_fuel, loop_cond_cont
            )
            rest_s = self._emit_exec_stmts_step_mode(
                rest, c, in_scope, ret_pair, outer_state_ty, indent + 1, fuel_var, on_fallthrough
            )

            return "\n".join(
                [
                    f"{pad}let rec {loop_fn} {' '.join(loop_params)} : Option (ExecStep {ret_pair} {state_ty}) :=",
                    f"{pad}  match {next_fuel}_in with",
                    f"{pad}  | 0 => none",
                    f"{pad}  | {next_fuel} + 1 =>",
                    cond_check_s,
                    f"{pad}match {loop_fn} {loop_args_init} with",
                    f"{pad}| none => none",
                    f"{pad}| some (ExecStep.done __ret) => some (ExecStep.done __ret)",
                    f"{pad}| some (ExecStep.next {state_pat}) =>",
                    rest_s,
                ]
            )

        return on_fallthrough(indent)

    def _state_tuple_type(self, carried: List[Tuple[str, Optional[TypeExpr]]]) -> str:
        tys = ["MemState"] + [self._exec_type(vt) for (_, vt) in carried]
        if len(tys) == 1:
            return tys[0]
        return "(" + " × ".join(tys) + ")"

    @staticmethod
    def _state_tuple_expr(carried: List[Tuple[str, Optional[TypeExpr]]]) -> str:
        names = ["mem"] + [vn for (vn, _) in carried]
        if len(names) == 1:
            return names[0]
        return "(" + ", ".join(names) + ")"

    @staticmethod
    def _state_tuple_pat(carried: List[Tuple[str, Optional[TypeExpr]]]) -> str:
        names = ["mem"] + [vn for (vn, _) in carried]
        if len(names) == 1:
            return names[0]
        return "(" + ", ".join(names) + ")"

    def _expr_has_stateful_call(self, expr: Expr) -> bool:
        if isinstance(expr, UnaryExpr):
            return self._expr_has_stateful_call(expr.operand)
        if isinstance(expr, BinaryExpr):
            return self._expr_has_stateful_call(expr.left) or self._expr_has_stateful_call(expr.right)
        if isinstance(expr, IndexExpr):
            return self._expr_has_stateful_call(expr.index)
        if isinstance(expr, CallExpr):
            if isinstance(expr.callee, Ident):
                cname = expr.callee.name
                if cname not in self.emitted_pure_fns and cname not in self.checked.preds:
                    return True
            else:
                # Indirect `(@fn_ref)(...)` call
                return True
            return any(self._expr_has_stateful_call(a) for a in expr.args)
        return False

    def _emit_exec_expr(
        self,
        expr: Expr,
        indent: int,
        fuel_var: str,
        cont: Callable[[str, int], str],
    ) -> str:
        """Evaluates `expr` in ANF order, sequencing any stateful/indirect/`ext` calls."""
        if not self._expr_has_stateful_call(expr):
            return cont(self._emit_exec_sync_expr(expr), indent)

        if isinstance(expr, UnaryExpr):
            if expr.op == "#":
                if isinstance(expr.operand, IndexExpr) and isinstance(expr.operand.base, Ident):
                    arr = expr.operand.base.name
                    return self._emit_exec_expr(
                        self.checked.slot_index(expr.operand), indent, fuel_var,
                        lambda idx, ind: cont(self._mem_ref(arr, idx), ind),
                    )
                return cont(self._emit_exec_sync_expr(expr), indent)
            return self._emit_exec_expr(
                expr.operand,
                indent,
                fuel_var,
                lambda inner_s, ind: cont(self._apply_unary_str(expr.op, inner_s), ind),
            )

        if isinstance(expr, BinaryExpr):
            if expr.op == "&&":
                return self._emit_exec_expr(
                    expr.left,
                    indent,
                    fuel_var,
                    lambda l_s, ind1: (
                        f"{'  ' * ind1}if {l_s} = true then\n"
                        + self._emit_exec_expr(expr.right, ind1 + 1, fuel_var, cont)
                        + f"\n{'  ' * ind1}else\n"
                        + cont("false", ind1 + 1)
                    ),
                )
            if expr.op == "||":
                return self._emit_exec_expr(
                    expr.left,
                    indent,
                    fuel_var,
                    lambda l_s, ind1: (
                        f"{'  ' * ind1}if {l_s} = true then\n"
                        + cont("true", ind1 + 1)
                        + f"\n{'  ' * ind1}else\n"
                        + self._emit_exec_expr(expr.right, ind1 + 1, fuel_var, cont)
                    ),
                )
            return self._emit_exec_expr(
                expr.left,
                indent,
                fuel_var,
                lambda l_s, ind1: self._emit_exec_expr(
                    expr.right,
                    ind1,
                    fuel_var,
                    lambda r_s, ind2: cont(self._apply_binary_str(expr.op, l_s, r_s), ind2),
                ),
            )

        if isinstance(expr, IndexExpr) and isinstance(expr.base, Ident):
            arr = expr.base.name
            return self._emit_exec_expr(
                self.checked.slot_index(expr),
                indent,
                fuel_var,
                lambda idx_s, ind: cont(self._load(arr, idx_s), ind),
            )

        if isinstance(expr, CallExpr):
            return self._emit_exec_args(
                list(expr.args),
                [],
                indent,
                fuel_var,
                lambda arg_strs, ind_args: self._emit_exec_call_site(
                    expr, arg_strs, ind_args, fuel_var, cont
                ),
            )

        return cont(self._emit_exec_sync_expr(expr), indent)

    def _emit_exec_args(
        self,
        remaining: List[Expr],
        acc: List[str],
        indent: int,
        fuel_var: str,
        cont: Callable[[List[str], int], str],
    ) -> str:
        if not remaining:
            return cont(acc, indent)
        head, tail = remaining[0], remaining[1:]
        return self._emit_exec_expr(
            head,
            indent,
            fuel_var,
            lambda h_s, ind1: self._emit_exec_args(tail, acc + [h_s], ind1, fuel_var, cont),
        )

    def _emit_exec_call_site(
        self,
        expr: CallExpr,
        arg_strs: List[str],
        indent: int,
        fuel_var: str,
        cont: Callable[[str, int], str],
    ) -> str:
        pad = "  " * indent
        args_s = (" " + " ".join(arg_strs)) if arg_strs else ""

        if isinstance(expr.callee, Ident):
            cname = expr.callee.name
            if cname in self.emitted_pure_fns or cname in self.checked.preds:
                return cont(f"({cname}{args_s})", indent)

            fc = self.checked.fn_contracts[cname]
            res_pat = "()" if fc.ret_phys_type is None else self._fresh_id("res")
            res_val = "()" if fc.ret_phys_type is None else res_pat

            if fc.is_ext:
                ext_args = []
                for pt, arg in zip(fc.param_phys_types, arg_strs):
                    view = byte_view(pt)
                    if view:
                        writable, i = view
                        arg = f"({arg} {arg_strs[i]})" + ("" if writable else ".toByteSlice")
                    ext_args.append(arg)
                args_s = "".join(f" {a}" for a in ext_args)
                return (
                    f"{pad}let ({res_pat}, mem) := ext.{cname} mem{args_s}\n"
                    + cont(res_val, indent)
                )

            ext_arg = " ext" if cname in self.ext_fns else ""
            fuel_arg = (
                f" {fuel_var}"
                if (cname in self.fuel_fns and self._cur_fn_has_fuel)
                else (" 1024" if cname in self.fuel_fns else "")
            )
            call_s = f"{cname}{ext_arg} mem{args_s}{fuel_arg}"
            return "\n".join(
                [
                    f"{pad}match {call_s} with",
                    f"{pad}| none => none",
                    f"{pad}| some ({res_pat}, mem) =>",
                    cont(res_val, indent + 1),
                ]
            )

        # Indirect call `(@fn_ptr)(args)`
        callee_expr = (
            expr.callee.operand
            if (isinstance(expr.callee, UnaryExpr) and expr.callee.op == "@")
            else expr.callee
        )
        return self._emit_exec_expr(
            callee_expr,
            indent,
            fuel_var,
            lambda fn_ptr_s, ind_p: (
                (lambda p2, tmp_res: "\n".join(
                    [
                        f"{p2}match ({fn_ptr_s}) mem{args_s} with",
                        f"{p2}| none => none",
                        f"{p2}| some ({tmp_res}, mem) =>",
                        cont(tmp_res, ind_p + 1),
                    ]
                ))("  " * ind_p, self._fresh_id("ires"))
            ),
        )

    def _mem_ref(self, arr: str, idx: str) -> str:
        proj = "slice" if self.checked.mems[arr].is_byte else "ref"
        return f"(MemState.{proj}_{arr} {idx})"

    def _load(self, arr: str, idx: str) -> str:
        load = f"(mem.{arr} {idx})"
        return f"({load} &&& (255#64))" if self.checked.mems[arr].is_byte else load

    def _emit_exec_sync_expr(self, expr: Expr) -> str:
        if isinstance(expr, IntLit):
            if expr.value >= 16:
                return f"({hex(expr.value)}#64)"
            return f"({expr.value}#64)"
        if isinstance(expr, BoolLit):
            return "true" if expr.value else "false"
        if isinstance(expr, Ident):
            if expr.name in self._cur_ref_locals:
                return f"({expr.name}_ref.get mem)"
            return expr.name
        if isinstance(expr, UnaryExpr):
            if expr.op == "#":
                op = expr.operand
                if isinstance(op, IndexExpr) and isinstance(op.base, Ident):
                    idx_s = self._emit_exec_sync_expr(self.checked.slot_index(op))
                    return self._mem_ref(op.base.name, idx_s)
                if isinstance(op, Ident):
                    if op.name in _BUILTIN_TYPE_TAGS:
                        return str(_BUILTIN_TYPE_TAGS[op.name])
                    if op.name in self.checked.preds:
                        return "10"
                    if op.name in self._cur_ref_locals:
                        return f"{op.name}_ref"
                    if op.name in self.checked.fn_contracts:
                        fc = self.checked.fn_contracts[op.name]
                        p_names = [f"__a{i}" for i in range(len(fc.param_phys_types))]
                        p_binders = " ".join(
                            f"(__a{i} : {self._exec_type(pt)})"
                            for i, pt in enumerate(fc.param_phys_types)
                        )
                        args_join = (" " + " ".join(p_names)) if p_names else ""
                        head_b = f"(m : MemState) {p_binders}".rstrip()
                        if op.name in self.emitted_pure_fns:
                            return f"(fun {head_b} => some ({op.name}{args_join}, m))"
                        ext_arg = " ext" if op.name in self.ext_fns else ""
                        fuel_arg = " 1024" if op.name in self.fuel_fns else ""
                        return f"(fun {head_b} => {op.name}{ext_arg} m{args_join}{fuel_arg})"
            if expr.op == "@":
                ptr_s = self._emit_exec_sync_expr(expr.operand)
                return f"(({ptr_s}).get mem)"
            return self._apply_unary_str(expr.op, self._emit_exec_sync_expr(expr.operand))
        if isinstance(expr, BinaryExpr):
            l = self._emit_exec_sync_expr(expr.left)
            r = self._emit_exec_sync_expr(expr.right)
            return self._apply_binary_str(expr.op, l, r)
        if isinstance(expr, IndexExpr) and isinstance(expr.base, Ident):
            return self._load(expr.base.name, self._emit_exec_sync_expr(self.checked.slot_index(expr)))
        if isinstance(expr, CallExpr):
            args_s = " ".join(self._emit_exec_sync_expr(a) for a in expr.args)
            if isinstance(expr.callee, Ident):
                return f"({expr.callee.name} {args_s})".rstrip()
        return "(0#64)"

    @staticmethod
    def _apply_unary_str(op: str, inner: str) -> str:
        if op == "-":
            return f"(-{inner})"
        if op == "~":
            return f"(~~~{inner})"
        if op == "!":
            return f"(!{inner})"
        return inner

    @staticmethod
    def _apply_binary_str(op: str, l: str, r: str) -> str:
        op_map = {
            "+": "+",
            "-": "-",
            "*": "*",
            "/": "/",
            "%": "%",
            "&": "&&&",
            "|": "|||",
            "^": "^^^",
            "<<": "<<<",
            ">>": ">>>",
            "==": "==",
            "!=": "!=",
            "<": "<",
            "<=": "<=",
            "&&": "&&",
            "||": "||",
        }
        if op == ">":
            return f"({r} < {l})"
        if op == ">=":
            return f"({r} <= {l})"
        return f"({l} {op_map[op]} {r})"

    # -----------------------------------------------------------------------
    # Static Control-Flow & Variable Analysis Helpers
    # -----------------------------------------------------------------------

    @staticmethod
    def _branch_always_returns(stmts: Tuple[Stmt, ...]) -> bool:
        if not stmts:
            return False
        last = stmts[-1]
        if isinstance(last, ReturnStmt):
            return True
        if isinstance(last, MustStmt) and last.expr == BoolLit(False):
            return True
        if isinstance(last, IfStmt) and last.else_body:
            return (
                LeanEmitter._branch_always_returns(last.then_body)
                and LeanEmitter._branch_always_returns(last.else_body)
            )
        return False

    @staticmethod
    def _stmts_have_while(stmts: Tuple[Stmt, ...]) -> bool:
        for st in stmts:
            if isinstance(st, WhileStmt):
                return True
            if isinstance(st, IfStmt):
                if LeanEmitter._stmts_have_while(st.then_body) or LeanEmitter._stmts_have_while(st.else_body):
                    return True
        return False

    @staticmethod
    def _stmts_need_exec_step(stmts: Tuple[Stmt, ...]) -> bool:
        for idx, st in enumerate(stmts):
            rest = stmts[idx + 1 :]
            if isinstance(st, WhileStmt):
                return True
            if isinstance(st, IfStmt):
                if LeanEmitter._stmts_need_exec_step(st.then_body) or LeanEmitter._stmts_need_exec_step(st.else_body):
                    return True
                if rest:
                    is_early_guard = (not st.else_body) and LeanEmitter._branch_always_returns(st.then_body)
                    both_ret = bool(st.else_body) and LeanEmitter._branch_always_returns(st.then_body) and LeanEmitter._branch_always_returns(st.else_body)
                    if not is_early_guard and not both_ret:
                        return True
        return False

    @staticmethod
    def _assigned_vars(stmts: Tuple[Stmt, ...]) -> Set[str]:
        out: Set[str] = set()
        for st in stmts:
            if isinstance(st, AssignStmt) and isinstance(st.target, Ident):
                out.add(st.target.name)
            elif isinstance(st, IfStmt):
                out |= LeanEmitter._assigned_vars(st.then_body) | LeanEmitter._assigned_vars(st.else_body)
            elif isinstance(st, WhileStmt):
                out |= LeanEmitter._assigned_vars(st.body)
        return out

    @staticmethod
    def _stmts_direct_callees(stmts: Tuple[Stmt, ...]) -> Set[str]:
        out: Set[str] = set()
        for st in stmts:
            if isinstance(st, LetStmt) and st.init is not None:
                out |= LeanEmitter._called_direct_fns(st.init)
            elif isinstance(st, AssignStmt):
                out |= LeanEmitter._called_direct_fns(st.target) | LeanEmitter._called_direct_fns(st.value)
            elif isinstance(st, MustStmt):
                out |= LeanEmitter._called_direct_fns(st.expr)
            elif isinstance(st, ExprStmt):
                out |= LeanEmitter._called_direct_fns(st.expr)
            elif isinstance(st, ReturnStmt) and st.value is not None:
                out |= LeanEmitter._called_direct_fns(st.value)
            elif isinstance(st, IfStmt):
                out |= (
                    LeanEmitter._called_direct_fns(st.cond)
                    | LeanEmitter._stmts_direct_callees(st.then_body)
                    | LeanEmitter._stmts_direct_callees(st.else_body)
                )
            elif isinstance(st, WhileStmt):
                out |= (
                    LeanEmitter._called_direct_fns(st.cond)
                    | LeanEmitter._stmts_direct_callees(st.body)
                )
        return out

    # -----------------------------------------------------------------------
    # Proof Obligation (`Prop`) Lowering
    # -----------------------------------------------------------------------

    def _emit_obligation_prop(self, ob: ProofObligation, c: FnContract) -> str:
        needed = set(free_idents(ob.condition))
        for a in ob.path_assumptions:
            needed |= free_idents(a)
        needed -= set(self.checked.consts.keys())
        needed -= set(self.checked.preds.keys())
        needed -= set(self.checked.fn_contracts.keys())

        binders: List[str] = []
        if any(m in needed for m in self.checked.mems) or c.reads_mem:
            if self.checked.mems and self._uses_mem(ob):
                binders.append("(mem : MemState)")

        called_fns = set(self._called_direct_fns(ob.condition))
        for a in ob.path_assumptions:
            called_fns |= self._called_direct_fns(a)
        for fn_sym in sorted(called_fns):
            if fn_sym in self.checked.fn_contracts and fn_sym not in self.emitted_pure_fns:
                fc = self.checked.fn_contracts[fn_sym]
                dom = " → ".join(self._lean_type(pt) for pt in fc.param_phys_types)
                cod = self._lean_type(fc.ret_phys_type)
                sig = f"{dom} → {cod}" if dom else cod
                binders.append(f"({fn_sym} : {sig})")

        ordered_vars: List[Tuple[str, TypeExpr]] = []
        seen_v: Set[str] = set()
        for p, pt in zip(c.params, c.param_phys_types):
            if p.name in needed:
                ordered_vars.append((p.name, pt))
                seen_v.add(p.name)
        for vname, vt in c.local_phys_types.items():
            if vname in needed and vname not in seen_v:
                ordered_vars.append((vname, vt))
                seen_v.add(vname)

        for vname, vt in ordered_vars:
            binders.append(f"({vname} : {self._lean_type(vt)})")

        goal = "False" if ob.condition == BoolLit(False) else self._emit_prop(ob.condition)
        arrow_chain = " → ".join([self._emit_prop(a) for a in ob.path_assumptions] + [goal])

        if binders:
            return f"abbrev {ob.id}_Prop : Prop :=\n  ∀ {' '.join(binders)},\n    {arrow_chain}"
        return f"abbrev {ob.id}_Prop : Prop :=\n  {arrow_chain}"

    def _uses_mem(self, ob: ProofObligation) -> bool:
        def check(e: Expr) -> bool:
            if isinstance(e, IndexExpr):
                return True
            if isinstance(e, UnaryExpr):
                return check(e.operand)
            if isinstance(e, BinaryExpr):
                return check(e.left) or check(e.right)
            if isinstance(e, CallExpr):
                return any(check(a) for a in e.args)
            return False

        return check(ob.condition) or any(check(a) for a in ob.path_assumptions)

    def _stmts_callees_or_fn_refs(self, stmts: Tuple[Stmt, ...]) -> Set[str]:
        out: Set[str] = set()
        for st in stmts:
            if isinstance(st, LetStmt) and st.init is not None:
                out |= self._called_or_ref_fns(st.init)
            elif isinstance(st, AssignStmt):
                out |= self._called_or_ref_fns(st.target) | self._called_or_ref_fns(st.value)
            elif isinstance(st, MustStmt):
                out |= self._called_or_ref_fns(st.expr)
            elif isinstance(st, ExprStmt):
                out |= self._called_or_ref_fns(st.expr)
            elif isinstance(st, ReturnStmt) and st.value is not None:
                out |= self._called_or_ref_fns(st.value)
            elif isinstance(st, IfStmt):
                out |= (
                    self._called_or_ref_fns(st.cond)
                    | self._stmts_callees_or_fn_refs(st.then_body)
                    | self._stmts_callees_or_fn_refs(st.else_body)
                )
            elif isinstance(st, WhileStmt):
                out |= (
                    self._called_or_ref_fns(st.cond)
                    | self._stmts_callees_or_fn_refs(st.body)
                )
        return out

    def _called_or_ref_fns(self, expr: Expr) -> Set[str]:
        out: Set[str] = set()
        if isinstance(expr, UnaryExpr):
            if expr.op == "#" and isinstance(expr.operand, Ident) and expr.operand.name in self.checked.fn_contracts:
                out.add(expr.operand.name)
            out |= self._called_or_ref_fns(expr.operand)
        elif isinstance(expr, BinaryExpr):
            out |= self._called_or_ref_fns(expr.left) | self._called_or_ref_fns(expr.right)
        elif isinstance(expr, IndexExpr):
            out |= self._called_or_ref_fns(expr.index)
        elif isinstance(expr, CallExpr):
            if isinstance(expr.callee, Ident):
                out.add(expr.callee.name)
            else:
                out |= self._called_or_ref_fns(expr.callee)
            for a in expr.args:
                out |= self._called_or_ref_fns(a)
        return out

    @staticmethod
    def _called_direct_fns(expr: Expr) -> Set[str]:
        out: Set[str] = set()
        if isinstance(expr, UnaryExpr):
            out |= LeanEmitter._called_direct_fns(expr.operand)
        elif isinstance(expr, BinaryExpr):
            out |= LeanEmitter._called_direct_fns(expr.left) | LeanEmitter._called_direct_fns(expr.right)
        elif isinstance(expr, IndexExpr):
            out |= LeanEmitter._called_direct_fns(expr.index)
        elif isinstance(expr, CallExpr):
            if isinstance(expr.callee, Ident):
                out.add(expr.callee.name)
            else:
                out |= LeanEmitter._called_direct_fns(expr.callee)
            for a in expr.args:
                out |= LeanEmitter._called_direct_fns(a)
        return out

    def _emit_prop(self, expr: Expr) -> str:
        return f"({self._emit_expr(expr)} = true)"

    def _emit_expr(self, expr: Expr) -> str:
        if isinstance(expr, IntLit):
            if expr.value >= 16:
                return f"({hex(expr.value)}#64)"
            return f"({expr.value}#64)"
        if isinstance(expr, BoolLit):
            return "true" if expr.value else "false"
        if isinstance(expr, Ident):
            return expr.name
        if isinstance(expr, UnaryExpr):
            if expr.op == "#" and isinstance(expr.operand, Ident):
                if expr.operand.name in _BUILTIN_TYPE_TAGS:
                    return str(_BUILTIN_TYPE_TAGS[expr.operand.name])
                if expr.operand.name in self.checked.preds:
                    return "10"
            inner = self._emit_expr(expr.operand)
            if expr.op == "-":
                return f"(-{inner})"
            if expr.op == "~":
                return f"(~~~{inner})"
            if expr.op == "!":
                return f"(!{inner})"
            if expr.op in ("#", "@"):
                return inner
        if isinstance(expr, BinaryExpr):
            l = self._emit_expr(expr.left)
            r = self._emit_expr(expr.right)
            return self._apply_binary_str(expr.op, l, r)
        if isinstance(expr, IndexExpr) and isinstance(expr.base, Ident):
            return self._load(expr.base.name, self._emit_expr(self.checked.slot_index(expr)))
        if isinstance(expr, CallExpr):
            args_s = " ".join(self._emit_expr(a) for a in expr.args)
            if isinstance(expr.callee, Ident):
                return f"({expr.callee.name} {args_s})".rstrip()
            ptr_s = self._emit_expr(expr.callee)
            return f"({ptr_s} {args_s})".rstrip()
        return "(0#64)"


def emit_lean_spec(
    checked: CheckedProgram,
    module_name: str = "ZsModule",
    import_prefix: str = "",
    source_label: Optional[str] = None,
    source_sha256: Optional[str] = None,
) -> str:
    return LeanEmitter(
        checked,
        module_name,
        import_prefix,
        source_label=source_label,
        source_sha256=source_sha256,
    ).emit_spec()


def emit_lean_gate(
    checked: CheckedProgram,
    module_name: str,
    *,
    spec_module: Optional[str] = None,
    gate_module: Optional[str] = None,
    authored_proof_import: Optional[str] = None,
    authored_proof_namespaces: Tuple[str, ...] = (),
    extra_proof_modules: Tuple[str, ...] = (),
    source_label: Optional[str] = None,
    source_sha256: Optional[str] = None,
) -> str:
    """Emits `build/lean/Gate/<Module>Gate.lean`:
    - Auto-discharges routine UB/contract obligations via `zs_discharge` in the Lean 4 kernel,
      or resolves custom overrides from `proofs/<Module>.lean` via `zs_discharge_or`.
    - Runs `Zensin.AxiomAudit.cliAuditGate` at compile time over `verified_module` AND
      every theorem/declaration inside `proofs/<Module>.lean` (if present).
    """
    spec_mod = spec_module or f"Gen.{module_name}"
    gate_mod = gate_module or f"Gate.{module_name}Gate"
    clean_src = source_label.replace("\\", "/") if source_label else f"{module_name}.zs"

    all_obs: List[ProofObligation] = [
        ob for c in checked.fn_contracts.values() for ob in c.obligations
    ]

    candidate_ns: List[str] = []
    for ns in authored_proof_namespaces:
        if ns and ns not in candidate_ns:
            candidate_ns.append(ns)
    for default_ns in (f"Proofs.{module_name}", f"{module_name}Proofs"):
        if default_ns not in candidate_ns:
            candidate_ns.append(default_ns)

    lines: List[str] = [
        "/- @generated by zsc build — DO NOT EDIT",
        f"   source : {clean_src}",
    ]
    if source_sha256:
        lines.append(f"   sha256 : {source_sha256}")
    lines.extend(
        [
            "-/",
            "import Std.Tactic.BVDecide",
            "import Zensin.Tactics",
            "import Zensin.AxiomAudit",
            f"import {spec_mod}",
        ]
    )
    for imp_mod in checked.imported_modules:
        dep_gate = f"Gate.{imp_mod.module_name}Gate"
        if dep_gate != gate_mod:
            lines.append(f"import {dep_gate}")
    for dep_mod in extra_proof_modules:
        if dep_mod and dep_mod != authored_proof_import and dep_mod != spec_mod:
            lines.append(f"import {dep_mod}")
    if authored_proof_import:
        lines.append(f"import {authored_proof_import}")
    lines.extend(
        [
            "",
            f"namespace {gate_mod}",
            f"open {spec_mod}",
            "open Zensin.Tactics",
            "",
            "set_option maxHeartbeats 800000",
            "",
        ]
    )

    for ob in all_obs:
        if ob.span.line > 0:
            lines.append(
                f"-- @zs-span {clean_src}:{ob.span.line}:{ob.span.col} [{ob.kind}] {ob.id}"
            )
        lines.append(f"/-- Discharges [{ob.kind}] ({ob.span}): {ob.description} -/")
        lines.append(f"theorem {ob.id}_gate : {spec_mod}.{ob.id}_Prop := by")
        if authored_proof_import:
            cand_idents = [f"{ns}.{ob.id}_proof" for ns in candidate_ns] + [f"{ob.id}_proof"]
            lines.append(f"  zs_discharge_or {' '.join(cand_idents)}")
        else:
            lines.append("  zs_discharge")
        lines.append("")

    lines.append(f"theorem verified_module : {spec_mod}.ProofSuite where")
    if not checked.imported_modules and not all_obs:
        lines.append("  trivial_gate := True.intro")
    else:
        for imp_mod in checked.imported_modules:
            lines.append(
                f"  dep_{imp_mod.module_name}_verified := Gate.{imp_mod.module_name}Gate.verified_module"
            )
        for ob in all_obs:
            lines.append(f"  {ob.id}_holds := {ob.id}_gate")
    lines.append("")

    for dep_mod in extra_proof_modules:
        if dep_mod and dep_mod != authored_proof_import:
            lines.append(
                "#eval show Lean.Meta.MetaM Unit from do "
                f"let _ ← Zensin.AxiomAudit.verifyModuleAxioms `{dep_mod} true; pure ()"
            )
    proof_mod_arg = f"(some `{authored_proof_import})" if authored_proof_import else "none"
    lines.append(
        "#eval show Lean.Meta.MetaM Unit from "
        f"Zensin.AxiomAudit.cliAuditGate ``verified_module {proof_mod_arg} true"
    )
    lines.append("")
    lines.append(f"end {gate_mod}")
    return "\n".join(lines) + "\n"


def upsert_authored_obligation_override(
    checked: CheckedProgram,
    existing_proof_text: Optional[str],
    module_name: str,
    obligation_id: Optional[str] = None,
) -> Tuple[str, Optional[str], int]:
    """Creates or updates an authored `proofs/<Module>.lean` file without dumping boilerplate:
    - If `existing_proof_text` is empty, creates a clean minimal `proofs/<Module>.lean` skeleton
      importing `Gen.<Module>` and `Zensin.Tactics`.
    - If `obligation_id` is specified and not yet overridden in `proofs/<Module>.lean`, inserts
      ONLY that single `<obligation_id>_proof` stub before `end Proofs.<Module>`.
    Returns `(updated_text, inserted_obligation_id_or_None, target_0_indexed_line)`.
    """
    import re

    all_obs: Dict[str, ProofObligation] = {
        ob.id: ob for c in checked.fn_contracts.values() for ob in c.obligations
    }
    ns_name = f"Proofs.{module_name}"
    if not existing_proof_text or not existing_proof_text.strip():
        base_lines = [
            f"/- Authored custom obligation overrides & security theorems for `{module_name}`.",
            f"   Routine obligations are auto-discharged in `build/lean/Gate/{module_name}Gate.lean`. -/",
            "",
            "import Std.Tactic.BVDecide",
            "import Zensin.Tactics",
            f"import Gen.{module_name}",
            "",
            f"namespace {ns_name}",
            f"open Gen.{module_name}",
            "open Zensin.Tactics",
            "",
            f"end {ns_name}",
            "",
        ]
        text = "\n".join(base_lines)
    else:
        text = existing_proof_text
        if "import Zensin.Tactics" not in text and obligation_id is not None:
            imp_m = re.search(r"(?m)^import\s+[^\n]+\n", text)
            if imp_m is not None:
                text = text[: imp_m.end()] + "import Zensin.Tactics\n" + text[imp_m.end() :]

    if obligation_id is None or obligation_id not in all_obs:
        lines = text.splitlines()
        return text, None, max(0, len(lines) - 2)

    thm_name = f"{obligation_id}_proof"
    existing_m = re.search(rf"(?m)^\s*(?:theorem|lemma|def)\s+{re.escape(thm_name)}\b", text)
    if existing_m is not None:
        line0 = text[: existing_m.start()].count("\n")
        return text, None, line0

    ob = all_obs[obligation_id]
    stub = (
        f"/-- Custom proof override for [{ob.kind}] ({ob.span}): {ob.description} -/\n"
        f"theorem {thm_name} : Gen.{module_name}.{obligation_id}_Prop := by\n"
        f"  zs_discharge\n"
    )

    end_m = re.search(r"(?m)^\s*end\s+[A-Za-z0-9_.]+\s*$", text)
    if end_m is not None:
        prefix = text[: end_m.start()].rstrip() + "\n\n"
        line0 = prefix.count("\n") + 1
        updated = prefix + stub + "\n" + text[end_m.start() :]
    else:
        prefix = text.rstrip() + "\n\n"
        line0 = prefix.count("\n") + 1
        updated = prefix + stub + "\n"
    return updated, obligation_id, line0


def emit_lean_proof_template(
    checked: CheckedProgram, module_name: str = "ZsModule", import_prefix: str = ""
) -> str:
    return LeanEmitter(checked, module_name, import_prefix).emit_proof_template()


def sync_lean_proof_file(
    checked: CheckedProgram,
    existing_proof_text: Optional[str],
    module_name: str = "ZsModule",
    import_prefix: str = "",
) -> Tuple[str, List[str], List[str]]:
    """Non-destructively synchronizes `<Module>Proofs.lean` with `checked`:
    - Preserves all custom user tactic bodies, helper lemmas, imports, and macros.
    - Updates `/-- Discharges [...] (line:col): ... -/` doc comments on surviving obligations.
    - Prunes auto-generated `<fn>_ob_<k>_proof` theorems whose obligation no longer exists.
    - Appends `zs_discharge` stubs ONLY for newly added obligations and rebuilds `verified_module`.
    Returns `(synced_text, added_obligation_ids, pruned_obligation_ids)`.
    """
    import re

    all_obs: List[ProofObligation] = [
        ob for c in checked.fn_contracts.values() for ob in c.obligations
    ]
    if not existing_proof_text or not existing_proof_text.strip():
        return (
            emit_lean_proof_template(checked, module_name, import_prefix),
            [ob.id for ob in all_obs],
            [],
        )

    wanted_by_id: Dict[str, ProofObligation] = {ob.id: ob for ob in all_obs}

    # Separate `end <Module>Proofs` and anything after it so trailing content is 100% preserved
    end_match = re.search(
        rf"(?m)^\s*end\s+{re.escape(module_name)}Proofs\b.*",
        existing_proof_text,
    )
    if end_match is not None:
        inside_ns = existing_proof_text[: end_match.start()]
        post_ns_tail = existing_proof_text[end_match.start() :]
    else:
        inside_ns = existing_proof_text
        post_ns_tail = f"end {module_name}Proofs\n"

    top_decl_boundary_re = re.compile(
        r"(?m)^(?:/--|\s*(?:private\s+|protected\s+|noncomputable\s+|@\[[^\]]+\]\s*)*"
        r"(?:theorem|lemma|def|abbrev|structure|inductive|class|instance|macro|elab|syntax|section|namespace|end|open|#check|#print|#eval|example)\b)"
    )

    # Locate ONLY the `theorem verified_module` block inside `inside_ns`, preserving both
    # `before_vm` AND any custom theorems/lemmas placed AFTER `verified_module` (`after_vm`).
    vm_match = re.search(
        r"(?m)^(?:/--[^\n]*-/\s*\n)?\s*(?:theorem|def)\s+verified_module\b",
        inside_ns,
    )
    if vm_match is None:
        before_vm = inside_ns
        after_vm = ""
    else:
        before_vm = inside_ns[: vm_match.start()]
        next_after_vm = top_decl_boundary_re.search(inside_ns[vm_match.end() :])
        vm_block_end = (
            (vm_match.end() + next_after_vm.start())
            if next_after_vm is not None
            else len(inside_ns)
        )
        after_vm = inside_ns[vm_block_end:]

    ob_decl_re = re.compile(
        r"(?m)^(?P<doc>/--\s*Discharges\s*\[[^\n]*?-/\s*\n)?(?P<head>\s*(?:theorem|lemma|def)\s+(?P<ob_id>[A-Za-z0-9_]+_ob_\d+)_proof\s*:\s*[A-Za-z0-9_]+_Prop\s*:=)"
    )

    seen_ids: Set[str] = set()
    pruned_ids: List[str] = []

    def reconcile_region(region: str) -> str:
        matches = list(ob_decl_re.finditer(region))
        if not matches:
            return region
        chunks: List[str] = []
        cursor = 0
        for m in matches:
            if m.start() > cursor:
                chunks.append(region[cursor : m.start()])
            search_from = m.end()
            next_top = top_decl_boundary_re.search(region[search_from:])
            block_end = (search_from + next_top.start()) if next_top is not None else len(region)
            ob_id = m.group("ob_id")
            if ob_id in wanted_by_id:
                seen_ids.add(ob_id)
                ob = wanted_by_id[ob_id]
                fresh_doc = f"/-- Discharges [{ob.kind}] ({ob.span}): {ob.description} -/\n"
                proof_tail = region[m.start("head") : block_end]
                chunks.append(fresh_doc + proof_tail)
            else:
                pruned_ids.append(ob_id)
            cursor = block_end
        if cursor < len(region):
            chunks.append(region[cursor:])
        return "".join(chunks)

    rebuilt_before = reconcile_region(before_vm).rstrip()
    rebuilt_after = reconcile_region(after_vm).strip()

    added_ids: List[str] = []
    new_stubs: List[str] = []
    for ob in all_obs:
        if ob.id not in seen_ids:
            added_ids.append(ob.id)
            new_stubs.extend(
                [
                    f"/-- Discharges [{ob.kind}] ({ob.span}): {ob.description} -/",
                    f"theorem {ob.id}_proof : {ob.id}_Prop := by",
                    "  zs_discharge",
                    "",
                ]
            )

    vm_lines: List[str] = [f"theorem verified_module : {module_name}.ProofSuite where"]
    if not all_obs:
        vm_lines.append("  trivial_gate := True.intro")
    else:
        for ob in all_obs:
            vm_lines.append(f"  {ob.id}_holds := {ob.id}_proof")

    parts: List[str] = [rebuilt_before]
    if new_stubs:
        parts.append("\n".join(new_stubs).rstrip())
    parts.append("\n".join(vm_lines))
    if rebuilt_after:
        parts.append(rebuilt_after)
    parts.append(post_ns_tail.rstrip())

    synced = "\n\n".join(p for p in parts if p) + "\n"
    return synced, added_ids, pruned_ids
