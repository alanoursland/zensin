"""Idiomatic Lean 4 Model & Proof Obligation Suite Generator for Zs-0.

Maps `.zs` 1-to-1 into Lean 4 (`BitVec 64` word semantics, `Bool` predicates,
functional pure definitions, and explicit theorem obligations for every `must`,
precondition call site, postcondition, UB safety guard, and `must(false)` dead branch).
"""

from __future__ import annotations
from typing import Dict, List, Optional, Set, Tuple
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
from .printer import format_expr
from .sema import BOOL_TYPE, U64_TYPE, CheckedProgram, FnContract, ProofObligation, free_idents


class LeanEmitter:
    def __init__(
        self,
        checked: CheckedProgram,
        module_name: str = "ZsModule",
        import_prefix: str = "",
    ):
        self.checked = checked
        self.module_name = module_name
        self.import_prefix = import_prefix

    def emit_spec(self) -> str:
        lines: List[str] = [
            f"/- Auto-generated Lean 4 formal model and proof obligations for `{self.module_name}`.",
            "   Every `must(...)`, contract boundary, and UB-safety check in `.zs` becomes",
            "   an explicit Lean 4 theorem obligation below. -/",
            "",
            f"namespace {self.module_name}",
            "",
            "abbrev Word := BitVec 64",
            "",
        ]

        # Constants (`abbrev` so `bv_decide` and `simp` unfold transparently to `BitVec 64` literals)
        for d in self.checked.program.decls:
            if isinstance(d, ConstDecl):
                lt = self._lean_type(self.checked.consts[d.name][0])
                lines.append(f"abbrev {d.name} : {lt} := {self._emit_expr(d.value)}")
        if self.checked.consts:
            lines.append("")

        # Memory array model (pure functional map `Word -> elem`)
        if self.checked.mems:
            lines.append("/- Contiguous memory state record -/")
            lines.append("structure MemState where")
            for m in self.checked.mems.values():
                et = self._lean_type(m.elem_type)
                lines.append(f"  {m.name} : Word → {et}")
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

        # Pure straight-line / branching functions translated to Lean `def`
        for d in self.checked.program.decls:
            if isinstance(d, FnDecl):
                c = self.checked.fn_contracts[d.name]
                pure_def = self._try_emit_pure_fn(d, c)
                if pure_def is not None:
                    lines.append(pure_def)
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
            lines.append(f"/-- [{ob.kind}] at {ob.span}: {ob.description} -/")
            lines.append(self._emit_obligation_prop(ob, c))
            lines.append("")

        lines.append("/-- Complete module proof gate: every obligation must be inhabited without `sorry`. -/")
        lines.append(f"structure ProofSuite : Prop where")
        if not all_obs:
            lines.append("  trivial_gate : True")
        else:
            for ob in all_obs:
                lines.append(f"  {ob.id}_holds : {ob.id}_Prop")
        lines.append("")
        lines.append(f"end {self.module_name}")
        return "\n".join(lines) + "\n"

    def emit_proof_template(self) -> str:
        all_obs: List[ProofObligation] = []
        for c in self.checked.fn_contracts.values():
            all_obs.extend(c.obligations)

        imp_mod = f"{self.import_prefix}{self.module_name}"
        lines: List[str] = [
            f"/- Companion Lean 4 Proof Suite for `{self.module_name}`.",
            "   Fill or refine tactic proofs below; `zsc audit` rejects `sorry` and unauthorized axioms. -/",
            f"import {imp_mod}",
            "",
            f"namespace {self.module_name}Proofs",
            f"open {self.module_name}",
            "",
        ]

        for ob in all_obs:
            lines.append(f"/-- Discharges [{ob.kind}] ({ob.span}): {ob.description} -/")
            lines.append(f"theorem {ob.id}_proof : {ob.id}_Prop := by")
            lines.append("  intros")
            lines.append("  first | bv_decide | simp_all")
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
        if isinstance(t, RefType):
            if isinstance(t.target, FnType):
                pts = " → ".join(self._lean_type(pt) for pt in t.target.param_types) or "Unit"
                rt = self._lean_type(t.target.return_type)
                return f"({pts} → {rt})"
            return self._lean_type(t.target)
        return "Word"

    def _try_emit_pure_fn(self, fn: FnDecl, c: FnContract) -> Optional[str]:
        if c.reads_mem or c.writes_mem or c.referenced_locals or c.indirect_calls:
            return None
        if any(isinstance(st, WhileStmt) for st in fn.body):
            return None
        body_s = self._try_emit_pure_stmts(fn.body, indent=1)
        if body_s is None:
            return None
        params_s = " ".join(
            f"({p.name} : {self._lean_type(pt)})"
            for p, pt in zip(fn.params, c.param_phys_types)
        )
        ret_s = self._lean_type(c.ret_phys_type)
        header = f"abbrev {fn.name} {params_s} : {ret_s} :=".replace("  ", " ")
        return f"{header}\n{body_s}"

    def _try_emit_pure_stmts(self, stmts: Tuple[Stmt, ...], indent: int) -> Optional[str]:
        pad = "  " * indent
        if not stmts:
            return f"{pad}()"
        first, rest = stmts[0], stmts[1:]
        if isinstance(first, MustStmt):
            return self._try_emit_pure_stmts(rest, indent)
        if isinstance(first, LetStmt) and first.init is not None:
            rest_s = self._try_emit_pure_stmts(rest, indent)
            if rest_s is None:
                return None
            return f"{pad}let {first.name} := {self._emit_expr(first.init)}\n{rest_s}"
        if isinstance(first, ReturnStmt):
            if first.value is None:
                return f"{pad}()"
            return f"{pad}{self._emit_expr(first.value)}"
        if isinstance(first, IfStmt) and first.else_body and not rest:
            t_s = self._try_emit_pure_stmts(first.then_body, indent + 1)
            e_s = self._try_emit_pure_stmts(first.else_body, indent + 1)
            if t_s is None or e_s is None:
                return None
            return f"{pad}if {self._emit_expr(first.cond)} = true then\n{t_s}\n{pad}else\n{e_s}"
        return None

    def _emit_obligation_prop(self, ob: ProofObligation, c: FnContract) -> str:
        # Quantify over all free variables referenced in assumptions or condition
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

        hyps: List[str] = []
        for idx, a in enumerate(ob.path_assumptions):
            hyps.append(f"(h{idx} : {self._emit_prop(a)})")

        goal = "False" if ob.condition == BoolLit(False) else self._emit_prop(ob.condition)
        quant = ("∀ " + " ".join(binders + hyps) + ",\n    ") if (binders or hyps) else ""
        return f"abbrev {ob.id}_Prop : Prop :=\n  {quant}{goal}"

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
            if expr.op == ">":
                return f"({r} < {l})"
            if expr.op == ">=":
                return f"({r} <= {l})"
            return f"({l} {op_map[expr.op]} {r})"
        if isinstance(expr, IndexExpr) and isinstance(expr.base, Ident):
            return f"(mem.{expr.base.name} {self._emit_expr(expr.index)})"
        if isinstance(expr, CallExpr):
            args_s = " ".join(self._emit_expr(a) for a in expr.args)
            if isinstance(expr.callee, Ident):
                return f"({expr.callee.name} {args_s})".rstrip()
            ptr_s = self._emit_expr(expr.callee)
            return f"({ptr_s} {args_s})".rstrip()
        return "0#64"


def emit_lean_spec(
    checked: CheckedProgram, module_name: str = "ZsModule", import_prefix: str = ""
) -> str:
    return LeanEmitter(checked, module_name, import_prefix).emit_spec()


def emit_lean_proof_template(
    checked: CheckedProgram, module_name: str = "ZsModule", import_prefix: str = ""
) -> str:
    return LeanEmitter(checked, module_name, import_prefix).emit_proof_template()
