"""Static semantic analysis, definite-assignment checking, physical representation
inference, and contract ownership / proof-obligation extraction for Zs-0.
"""

from __future__ import annotations
import copy
from dataclasses import dataclass, field
import os
from pathlib import Path
import re
from typing import Dict, FrozenSet, List, Optional, Sequence, Set, Tuple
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
    Param,
    PredDecl,
    Program,
    RefType,
    ReturnSpec,
    ReturnStmt,
    Span,
    Stmt,
    StructDecl,
    TypeExpr,
    UnaryExpr,
    WhileStmt,
)
from .printer import format_expr, format_type


class SemanticError(Exception):
    def __init__(self, message: str, span: Span):
        super().__init__(f"Semantic error at {span}: {message}")
        self.span = span


# ---------------------------------------------------------------------------
# Canonical Physical Representations (for C / Python / Lean layout)
# ---------------------------------------------------------------------------

U64_TYPE = NamedType("u64")
BOOL_TYPE = NamedType("bool")
TYPE_REF_TYPE = RefType(NamedType("Type"))


def byte_view(t: TypeExpr) -> Optional[Tuple[bool, int]]:
    """Checked buffer types encode direction and the length parameter's position."""
    if isinstance(t, NamedType) and t.name in ("bytes", "mut_bytes"):
        if len(t.args) == 1 and isinstance(t.args[0], IntLit):
            return t.name == "mut_bytes", t.args[0].value
    return None


@dataclass(frozen=True)
class ProofObligation:
    """A machine-checkable proof obligation extracted from a Zs-0 function."""
    id: str
    fn_name: str
    kind: str  # INTERNAL_MUST | UNREACHABLE | CALL_PRECOND | RETURN_POSTCOND | LOOP_INV | UB_DIV | UB_SHIFT | UB_BOUNDS
    condition: Expr
    path_assumptions: Tuple[Expr, ...]
    description: str
    span: Span


@dataclass
class FnContract:
    name: str
    is_ext: bool
    params: Tuple[Param, ...]
    param_phys_types: Tuple[TypeExpr, ...]
    ret_name: Optional[str]
    ret_phys_type: Optional[TypeExpr]
    preconditions: List[Expr] = field(default_factory=list)
    postconditions: List[Expr] = field(default_factory=list)
    obligations: List[ProofObligation] = field(default_factory=list)
    local_phys_types: Dict[str, TypeExpr] = field(default_factory=dict)
    referenced_locals: Set[str] = field(default_factory=set)  # Locals/params that had `#x` taken
    indirect_calls: List[CallExpr] = field(default_factory=list)
    reads_mem: Set[str] = field(default_factory=set)
    writes_mem: Set[str] = field(default_factory=set)
    is_imported: bool = False
    source_file: Optional[str] = None


@dataclass(frozen=True)
class ImportedModuleInfo:
    module_name: str
    stem: str
    source_path: Optional[Path]
    source_label: Optional[str]
    checked: "CheckedProgram"


@dataclass
class CheckedProgram:
    program: Program
    consts: Dict[str, Tuple[TypeExpr, Expr]]
    mems: Dict[str, MemDecl]
    preds: Dict[str, PredDecl]
    fn_contracts: Dict[str, FnContract]
    local_program: Optional[Program] = None
    imported_modules: Tuple[ImportedModuleInfo, ...] = ()
    source_label: Optional[str] = None
    symbol_origins: Dict[str, Tuple[Optional[Path], Span]] = field(default_factory=dict)
    decl_source_files: Dict[str, str] = field(default_factory=dict)
    layouts: Dict[str, StructDecl] = field(default_factory=dict)

    def slot_index(self, access: IndexExpr) -> Expr:
        return self.mems[access.base.name].slot(access)


def free_idents(expr: Expr) -> Set[str]:
    if isinstance(expr, (IntLit, BoolLit)):
        return set()
    if isinstance(expr, Ident):
        return {expr.name}
    if isinstance(expr, UnaryExpr):
        return free_idents(expr.operand)
    if isinstance(expr, BinaryExpr):
        return free_idents(expr.left) | free_idents(expr.right)
    if isinstance(expr, IndexExpr):
        return free_idents(expr.base) | free_idents(expr.index)
    if isinstance(expr, CallExpr):
        out: Set[str] = set()
        if not isinstance(expr.callee, Ident):
            out |= free_idents(expr.callee)
        for a in expr.args:
            out |= free_idents(a)
        return out
    return set()


def _expr_contains_call(expr: Optional[Expr]) -> bool:
    if expr is None or isinstance(expr, (IntLit, BoolLit, Ident)):
        return False
    if isinstance(expr, UnaryExpr):
        return _expr_contains_call(expr.operand)
    if isinstance(expr, BinaryExpr):
        return _expr_contains_call(expr.left) or _expr_contains_call(expr.right)
    if isinstance(expr, IndexExpr):
        return _expr_contains_call(expr.base) or _expr_contains_call(expr.index)
    if isinstance(expr, CallExpr):
        return True
    return False


def mutated_vars_in_stmts(
    stmts: Tuple[Stmt, ...],
    impure_expr_pred=None,
) -> Tuple[Set[str], bool]:
    """Returns (mutated_ident_names, has_ptr_mem_or_impure_call_write) across statements."""
    check_impure = impure_expr_pred if impure_expr_pred is not None else _expr_contains_call
    mutated: Set[str] = set()
    indirect_write = False
    for st in stmts:
        if isinstance(st, LetStmt):
            if st.init is not None and check_impure(st.init):
                indirect_write = True
        elif isinstance(st, AssignStmt):
            if check_impure(st.value) or check_impure(st.target):
                indirect_write = True
            if isinstance(st.target, Ident):
                mutated.add(st.target.name)
            else:
                indirect_write = True
        elif isinstance(st, MustStmt):
            if check_impure(st.expr):
                indirect_write = True
        elif isinstance(st, IfStmt):
            if check_impure(st.cond):
                indirect_write = True
            m1, w1 = mutated_vars_in_stmts(st.then_body, check_impure)
            m2, w2 = mutated_vars_in_stmts(st.else_body, check_impure)
            mutated |= m1 | m2
            indirect_write = indirect_write or w1 or w2
        elif isinstance(st, WhileStmt):
            if check_impure(st.cond):
                indirect_write = True
            m1, w1 = mutated_vars_in_stmts(st.body, check_impure)
            mutated |= m1
            indirect_write = indirect_write or w1
        elif isinstance(st, ReturnStmt):
            if st.value is not None and check_impure(st.value):
                indirect_write = True
        elif isinstance(st, ExprStmt):
            if check_impure(st.expr):
                indirect_write = True
    return mutated, indirect_write


def subst_expr(expr: Expr, mapping: Dict[str, Expr]) -> Expr:
    if isinstance(expr, (IntLit, BoolLit)):
        return expr
    if isinstance(expr, Ident):
        return mapping.get(expr.name, expr)
    if isinstance(expr, UnaryExpr):
        return UnaryExpr(expr.op, subst_expr(expr.operand, mapping), expr.span)
    if isinstance(expr, BinaryExpr):
        return BinaryExpr(
            expr.op,
            subst_expr(expr.left, mapping),
            subst_expr(expr.right, mapping),
            expr.span,
        )
    if isinstance(expr, IndexExpr):
        return IndexExpr(
            subst_expr(expr.base, mapping),
            subst_expr(expr.index, mapping),
            expr.span,
            expr.field_name,
        )
    if isinstance(expr, CallExpr):
        new_callee = (
            expr.callee
            if isinstance(expr.callee, Ident)
            else subst_expr(expr.callee, mapping)
        )
        return CallExpr(
            new_callee,
            tuple(subst_expr(a, mapping) for a in expr.args),
            expr.span,
        )
    return expr


def _eval_pure_const_val(
    expr: Expr, consts: Dict[str, Tuple[TypeExpr, Expr]], fuel: int = 64
) -> Optional[Tuple[str, int | bool]]:
    mask64 = 0xFFFF_FFFF_FFFF_FFFF
    if isinstance(expr, IntLit):
        return ("word", expr.value & mask64)
    if isinstance(expr, BoolLit):
        return ("bool", bool(expr.value))
    if isinstance(expr, Ident):
        if fuel <= 0 or expr.name not in consts:
            return None
        return _eval_pure_const_val(consts[expr.name][1], consts, fuel - 1)
    if isinstance(expr, UnaryExpr):
        sub = _eval_pure_const_val(expr.operand, consts, fuel)
        if sub is None:
            return None
        kind, val = sub
        if expr.op == "-" and kind == "word":
            return ("word", (-int(val)) & mask64)
        if expr.op == "~" and kind == "word":
            return ("word", (~int(val)) & mask64)
        if expr.op == "!" and kind == "bool":
            return ("bool", not bool(val))
        return None
    if isinstance(expr, BinaryExpr):
        lhs = _eval_pure_const_val(expr.left, consts, fuel)
        rhs = _eval_pure_const_val(expr.right, consts, fuel)
        if lhs is None or rhs is None:
            return None
        if lhs[0] == "word" and rhs[0] == "word":
            a, b = int(lhs[1]), int(rhs[1])
            op = expr.op
            if op == "+":
                return ("word", (a + b) & mask64)
            if op == "-":
                return ("word", (a - b) & mask64)
            if op == "*":
                return ("word", (a * b) & mask64)
            if op == "/":
                return None if b == 0 else ("word", (a // b) & mask64)
            if op == "%":
                return None if b == 0 else ("word", (a % b) & mask64)
            if op == "&":
                return ("word", a & b)
            if op == "|":
                return ("word", a | b)
            if op == "^":
                return ("word", a ^ b)
            if op == "<<":
                return ("word", (a << b) & mask64) if b < 64 else None
            if op == ">>":
                return ("word", a >> b) if b < 64 else None
            if op == "==":
                return ("bool", a == b)
            if op == "!=":
                return ("bool", a != b)
            if op == "<":
                return ("bool", a < b)
            if op == "<=":
                return ("bool", a <= b)
            if op == ">":
                return ("bool", a > b)
            if op == ">=":
                return ("bool", a >= b)
        elif lhs[0] == "bool" and rhs[0] == "bool":
            a_b, b_b = bool(lhs[1]), bool(rhs[1])
            if expr.op == "&&":
                return ("bool", a_b and b_b)
            if expr.op == "||":
                return ("bool", a_b or b_b)
            if expr.op == "==":
                return ("bool", a_b == b_b)
            if expr.op == "!=":
                return ("bool", a_b != b_b)
    return None


def _alpha_normalize_pred(
    pred: PredDecl, consts: Dict[str, Tuple[TypeExpr, Expr]]
) -> Tuple[Tuple[str, ...], Expr]:
    param_types = tuple(
        format_type(p.type_ann) if p.type_ann is not None else "u64"
        for p in pred.params
    )
    param_names = {p.name for p in pred.params}
    sub: Dict[str, Expr] = {
        p.name: Ident(f"__p{idx}") for idx, p in enumerate(pred.params)
    }
    for cname, (_cty, cval) in consts.items():
        if cname in param_names:
            continue
        ev = _eval_pure_const_val(cval, consts)
        if ev is not None:
            if ev[0] == "word":
                sub[cname] = IntLit(int(ev[1]))
            else:
                sub[cname] = BoolLit(bool(ev[1]))
    return param_types, subst_expr(pred.body, sub)


def _ext_contracts_equivalent(c_a: FnContract, c_b: FnContract) -> bool:
    if not (c_a.is_ext and c_b.is_ext):
        return False
    if len(c_a.params) != len(c_b.params):
        return False
    if c_a.param_phys_types != c_b.param_phys_types or c_a.ret_phys_type != c_b.ret_phys_type:
        return False
    map_a: Dict[str, Expr] = {p.name: Ident(f"__p{i}") for i, p in enumerate(c_a.params)}
    map_b: Dict[str, Expr] = {p.name: Ident(f"__p{i}") for i, p in enumerate(c_b.params)}
    rmap_a = dict(map_a)
    rmap_b = dict(map_b)
    rmap_a[c_a.ret_name or "__ret"] = Ident("__ret")
    rmap_b[c_b.ret_name or "__ret"] = Ident("__ret")
    pre_a = [subst_expr(e, map_a) for e in c_a.preconditions]
    pre_b = [subst_expr(e, map_b) for e in c_b.preconditions]
    post_a = [subst_expr(e, rmap_a) for e in c_a.postconditions]
    post_b = [subst_expr(e, rmap_b) for e in c_b.postconditions]
    return pre_a == pre_b and post_a == post_b


class SemanticAnalyzer:
    def __init__(
        self,
        program: Program,
        *,
        imported_modules: Sequence[ImportedModuleInfo] = (),
        source_path: Optional[Path] = None,
        source_label: Optional[str] = None,
    ):
        self.program = program
        self.imported_modules: Tuple[ImportedModuleInfo, ...] = tuple(imported_modules)
        self.source_path = source_path
        self.source_label = source_label
        self.consts: Dict[str, Tuple[TypeExpr, Expr]] = {}
        self.mems: Dict[str, MemDecl] = {}
        self.layouts: Dict[str, StructDecl] = {}
        self.preds: Dict[str, PredDecl] = {}
        self.fns: Dict[str, FnDecl | ExtFnDecl] = {}
        self.contracts: Dict[str, FnContract] = {}
        self._impure_fns: Set[str] = set()
        self._imported_origins: Dict[str, str] = {}
        self._imported_consts_ctx: Dict[str, Dict[str, Tuple[TypeExpr, Expr]]] = {}
        self._linked_imported_decls: List = []
        self._symbol_origins: Dict[str, Tuple[Optional[Path], Span]] = {}
        self._decl_source_files: Dict[str, str] = {}

    def _merge_imports(self) -> None:
        for imp_mod in self.imported_modules:
            dep_name = imp_mod.module_name
            dep_chk = imp_mod.checked
            dep_local = dep_chk.local_program or dep_chk.program
            dep_lbl = imp_mod.source_label
            for d in dep_local.decls:
                if isinstance(d, ConstDecl):
                    ct, cv = dep_chk.consts[d.name]
                    if d.name in self._imported_origins:
                        prev_mod = self._imported_origins[d.name]
                        if d.name not in self.consts:
                            raise SemanticError(
                                f"Cross-module symbol collision on '{d.name}' between '{prev_mod}' and '{dep_name}'",
                                d.span,
                            )
                        prev_ct, prev_cv = self.consts[d.name]
                        prev_ctx = self._imported_consts_ctx.get(d.name, self.consts)
                        ev1 = _eval_pure_const_val(prev_cv, prev_ctx)
                        ev2 = _eval_pure_const_val(cv, dep_chk.consts)
                        same_val = (ev1 == ev2) if (ev1 is not None and ev2 is not None) else (prev_cv == cv)
                        if prev_ct != ct or not same_val:
                            raise SemanticError(
                                f"Conflicting cross-module 'const {d.name}' definitions between '{prev_mod}' and '{dep_name}'",
                                d.span,
                            )
                    else:
                        self._imported_origins[d.name] = dep_name
                        self._imported_consts_ctx[d.name] = dep_chk.consts
                        self.consts[d.name] = (ct, cv)
                        self._linked_imported_decls.append(d)
                        self._symbol_origins[d.name] = (imp_mod.source_path, d.span)
                        if dep_lbl:
                            self._decl_source_files[d.name] = dep_chk.decl_source_files.get(d.name, dep_lbl)

                elif isinstance(d, StructDecl):
                    if d.name in self._imported_origins:
                        raise SemanticError(
                            f"Cross-module struct collision on '{d.name}' between "
                            f"'{self._imported_origins[d.name]}' and '{dep_name}'", d.span
                        )
                    self._imported_origins[d.name] = dep_name
                    self.layouts[d.name] = d
                    self._linked_imported_decls.append(d)
                    self._symbol_origins[d.name] = (imp_mod.source_path, d.span)
                elif isinstance(d, MemDecl):
                    if d.name in self._imported_origins:
                        prev_mod = self._imported_origins[d.name]
                        raise SemanticError(
                            f"Cross-module memory collision on 'mem {d.name}' between '{prev_mod}' and '{dep_name}'",
                            d.span,
                        )
                    self._imported_origins[d.name] = dep_name
                    self.mems[d.name] = dep_chk.mems[d.name]
                    self._linked_imported_decls.append(d)
                    self._symbol_origins[d.name] = (imp_mod.source_path, d.span)
                    if dep_lbl:
                        self._decl_source_files[d.name] = dep_chk.decl_source_files.get(d.name, dep_lbl)

                elif isinstance(d, PredDecl):
                    if d.name in self._imported_origins:
                        prev_mod = self._imported_origins[d.name]
                        if d.name not in self.preds:
                            raise SemanticError(
                                f"Cross-module symbol collision on '{d.name}' between '{prev_mod}' and '{dep_name}'",
                                d.span,
                            )
                        prev_pred = self.preds[d.name]
                        prev_ctx = self._imported_consts_ctx.get(d.name, self.consts)
                        if _alpha_normalize_pred(prev_pred, prev_ctx) != _alpha_normalize_pred(
                            dep_chk.preds[d.name], dep_chk.consts
                        ):
                            raise SemanticError(
                                f"Conflicting cross-module 'pred {d.name}' definitions between '{prev_mod}' and '{dep_name}'",
                                d.span,
                            )
                    else:
                        self._imported_origins[d.name] = dep_name
                        self._imported_consts_ctx[d.name] = dep_chk.consts
                        self.preds[d.name] = dep_chk.preds[d.name]
                        self._linked_imported_decls.append(d)
                        self._symbol_origins[d.name] = (imp_mod.source_path, d.span)
                        if dep_lbl:
                            self._decl_source_files[d.name] = dep_chk.decl_source_files.get(d.name, dep_lbl)

                elif isinstance(d, ExtFnDecl):
                    fc_new = copy.deepcopy(dep_chk.fn_contracts[d.name])
                    fc_new.is_imported = True
                    fc_new.obligations = []
                    if dep_lbl and not fc_new.source_file:
                        fc_new.source_file = dep_lbl
                    if d.name in self._imported_origins:
                        prev_mod = self._imported_origins[d.name]
                        prev_fc = self.contracts.get(d.name)
                        if prev_fc is None or not _ext_contracts_equivalent(prev_fc, fc_new):
                            raise SemanticError(
                                f"Conflicting cross-module 'ext fn {d.name}' declarations between '{prev_mod}' and '{dep_name}'",
                                d.span,
                            )
                    else:
                        self._imported_origins[d.name] = dep_name
                        self.fns[d.name] = d
                        self.contracts[d.name] = fc_new
                        self._linked_imported_decls.append(d)
                        self._symbol_origins[d.name] = (imp_mod.source_path, d.span)
                        if fc_new.source_file:
                            self._decl_source_files[d.name] = fc_new.source_file

                elif isinstance(d, FnDecl):
                    if d.name in self._imported_origins:
                        prev_mod = self._imported_origins[d.name]
                        raise SemanticError(
                            f"Cross-module function collision on 'fn {d.name}' between '{prev_mod}' and '{dep_name}'",
                            d.span,
                        )
                    fc_new = copy.deepcopy(dep_chk.fn_contracts[d.name])
                    fc_new.is_imported = True
                    fc_new.obligations = []
                    if dep_lbl and not fc_new.source_file:
                        fc_new.source_file = dep_lbl
                    self._imported_origins[d.name] = dep_name
                    self.fns[d.name] = d
                    self.contracts[d.name] = fc_new
                    self._linked_imported_decls.append(d)
                    self._symbol_origins[d.name] = (imp_mod.source_path, d.span)
                    if fc_new.source_file:
                        self._decl_source_files[d.name] = fc_new.source_file

    def check(self) -> CheckedProgram:
        self._merge_imports()
        init_const_env: Dict[str, TypeExpr] = {k: v[0] for k, v in self.consts.items()}
        init_checked_preds: Set[str] = set(self.preds.keys())
        self._collect_top_decls()
        self._check_consts(init_const_env)
        self._check_preds(init_checked_preds)
        self._build_fn_headers()
        self._compute_impure_fns()
        for d in self.program.decls:
            if isinstance(d, FnDecl):
                self._check_fn_body(d)
        linked_prog = Program(
            decls=tuple(self._linked_imported_decls) + self.program.decls,
            imports=self.program.imports,
        )
        return CheckedProgram(
            program=linked_prog,
            consts=self.consts,
            mems=self.mems,
            layouts=self.layouts,
            preds=self.preds,
            fn_contracts=self.contracts,
            local_program=self.program,
            imported_modules=self.imported_modules,
            source_label=self.source_label,
            symbol_origins=self._symbol_origins,
            decl_source_files=self._decl_source_files,
        )

    # -----------------------------------------------------------------------
    # Pass 1: Top-Level Symbol Registration & Physical Type Resolution
    # -----------------------------------------------------------------------

    def _collect_top_decls(self) -> None:
        for d in self.program.decls:
            if isinstance(d, StructDecl):
                if d.name in ("u64", "Word", "bool", "Type", "u8", "bytes", "mut_bytes"):
                    raise SemanticError(f"Reserved layout name '{d.name}'", d.span)
                if not d.fields:
                    raise SemanticError(f"Empty struct '{d.name}'", d.span)
                names = set()
                for f in d.fields:
                    if f.name in names:
                        raise SemanticError(f"Duplicate field '{d.name}.{f.name}'", f.span)
                    names.add(f.name)
                self.layouts[d.name] = d
        seen: Dict[str, Span] = {}
        for d in self.program.decls:
            if d.name in self._imported_origins:
                raise SemanticError(
                    f"Declaration '{d.name}' conflicts with imported declaration from '{self._imported_origins[d.name]}'",
                    d.span,
                )
            if d.name in seen:
                raise SemanticError(
                    f"Duplicate top-level declaration '{d.name}' (first defined at {seen[d.name]})",
                    d.span,
                )
            seen[d.name] = d.span
            self._symbol_origins[d.name] = (self.source_path, d.span)
            if self.source_label:
                self._decl_source_files[d.name] = self.source_label
            if isinstance(d, ConstDecl):
                self.consts[d.name] = (U64_TYPE, d.value)
            elif isinstance(d, MemDecl):
                t = d.elem_type
                layout = self.layouts.get(t.name) if isinstance(t, NamedType) and not t.args else None
                if layout:
                    self.mems[d.name] = MemDecl(d.name, d.size, U64_TYPE, d.span, layout.fields)
                elif d.is_byte:
                    self.mems[d.name] = d
                else:
                    phys = self._resolve_phys_type(t, d.span, allow_preds=False)
                    self.mems[d.name] = MemDecl(d.name, d.size, phys, d.span)
                if self.mems[d.name].capacity >= 1 << 64:
                    raise SemanticError(f"Layout capacity overflow for '{d.name}'", d.span)
            elif isinstance(d, PredDecl):
                if d.name in ("u8", "bytes", "mut_bytes"):
                    raise SemanticError(f"Reserved storage type '{d.name}'", d.span)
                self.preds[d.name] = d
            elif isinstance(d, (FnDecl, ExtFnDecl)):
                self.fns[d.name] = d

        for d in self.program.decls:
            if isinstance(d, StructDecl):
                for f in d.fields:
                    t = f.type_ann
                    if not isinstance(t, NamedType) or t.args or self._resolve_phys_type(t, f.span) != U64_TYPE:
                        raise SemanticError(f"Field '{d.name}.{f.name}' requires u64 or a unary word predicate", f.span)

    def _resolve_phys_type(
        self, t: Optional[TypeExpr], sp: Span, allow_preds: bool = True
    ) -> TypeExpr:
        if t is None:
            return U64_TYPE
        if isinstance(t, NamedType):
            if t.name in ("u64", "Word"):
                if t.args:
                    raise SemanticError(f"Primitive type '{t.name}' takes no arguments", sp)
                return U64_TYPE
            if t.name == "bool":
                if t.args:
                    raise SemanticError("Primitive type 'bool' takes no arguments", sp)
                return BOOL_TYPE
            if t.name == "Type":
                return NamedType("Type")
            if allow_preds and t.name in self.preds:
                pred = self.preds[t.name]
                expected_extra = len(pred.params) - 1
                if len(t.args) != expected_extra:
                    raise SemanticError(
                        f"Predicate '{t.name}' expects {expected_extra} extra argument(s) in annotation, got {len(t.args)}",
                        sp,
                    )
                first_param_t = pred.params[0].type_ann
                return self._resolve_phys_type(first_param_t, sp, allow_preds=False)
            raise SemanticError(f"Unknown type or predicate '{t.name}'", sp)
        if isinstance(t, RefType):
            return RefType(self._resolve_phys_type(t.target, sp, allow_preds=False))
        if isinstance(t, FnType):
            p_types = tuple(self._resolve_phys_type(pt, sp, allow_preds=False) for pt in t.param_types)
            r_type = (
                self._resolve_phys_type(t.return_type, sp, allow_preds=False)
                if t.return_type is not None
                else None
            )
            return FnType(p_types, r_type)
        raise SemanticError(f"Unsupported type '{t}'", sp)

    def _annotation_predicate_expr(self, subject: Expr, t: Optional[TypeExpr]) -> Optional[Expr]:
        if isinstance(t, NamedType) and t.name in self.preds:
            return CallExpr(
                callee=Ident(t.name, t.span),
                args=(subject,) + t.args,
                span=t.span,
            )
        return None

    # -----------------------------------------------------------------------
    # Pass 2: Constants, Predicates, and Function Contract Headers
    # -----------------------------------------------------------------------

    def _check_consts(self, init_env: Optional[Dict[str, TypeExpr]] = None) -> None:
        def _reads_mem(e: Expr) -> bool:
            if isinstance(e, IndexExpr):
                return True
            if isinstance(e, UnaryExpr):
                return _reads_mem(e.operand)
            if isinstance(e, BinaryExpr):
                return _reads_mem(e.left) or _reads_mem(e.right)
            if isinstance(e, CallExpr):
                return _reads_mem(e.callee) or any(_reads_mem(a) for a in e.args)
            return False

        env: Dict[str, TypeExpr] = dict(init_env) if init_env else {}
        for d in self.program.decls:
            if isinstance(d, ConstDecl):
                if _reads_mem(d.value):
                    raise SemanticError(
                        f"Constant '{d.name}' initializer cannot read runtime 'mem' arrays",
                        d.span,
                    )
                val_t = self._infer_expr_type(d.value, env, assigned=set(env.keys()), contract=None)
                if d.type_ann is not None:
                    expected = self._resolve_phys_type(d.type_ann, d.span)
                    if val_t != expected:
                        raise SemanticError(
                            f"Constant '{d.name}' expected {format_type(expected)}, got {format_type(val_t)}",
                            d.span,
                        )
                self.consts[d.name] = (val_t, d.value)
                env[d.name] = val_t

    def _check_preds(self, init_checked_preds: Optional[Set[str]] = None) -> None:
        def _called_idents(e: Expr) -> List[str]:
            if isinstance(e, UnaryExpr):
                return _called_idents(e.operand)
            if isinstance(e, BinaryExpr):
                return _called_idents(e.left) + _called_idents(e.right)
            if isinstance(e, IndexExpr):
                return _called_idents(e.base) + _called_idents(e.index)
            if isinstance(e, CallExpr):
                head = [e.callee.name] if isinstance(e.callee, Ident) else _called_idents(e.callee)
                for a in e.args:
                    head.extend(_called_idents(a))
                return head
            return []

        checked_preds: Set[str] = set(init_checked_preds) if init_checked_preds else set()
        for d in self.program.decls:
            if isinstance(d, PredDecl):
                env = {k: v[0] for k, v in self.consts.items()}
                seen_p: Set[str] = set()
                for p in d.params:
                    if p.name in seen_p:
                        raise SemanticError(f"Duplicate parameter '{p.name}' in pred '{d.name}'", p.span)
                    seen_p.add(p.name)
                    env[p.name] = self._resolve_phys_type(p.type_ann, p.span, allow_preds=False)
                body_t = self._infer_expr_type(d.body, env, assigned=set(env.keys()), contract=None)
                if body_t != BOOL_TYPE:
                    raise SemanticError(
                        f"Predicate '{d.name}' body must evaluate to 'bool', got '{format_type(body_t)}'",
                        d.span,
                    )
                for cal in _called_idents(d.body):
                    if cal in self.preds and cal not in checked_preds:
                        raise SemanticError(
                            f"Cyclic or forward predicate dependency: pred '{d.name}' calls '{cal}' (predicates must form a strict top-down DAG)",
                            d.span,
                        )
                checked_preds.add(d.name)

    def _build_fn_headers(self) -> None:
        for d in self.program.decls:
            if not isinstance(d, (FnDecl, ExtFnDecl)):
                continue
            seen_p: Set[str] = set()
            p_phys: List[TypeExpr] = []
            preconditions: List[Expr] = []
            postconditions: List[Expr] = []

            for p in d.params:
                if p.name in seen_p:
                    raise SemanticError(f"Duplicate parameter '{p.name}' in fn '{d.name}'", p.span)
                if isinstance(p.type_ann, FnType):
                    raise SemanticError(
                        f"Parameter '{p.name}' cannot have bare unsized function type '{format_type(p.type_ann)}'; "
                        f"pass a function reference '({format_type(p.type_ann)})#' instead",
                        p.span,
                    )
                seen_p.add(p.name)
                t = p.type_ann
                if isinstance(t, NamedType) and t.name in ("bytes", "mut_bytes"):
                    if not isinstance(d, ExtFnDecl):
                        raise SemanticError("Byte buffers are only allowed on 'ext fn' parameters", p.span)
                    if len(t.args) != 1 or not isinstance(t.args[0], Ident):
                        raise SemanticError(f"Expected '{t.name}(length_parameter)'", p.span)
                    name = t.args[0].name
                    i = next((i for i, arg in enumerate(d.params) if arg.name == name), None)
                    if i is None:
                        raise SemanticError(f"Unknown byte count '{name}'", p.span)
                    if self._resolve_phys_type(d.params[i].type_ann, p.span) != U64_TYPE:
                        raise SemanticError("Byte count must be u64", p.span)
                    p_phys.append(NamedType(t.name, (IntLit(i),), p.span))
                    continue
                p_phys.append(self._resolve_phys_type(p.type_ann, p.span))
                pred_e = self._annotation_predicate_expr(Ident(p.name, p.span), p.type_ann)
                if pred_e is not None:
                    preconditions.append(pred_e)

            ret_name: Optional[str] = None
            ret_phys: Optional[TypeExpr] = None
            if d.ret is not None:
                ret_name = d.ret.name
                if ret_name is not None and ret_name in seen_p:
                    raise SemanticError(
                        f"Return binding '{ret_name}' collides with parameter name in fn '{d.name}'",
                        d.ret.span,
                    )
                if d.ret.type_ann is not None or d.ret.name is not None:
                    ret_phys = self._resolve_phys_type(d.ret.type_ann, d.ret.span)
                    target_ident = Ident(ret_name or "__ret", d.ret.span)
                    pred_e = self._annotation_predicate_expr(target_ident, d.ret.type_ann)
                    if pred_e is not None:
                        postconditions.append(pred_e)

            if any(byte_view(pt) for pt in p_phys):
                if any(t is not None and not isinstance(t, NamedType) for t in [*p_phys, ret_phys]):
                    raise SemanticError("Byte I/O accepts scalar values and bounded buffers only", d.span)

            # Classify `where (...)` clauses into Preconditions vs Postconditions
            header_env = {k: v[0] for k, v in self.consts.items()}
            for p, pt in zip(d.params, p_phys):
                header_env[p.name] = pt
            if ret_phys is not None:
                header_env[ret_name or "__ret"] = ret_phys

            for wc in d.where_clauses:
                if any(byte_view(pt) and p.name in free_idents(wc) for p, pt in zip(d.params, p_phys)):
                    raise SemanticError("Use the byte count, not the buffer pointer, in 'where'", wc.span)
                wc_t = self._infer_expr_type(
                    wc, header_env, assigned=set(header_env.keys()), contract=None
                )
                if wc_t != BOOL_TYPE:
                    raise SemanticError(
                        f"'where' clause '{format_expr(wc)}' must evaluate to 'bool', got '{format_type(wc_t)}'",
                        wc.span,
                    )
                mentioned = free_idents(wc)
                if (ret_name and ret_name in mentioned) or ("__ret" in mentioned):
                    postconditions.append(wc)
                else:
                    preconditions.append(wc)

            contract = FnContract(
                name=d.name,
                is_ext=isinstance(d, ExtFnDecl),
                params=d.params,
                param_phys_types=tuple(p_phys),
                ret_name=ret_name,
                ret_phys_type=ret_phys,
                preconditions=preconditions,
                postconditions=postconditions,
                local_phys_types={p.name: pt for p, pt in zip(d.params, p_phys)},
            )
            self.contracts[d.name] = contract

    # -----------------------------------------------------------------------
    # Pass 3: Function Body Verification & Obligation Extraction
    # -----------------------------------------------------------------------

    def _check_fn_body(self, fn: FnDecl) -> None:
        contract = self.contracts[fn.name]
        env: Dict[str, TypeExpr] = {k: v[0] for k, v in self.consts.items()}
        for p, pt in zip(fn.params, contract.param_phys_types):
            env[p.name] = pt

        param_names = {p.name for p in fn.params}
        const_names = set(self.consts.keys())
        assigned: Set[str] = set(env.keys())

        # Detect leading entry `must(...)` statements on unmodified parameters -> Caller Preconditions!
        idx = 0
        while idx < len(fn.body) and isinstance(fn.body[idx], MustStmt):
            ms = fn.body[idx]
            assert isinstance(ms, MustStmt)
            mentioned = free_idents(ms.expr)
            if mentioned <= (param_names | const_names) and ms.expr != BoolLit(False):
                t = self._infer_expr_type(ms.expr, env, assigned, contract, path_assumptions=())
                if t != BOOL_TYPE:
                    raise SemanticError(
                        f"'must' condition must evaluate to 'bool', got '{format_type(t)}'",
                        ms.span,
                    )
                if ms.expr not in contract.preconditions:
                    contract.preconditions.append(ms.expr)
                idx += 1
            else:
                break

        path_assumptions: List[Expr] = list(contract.preconditions)
        ob_counter = [0]

        def add_obligation(kind: str, cond: Expr, desc: str, sp: Span, assumptions: Tuple[Expr, ...]) -> None:
            if cond == BoolLit(True):
                return
            oid = f"{fn.name}_ob_{ob_counter[0]}"
            ob_counter[0] += 1
            contract.obligations.append(
                ProofObligation(
                    id=oid,
                    fn_name=fn.name,
                    kind=kind,
                    condition=cond,
                    path_assumptions=assumptions,
                    description=desc,
                    span=sp,
                )
            )

        assigned_out, terminated, _ = self._check_stmt_seq(
            fn.body[idx:],
            env=env,
            assigned=assigned,
            contract=contract,
            assumptions=tuple(path_assumptions),
            add_obligation=add_obligation,
        )

        if contract.ret_phys_type is not None and not terminated:
            raise SemanticError(
                f"Function '{fn.name}' declares return type '{format_type(contract.ret_phys_type)}' "
                f"but not all control-flow paths return a value",
                fn.span,
            )

    def _check_stmt_seq(
        self,
        stmts: Tuple[Stmt, ...],
        env: Dict[str, TypeExpr],
        assigned: Set[str],
        contract: FnContract,
        assumptions: Tuple[Expr, ...],
        add_obligation,
    ) -> Tuple[Set[str], bool, Tuple[Expr, ...]]:
        curr_env = dict(env)
        curr_assigned = set(assigned)
        curr_assumptions = list(assumptions)

        for st in stmts:
            if isinstance(st, LetStmt):
                if st.name in curr_env:
                    raise SemanticError(
                        f"Variable '{st.name}' shadows an existing binding in '{contract.name}'",
                        st.span,
                    )
                if st.init is not None:
                    init_t = self._infer_expr_type(
                        st.init, curr_env, curr_assigned, contract, tuple(curr_assumptions), add_obligation
                    )
                    if st.type_ann is not None:
                        decl_t = self._resolve_phys_type(st.type_ann, st.span)
                        if init_t != decl_t:
                            raise SemanticError(
                                f"'let {st.name}' expected '{format_type(decl_t)}', got '{format_type(init_t)}'",
                                st.span,
                            )
                        var_t = decl_t
                    else:
                        var_t = init_t
                    if not self._is_pure_value_expr(st.init):
                        ref_vars = {vn for vn, vt in curr_env.items() if isinstance(vt, RefType)}
                        inv_call = set(contract.referenced_locals) | set(self.mems.keys()) | ref_vars
                        curr_assumptions = [a for a in curr_assumptions if not (free_idents(a) & inv_call)]
                    curr_env[st.name] = var_t
                    contract.local_phys_types[st.name] = var_t
                    curr_assigned.add(st.name)
                    if self._is_pure_value_expr(st.init) and var_t in (U64_TYPE, BOOL_TYPE):
                        curr_assumptions.append(
                            BinaryExpr("==", Ident(st.name, st.span), st.init, st.span)
                        )
                    # Automatic Compositional Postcondition Reuse (`let x = foo(args)`):
                    if (
                        isinstance(st.init, CallExpr)
                        and isinstance(st.init.callee, Ident)
                        and st.init.callee.name in self.contracts
                    ):
                        callee_c = self.contracts[st.init.callee.name]
                        if callee_c.postconditions:
                            ret_key = callee_c.ret_name or "__ret"
                            sub_map = {ret_key: Ident(st.name, st.span)}
                            for p_obj, a_expr in zip(callee_c.params, st.init.args):
                                sub_map[p_obj.name] = a_expr
                            for post in callee_c.postconditions:
                                if self._stable_call_args(callee_c, st.init.args, post):
                                    curr_assumptions.append(subst_expr(post, sub_map))
                    pred_e = self._annotation_predicate_expr(Ident(st.name, st.span), st.type_ann)
                    if pred_e is not None:
                        add_obligation(
                            "INTERNAL_MUST",
                            pred_e,
                            f"Type predicate on 'let {st.name}: {format_type(st.type_ann)}'",
                            st.span,
                            tuple(curr_assumptions),
                        )
                        curr_assumptions.append(pred_e)
                else:
                    var_t = self._resolve_phys_type(st.type_ann, st.span)
                    curr_env[st.name] = var_t
                    contract.local_phys_types[st.name] = var_t
                    if isinstance(st.type_ann, NamedType) and st.type_ann.name in self.preds:
                        raise SemanticError(
                            f"Uninitialized 'let {st.name}: {st.type_ann.name}' cannot verify predicate before assignment; "
                            f"initialize it or assert 'must({st.name}: {st.type_ann.name})' after assignment",
                            st.span,
                        )

            elif isinstance(st, AssignStmt):
                rhs_is_pure = self._is_pure_value_expr(st.value)
                if isinstance(st.target, Ident):
                    rhs_t = self._infer_expr_type(
                        st.value, curr_env, curr_assigned, contract, tuple(curr_assumptions), add_obligation
                    )
                    if not rhs_is_pure:
                        curr_assumptions = self._invalidate_mutable_assumptions(
                            curr_assumptions, curr_env, contract
                        )
                    name = st.target.name
                    if name in self.consts:
                        raise SemanticError(f"Cannot assign to constant '{name}'", st.span)
                    if name not in curr_env:
                        raise SemanticError(f"Assignment to undeclared variable '{name}' (use 'let {name}')", st.span)
                    if curr_env[name] != rhs_t:
                        raise SemanticError(
                            f"Cannot assign '{format_type(rhs_t)}' to '{name}' of type '{format_type(curr_env[name])}'",
                            st.span,
                        )
                    curr_assigned.add(name)
                    # Drop stale path assumptions mentioning mutated variable (plus ref aliases if referenced)
                    ref_vars = {vn for vn, vt in curr_env.items() if isinstance(vt, RefType)}
                    inv_id = {name} | (ref_vars if name in contract.referenced_locals else set())
                    curr_assumptions = [a for a in curr_assumptions if not (free_idents(a) & inv_id)]
                    if (
                        rhs_is_pure
                        and rhs_t in (U64_TYPE, BOOL_TYPE)
                        and name not in free_idents(st.value)
                    ):
                        curr_assumptions.append(
                            BinaryExpr("==", Ident(name, st.span), st.value, st.span)
                        )
                elif isinstance(st.target, IndexExpr):
                    lhs_t = self._infer_expr_type(
                        st.target, curr_env, curr_assigned, contract, tuple(curr_assumptions), add_obligation
                    )
                    if not self._is_pure_value_expr(st.target.index):
                        curr_assumptions = self._invalidate_mutable_assumptions(
                            curr_assumptions, curr_env, contract
                        )
                    rhs_t = self._infer_expr_type(
                        st.value, curr_env, curr_assigned, contract, tuple(curr_assumptions), add_obligation
                    )
                    if not rhs_is_pure:
                        curr_assumptions = self._invalidate_mutable_assumptions(
                            curr_assumptions, curr_env, contract
                        )
                    if isinstance(st.target.base, Ident) and st.target.base.name in self.mems:
                        mem_name = st.target.base.name
                        m = self.mems[mem_name]
                        if m.is_byte:
                            add_obligation(
                                "BYTE_RANGE", BinaryExpr("<", st.value, IntLit(256), st.span),
                                f"Byte store to '{mem_name}' must fit in u8", st.span, tuple(curr_assumptions),
                            )
                        if st.target.field_name:
                            f = next(f for f in m.fields if f.name == st.target.field_name)
                            pred = self._annotation_predicate_expr(st.value, f.type_ann)
                            if pred is not None:
                                add_obligation(
                                    "FIELD_PRED", pred, f"Store to refined field '{mem_name}[...].{f.name}'",
                                    st.span, tuple(curr_assumptions),
                                )
                        contract.writes_mem.add(mem_name)
                        ref_vars = {vn for vn, vt in curr_env.items() if isinstance(vt, RefType)}
                        inv_mem = {mem_name} | ref_vars
                        curr_assumptions = [a for a in curr_assumptions if not (free_idents(a) & inv_mem)]
                    if lhs_t != rhs_t:
                        raise SemanticError(
                            f"Cannot store '{format_type(rhs_t)}' into array slot of type '{format_type(lhs_t)}'",
                            st.span,
                        )
                elif isinstance(st.target, UnaryExpr) and st.target.op == "@":
                    ptr_t = self._infer_expr_type(
                        st.target.operand, curr_env, curr_assigned, contract, tuple(curr_assumptions), add_obligation
                    )
                    if not self._is_pure_value_expr(st.target.operand):
                        curr_assumptions = self._invalidate_mutable_assumptions(
                            curr_assumptions, curr_env, contract
                        )
                    rhs_t = self._infer_expr_type(
                        st.value, curr_env, curr_assigned, contract, tuple(curr_assumptions), add_obligation
                    )
                    if not rhs_is_pure:
                        curr_assumptions = self._invalidate_mutable_assumptions(
                            curr_assumptions, curr_env, contract
                        )
                    if not isinstance(ptr_t, RefType):
                        raise SemanticError(
                            f"Cannot dereference-assign '@{format_expr(st.target.operand)}' of non-hash type '{format_type(ptr_t)}'",
                            st.span,
                        )
                    if ptr_t.target != rhs_t:
                        raise SemanticError(
                            f"Cannot store '{format_type(rhs_t)}' through '{format_type(ptr_t)}'",
                            st.span,
                        )
                    # Conservative alias invalidation across referenced locals, mem arrays, and all refs
                    curr_assumptions = self._invalidate_mutable_assumptions(
                        curr_assumptions, curr_env, contract
                    )
                    if (
                        isinstance(st.target.operand, Ident)
                        and rhs_is_pure
                        and rhs_t in (U64_TYPE, BOOL_TYPE)
                    ):
                        ptr_name = st.target.operand.name
                        rhs_post = st.value
                        if ptr_name in free_idents(st.value):
                            old_name = f"__old_{ptr_name}_{len(contract.local_phys_types)}"
                            contract.local_phys_types[old_name] = rhs_t
                            rhs_post = subst_expr(st.value, {ptr_name: Ident(old_name, st.span)})
                        curr_assumptions.append(
                            BinaryExpr("==", st.target, rhs_post, st.span)
                        )
                else:
                    raise SemanticError("Invalid assignment target", st.span)

            elif isinstance(st, MustStmt):
                cond_t = self._infer_expr_type(
                    st.expr, curr_env, curr_assigned, contract, tuple(curr_assumptions), add_obligation
                )
                if cond_t != BOOL_TYPE:
                    raise SemanticError(
                        f"'must' expects a 'bool' condition, got '{format_type(cond_t)}'",
                        st.span,
                    )
                if st.expr == BoolLit(False):
                    add_obligation(
                        "UNREACHABLE",
                        st.expr,
                        "Dead-branch unreachability obligation 'must(false)'",
                        st.span,
                        tuple(curr_assumptions),
                    )
                    return curr_assigned, True, tuple(curr_assumptions)
                add_obligation(
                    "INTERNAL_MUST",
                    st.expr,
                    f"Assertion 'must({format_expr(st.expr)})'",
                    st.span,
                    tuple(curr_assumptions),
                )
                if self._is_pure_value_expr(st.expr):
                    curr_assumptions.append(st.expr)
                else:
                    curr_assumptions = self._invalidate_mutable_assumptions(
                        curr_assumptions, curr_env, contract
                    )

            elif isinstance(st, IfStmt):
                cond_t = self._infer_expr_type(
                    st.cond, curr_env, curr_assigned, contract, tuple(curr_assumptions), add_obligation
                )
                if cond_t != BOOL_TYPE:
                    raise SemanticError(
                        f"'if' condition must evaluate to 'bool', got '{format_type(cond_t)}'",
                        st.span,
                    )
                if self._is_pure_value_expr(st.cond):
                    then_assumptions = tuple(curr_assumptions) + (st.cond,)
                    neg_cond = UnaryExpr("!", st.cond, st.cond.span)
                    else_assumptions = tuple(curr_assumptions) + (neg_cond,)
                else:
                    curr_assumptions = self._invalidate_mutable_assumptions(
                        curr_assumptions, curr_env, contract
                    )
                    then_assumptions = tuple(curr_assumptions)
                    else_assumptions = tuple(curr_assumptions)

                then_assigned, then_term, then_end_assump = self._check_stmt_seq(
                    st.then_body, curr_env, curr_assigned, contract, then_assumptions, add_obligation
                )
                else_assigned, else_term, else_end_assump = self._check_stmt_seq(
                    st.else_body, curr_env, curr_assigned, contract, else_assumptions, add_obligation
                )
                if then_term and else_term:
                    return curr_assigned, True, tuple(curr_assumptions)
                if then_term:
                    curr_assigned = else_assigned
                    curr_assumptions = [
                        a for a in else_end_assump if free_idents(a) <= set(curr_env.keys()) | set(self.consts.keys()) | set(self.mems.keys())
                    ]
                elif else_term:
                    curr_assigned = then_assigned
                    curr_assumptions = [
                        a for a in then_end_assump if free_idents(a) <= set(curr_env.keys()) | set(self.consts.keys()) | set(self.mems.keys())
                    ]
                else:
                    curr_assigned = curr_assigned | (
                        (then_assigned & else_assigned) & set(curr_env.keys())
                    )
                    m_both, w_both = mutated_vars_in_stmts(
                        st.then_body + st.else_body,
                        lambda e: not self._is_pure_value_expr(e),
                    )
                    ref_vars = {vn for vn, vt in curr_env.items() if isinstance(vt, RefType)}
                    inv_set = m_both | ((set(contract.referenced_locals) | set(self.mems.keys()) | ref_vars) if w_both else set())
                    preserved = [a for a in curr_assumptions if not (free_idents(a) & inv_set)]
                    preserved_set = set(preserved)
                    outer_scope = set(curr_env.keys()) | set(self.consts.keys()) | set(self.mems.keys())
                    t_extra = [
                        a for a in then_end_assump
                        if a not in preserved_set and (free_idents(a) <= outer_scope)
                    ]
                    e_extra = [
                        a for a in else_end_assump
                        if a not in preserved_set and (free_idents(a) <= outer_scope)
                    ]
                    curr_assumptions = list(preserved)
                    if t_extra and e_extra:
                        t_conj = self._conjunct_exprs(t_extra, st.span)
                        e_conj = self._conjunct_exprs(e_extra, st.span)
                        curr_assumptions.append(BinaryExpr("||", t_conj, e_conj, st.span))

            elif isinstance(st, WhileStmt):
                cond_t = self._infer_expr_type(
                    st.cond, curr_env, curr_assigned, contract, tuple(curr_assumptions), add_obligation
                )
                if cond_t != BOOL_TYPE:
                    raise SemanticError(
                        f"'while' condition must evaluate to 'bool', got '{format_type(cond_t)}'",
                        st.span,
                    )
                for inv in st.invariants:
                    inv_t = self._infer_expr_type(
                        inv, curr_env, curr_assigned, contract, tuple(curr_assumptions), add_obligation
                    )
                    if inv_t != BOOL_TYPE:
                        raise SemanticError(
                            f"Loop invariant '{format_expr(inv)}' must evaluate to 'bool'",
                            inv.span,
                        )
                    add_obligation(
                        "LOOP_INV_INIT",
                        inv,
                        f"Loop invariant holds on entry: '{format_expr(inv)}'",
                        inv.span,
                        tuple(curr_assumptions),
                    )
                m_loop, w_loop = mutated_vars_in_stmts(
                    st.body,
                    lambda e: not self._is_pure_value_expr(e),
                )
                cond_impure = not self._is_pure_value_expr(st.cond)
                ref_vars = {vn for vn, vt in curr_env.items() if isinstance(vt, RefType)}
                inv_set = m_loop | (
                    (set(contract.referenced_locals) | set(self.mems.keys()) | ref_vars)
                    if (w_loop or cond_impure)
                    else set()
                )
                preserved_assumptions = tuple(
                    a for a in curr_assumptions if not (free_idents(a) & inv_set)
                )
                cond_true_t = (st.cond,) if not cond_impure else ()
                cond_false_l = [UnaryExpr("!", st.cond, st.cond.span)] if not cond_impure else []
                body_assumptions = preserved_assumptions + tuple(st.invariants) + cond_true_t
                self._check_stmt_seq(
                    st.body, curr_env, curr_assigned, contract, body_assumptions, add_obligation
                )
                curr_assumptions = list(preserved_assumptions) + list(st.invariants) + cond_false_l

            elif isinstance(st, ReturnStmt):
                if st.value is None:
                    if contract.ret_phys_type is not None:
                        raise SemanticError(
                            f"Function '{contract.name}' must return a value of type '{format_type(contract.ret_phys_type)}'",
                            st.span,
                        )
                else:
                    if contract.ret_phys_type is None:
                        raise SemanticError(
                            f"Void function '{contract.name}' cannot return a value",
                            st.span,
                        )
                    val_t = self._infer_expr_type(
                        st.value, curr_env, curr_assigned, contract, tuple(curr_assumptions), add_obligation
                    )
                    if val_t != contract.ret_phys_type:
                        raise SemanticError(
                            f"Return type mismatch in '{contract.name}': expected '{format_type(contract.ret_phys_type)}', got '{format_type(val_t)}'",
                            st.span,
                        )
                    post_assumptions = list(curr_assumptions)
                    ret_sub_expr = st.value
                    if not self._is_pure_value_expr(st.value):
                        post_assumptions = self._invalidate_mutable_assumptions(
                            post_assumptions, curr_env, contract
                        )
                        ret_ghost = f"__ret_val_{len(contract.local_phys_types)}"
                        contract.local_phys_types[ret_ghost] = val_t
                        ret_sub_expr = Ident(ret_ghost, st.span)
                    ret_key = contract.ret_name or "__ret"
                    for post in contract.postconditions:
                        inst_post = subst_expr(post, {ret_key: ret_sub_expr})
                        add_obligation(
                            "RETURN_POSTCOND",
                            inst_post,
                            f"Postcondition '{format_expr(post)}' at return",
                            st.span,
                            tuple(post_assumptions),
                        )
                return curr_assigned, True, tuple(curr_assumptions)

            elif isinstance(st, ExprStmt):
                self._infer_expr_type(
                    st.expr, curr_env, curr_assigned, contract, tuple(curr_assumptions), add_obligation, allow_void=True
                )
                if not self._is_pure_value_expr(st.expr):
                    ref_vars = {vn for vn, vt in curr_env.items() if isinstance(vt, RefType)}
                    inv_call = set(contract.referenced_locals) | set(self.mems.keys()) | ref_vars
                    curr_assumptions = [a for a in curr_assumptions if not (free_idents(a) & inv_call)]

        return curr_assigned, False, tuple(curr_assumptions)

    @staticmethod
    def _conjunct_exprs(exprs: List[Expr], sp: Span) -> Expr:
        acc = exprs[0]
        for e in exprs[1:]:
            acc = BinaryExpr("&&", acc, e, sp)
        return acc

    # -----------------------------------------------------------------------
    # Expression Type Inference & UB / Call Precondition Extraction
    # -----------------------------------------------------------------------

    def _infer_expr_type(
        self,
        expr: Expr,
        env: Dict[str, TypeExpr],
        assigned: Set[str],
        contract: Optional[FnContract],
        path_assumptions: Tuple[Expr, ...] = (),
        add_obligation=None,
        allow_void: bool = False,
    ) -> TypeExpr:
        if isinstance(expr, IntLit):
            return U64_TYPE
        if isinstance(expr, BoolLit):
            return BOOL_TYPE
        if isinstance(expr, Ident):
            if expr.name in self.fns:
                raise SemanticError(
                    f"Function '{expr.name}' cannot be copied or passed by value; "
                    f"use '#{expr.name}' to take a function reference or '{expr.name}(...)' to call it",
                    expr.span,
                )
            if expr.name in self.preds:
                raise SemanticError(
                    f"Predicate '{expr.name}' cannot be used as a bare value; "
                    f"use '#{expr.name}' for a predicate reference or '{expr.name}(...)' to evaluate it",
                    expr.span,
                )
            if expr.name in self.mems:
                raise SemanticError(
                    f"Memory region '{expr.name}' cannot be copied by value; index '{expr.name}[i]' or take '#{expr.name}[i]'",
                    expr.span,
                )
            if expr.name not in env:
                raise SemanticError(f"Undeclared identifier '{expr.name}'", expr.span)
            if expr.name not in assigned:
                raise SemanticError(
                    f"Variable '{expr.name}' may be read before definite assignment on some control-flow path",
                    expr.span,
                )
            return env[expr.name]

        if isinstance(expr, UnaryExpr):
            if expr.op == "#":
                return self._check_hash_of(
                    expr.operand, expr.span, env, assigned, contract, path_assumptions, add_obligation
                )
            if expr.op == "@":
                # Catch common `@fn_var(args)` mistake with tailored diagnostic
                if isinstance(expr.operand, CallExpr) and isinstance(expr.operand.callee, Ident):
                    cname = expr.operand.callee.name
                    if cname in env and isinstance(env[cname], RefType) and isinstance(env[cname].target, FnType):
                        raise SemanticError(
                            f"'@{cname}(...)' parses as '@({cname}(...))'; write '(@{cname})(...)' to invoke function reference '{cname}'",
                            expr.span,
                        )
                op_t = self._infer_expr_type(
                    expr.operand, env, assigned, contract, path_assumptions, add_obligation
                )
                if not isinstance(op_t, RefType):
                    raise SemanticError(
                        f"Cannot apply '@' to non-hash expression of type '{format_type(op_t)}'",
                        expr.span,
                    )
                if isinstance(op_t.target, FnType):
                    raise SemanticError(
                        "Dereferenced function '@fn_ref' cannot be copied by value; call it directly as '(@fn_ref)(...)'",
                        expr.span,
                    )
                return op_t.target
            if expr.op in ("-", "~"):
                op_t = self._infer_expr_type(
                    expr.operand, env, assigned, contract, path_assumptions, add_obligation
                )
                if op_t != U64_TYPE:
                    raise SemanticError(f"Operator '{expr.op}' requires 'u64', got '{format_type(op_t)}'", expr.span)
                return U64_TYPE
            if expr.op == "!":
                op_t = self._infer_expr_type(
                    expr.operand, env, assigned, contract, path_assumptions, add_obligation
                )
                if op_t != BOOL_TYPE:
                    raise SemanticError(f"Operator '!' requires 'bool', got '{format_type(op_t)}'", expr.span)
                return BOOL_TYPE

        if isinstance(expr, BinaryExpr):
            lt = self._infer_expr_type(expr.left, env, assigned, contract, path_assumptions, add_obligation)
            base_after_left = path_assumptions
            if contract is not None and not self._is_pure_value_expr(expr.left):
                base_after_left = tuple(
                    self._invalidate_mutable_assumptions(list(path_assumptions), env, contract)
                )
            right_assumptions = base_after_left
            if self._is_pure_value_expr(expr.left):
                if expr.op == "&&" and lt == BOOL_TYPE:
                    right_assumptions = base_after_left + (expr.left,)
                elif expr.op == "||" and lt == BOOL_TYPE:
                    right_assumptions = base_after_left + (UnaryExpr("!", expr.left, expr.span),)
            rt = self._infer_expr_type(expr.right, env, assigned, contract, right_assumptions, add_obligation)
            post_both = right_assumptions
            if contract is not None and not self._is_pure_value_expr(expr.right):
                post_both = tuple(
                    self._invalidate_mutable_assumptions(list(right_assumptions), env, contract)
                )
            if expr.op in ("&&", "||"):
                if lt != BOOL_TYPE or rt != BOOL_TYPE:
                    raise SemanticError(
                        f"Logical operator '{expr.op}' requires 'bool' operands, got '{format_type(lt)}' and '{format_type(rt)}'",
                        expr.span,
                    )
                return BOOL_TYPE
            if expr.op in ("==", "!="):
                if lt != rt:
                    raise SemanticError(
                        f"Cannot compare '{format_type(lt)}' and '{format_type(rt)}' with '{expr.op}'",
                        expr.span,
                    )
                return BOOL_TYPE
            if expr.op in ("<", "<=", ">", ">="):
                if lt != U64_TYPE or rt != U64_TYPE:
                    raise SemanticError(
                        f"Comparison '{expr.op}' requires 'u64' operands, got '{format_type(lt)}' and '{format_type(rt)}'",
                        expr.span,
                    )
                return BOOL_TYPE
            if lt != U64_TYPE or rt != U64_TYPE:
                raise SemanticError(
                    f"Operator '{expr.op}' requires 'u64' operands, got '{format_type(lt)}' and '{format_type(rt)}'",
                    expr.span,
                )
            if add_obligation is not None:
                if expr.op in ("/", "%"):
                    cond = BinaryExpr("!=", expr.right, IntLit(0), expr.span)
                    add_obligation(
                        "UB_DIV",
                        cond,
                        f"Divisor nonzero in '{format_expr(expr)}'",
                        expr.span,
                        post_both,
                    )
                elif expr.op in ("<<", ">>"):
                    cond = BinaryExpr("<", expr.right, IntLit(64), expr.span)
                    add_obligation(
                        "UB_SHIFT",
                        cond,
                        f"Shift amount < 64 in '{format_expr(expr)}'",
                        expr.span,
                        post_both,
                    )
            return U64_TYPE

        if isinstance(expr, IndexExpr):
            if not isinstance(expr.base, Ident) or expr.base.name not in self.mems:
                raise SemanticError(
                    f"Indexing '[...]' requires a declared 'mem' array, got '{format_expr(expr.base)}'",
                    expr.span,
                )
            mem_decl = self.mems[expr.base.name]
            if mem_decl.fields and expr.field_name is None:
                raise SemanticError(f"Record '{mem_decl.name}[...]' requires a field projection", expr.span)
            if expr.field_name and not any(f.name == expr.field_name for f in mem_decl.fields):
                raise SemanticError(f"Unknown field '{expr.field_name}' on '{mem_decl.name}'", expr.span)
            if contract is not None:
                contract.reads_mem.add(mem_decl.name)
            idx_t = self._infer_expr_type(
                expr.index, env, assigned, contract, path_assumptions, add_obligation
            )
            if idx_t != U64_TYPE:
                raise SemanticError(
                    f"Array index must be 'u64', got '{format_type(idx_t)}'",
                    expr.span,
                )
            if add_obligation is not None:
                cond = BinaryExpr("<", expr.index, IntLit(mem_decl.size), expr.span)
                add_obligation(
                    "UB_BOUNDS",
                    cond,
                    f"Index in bounds '{format_expr(expr.index)} < {mem_decl.size}' for '{mem_decl.name}'",
                    expr.span,
                    path_assumptions,
                )
            return U64_TYPE if mem_decl.is_byte else mem_decl.elem_type

        if isinstance(expr, CallExpr):
            return self._check_call(
                expr, env, assigned, contract, path_assumptions, add_obligation, allow_void
            )

        raise SemanticError(f"Unsupported expression '{expr}'", expr.span)

    def _check_hash_of(
        self,
        operand: Expr,
        sp: Span,
        env: Dict[str, TypeExpr],
        assigned: Set[str],
        contract: Optional[FnContract],
        path_assumptions: Tuple[Expr, ...],
        add_obligation,
    ) -> TypeExpr:
        if isinstance(operand, Ident):
            name = operand.name
            if name in self.fns:
                fn_c = self.contracts.get(name)
                if fn_c is not None:
                    if any(byte_view(pt) for pt in fn_c.param_phys_types):
                        raise SemanticError("External byte buffers require a direct call", sp)
                    return RefType(FnType(fn_c.param_phys_types, fn_c.ret_phys_type))
                fn_d = self.fns[name]
                p_types = tuple(self._resolve_phys_type(p.type_ann, p.span) for p in fn_d.params)
                r_type = (
                    self._resolve_phys_type(fn_d.ret.type_ann, fn_d.ret.span)
                    if (fn_d.ret and (fn_d.ret.type_ann or fn_d.ret.name))
                    else None
                )
                return RefType(FnType(p_types, r_type))
            if name in self.preds or name in ("u64", "Word", "bool"):
                return TYPE_REF_TYPE
            if name in self.consts:
                raise SemanticError(f"Cannot take mutable '#' hash of compile-time constant '{name}'", sp)
            if name in self.mems:
                raise SemanticError(
                    f"Take '#' of an element '#{name}[i]' (e.g. '#{name}[0]') rather than unsized memory '{name}'",
                    sp,
                )
            if name not in env:
                raise SemanticError(f"Undeclared identifier '{name}' in '#{name}'", sp)
            if name not in assigned:
                raise SemanticError(
                    f"Initialize '{name}' (e.g. 'let {name} = 0') before taking '#{name}'",
                    sp,
                )
            if contract is not None:
                contract.referenced_locals.add(name)
            return RefType(env[name])

        if isinstance(operand, IndexExpr):
            elem_t = self._infer_expr_type(
                operand, env, assigned, contract, path_assumptions, add_obligation
            )
            m = self.mems[operand.base.name]
            if m.is_byte:
                raise SemanticError("Byte references are only valid as direct external buffer arguments", sp)
            if operand.field_name:
                f = next(f for f in m.fields if f.name == operand.field_name)
                if self._annotation_predicate_expr(operand, f.type_ann) is not None:
                    raise SemanticError(f"Cannot take a mutable reference to refined field '{f.name}'", sp)
            if contract is not None:
                contract.writes_mem.add(operand.base.name)
            return RefType(elem_t)

        raise SemanticError(
            f"Cannot take '#' hash of temporary rvalue '{format_expr(operand)}'; bind it with 'let' first",
            sp,
        )

    def _stable_call_args(self, target: FnContract, args: Tuple[Expr, ...], post: Optional[Expr] = None) -> bool:
        def independent(e: Expr) -> bool:
            if isinstance(e, UnaryExpr):
                return e.op not in ("@", "#") and independent(e.operand)
            if isinstance(e, BinaryExpr):
                return independent(e.left) and independent(e.right)
            return isinstance(e, (IntLit, BoolLit, Ident))

        # Only re-evaluated arguments can invalidate this postcondition.
        may_write_bytes = post is not None and any(
            isinstance(pt, NamedType) and pt.name == "mut_bytes" for pt in target.param_phys_types
        )
        reused = free_idents(post) if may_write_bytes else set()
        for param, pt, arg in zip(target.params, target.param_phys_types, args):
            if byte_view(pt) and isinstance(arg, UnaryExpr) and arg.op == "#" and isinstance(arg.operand, IndexExpr):
                arg = arg.operand.index
            elif param.name in reused and not independent(arg):
                return False
            if not self._is_pure_value_expr(arg):
                return False
        return True

    def _check_call(
        self,
        call: CallExpr,
        env: Dict[str, TypeExpr],
        assigned: Set[str],
        contract: Optional[FnContract],
        path_assumptions: Tuple[Expr, ...],
        add_obligation,
        allow_void: bool,
    ) -> TypeExpr:
        arg_types: List[TypeExpr] = []
        running_assumptions = path_assumptions
        target = self.contracts.get(call.callee.name) if isinstance(call.callee, Ident) else None
        if target and any(byte_view(pt) for pt in target.param_phys_types):
            if len(call.args) != len(target.params):
                raise SemanticError(f"Function '{target.name}' expects {len(target.params)} argument(s)", call.span)
            if add_obligation is None or not self._stable_call_args(target, call.args):
                raise SemanticError("Call external byte I/O in the body with #buffer[offset] and side-effect-free arguments", call.span)
        for i, a in enumerate(call.args):
            pt = target.param_phys_types[i] if target and i < len(target.params) else None
            view = byte_view(pt) if pt else None
            if view:
                writable, len_idx = view
                if not (isinstance(a, UnaryExpr) and a.op == "#" and isinstance(a.operand, IndexExpr)
                        and isinstance(a.operand.base, Ident) and a.operand.field_name is None):
                    raise SemanticError("Expected #buffer[offset] for external byte slice", a.span)
                cell = a.operand
                m = self.mems.get(cell.base.name)
                if not m or not m.is_byte:
                    raise SemanticError(f"Expected a u8 buffer, got '{cell.base.name}'", a.span)
                self._infer_expr_type(cell, env, assigned, contract, running_assumptions, add_obligation)
                remaining = BinaryExpr("-", IntLit(m.size), cell.index, a.span)
                add_obligation(
                    "SLICE_BOUNDS", BinaryExpr("<=", call.args[len_idx], remaining, a.span),
                    f"Byte count must fit the remaining capacity of '{m.name}'", a.span, running_assumptions,
                )
                if writable:
                    contract.writes_mem.add(m.name)
                arg_types.append(pt)
                continue
            arg_types.append(
                self._infer_expr_type(a, env, assigned, contract, running_assumptions, add_obligation)
            )
            if contract is not None and not self._is_pure_value_expr(a):
                running_assumptions = tuple(
                    self._invalidate_mutable_assumptions(list(running_assumptions), env, contract)
                )
        path_assumptions = running_assumptions

        # Direct call `foo(args)` or predicate evaluation `PageAligned(x)`
        if isinstance(call.callee, Ident):
            cname = call.callee.name
            if cname in self.preds:
                pred = self.preds[cname]
                if len(call.args) != len(pred.params):
                    raise SemanticError(
                        f"Predicate '{cname}' expects {len(pred.params)} argument(s), got {len(call.args)}",
                        call.span,
                    )
                for idx, (at, p) in enumerate(zip(arg_types, pred.params)):
                    pt = self._resolve_phys_type(p.type_ann, p.span, allow_preds=False)
                    if at != pt:
                        raise SemanticError(
                            f"Argument {idx + 1} to predicate '{cname}' expected '{format_type(pt)}', got '{format_type(at)}'",
                            call.span,
                        )
                return BOOL_TYPE

            if cname in self.contracts:
                target_c = self.contracts[cname]
                if len(call.args) != len(target_c.params):
                    raise SemanticError(
                        f"Function '{cname}' expects {len(target_c.params)} argument(s), got {len(call.args)}",
                        call.span,
                    )
                for idx, (at, pt) in enumerate(zip(arg_types, target_c.param_phys_types)):
                    if at != pt:
                        raise SemanticError(
                            f"Argument {idx + 1} to '{cname}' expected '{format_type(pt)}', got '{format_type(at)}'",
                            call.span,
                        )
                if add_obligation is not None and target_c.preconditions:
                    sub_map = {p.name: a for p, a in zip(target_c.params, call.args)}
                    for pre in target_c.preconditions:
                        inst_pre = subst_expr(pre, sub_map)
                        add_obligation(
                            "CALL_PRECOND",
                            inst_pre,
                            f"Precondition '{format_expr(pre)}' for call to '{cname}'",
                            call.span,
                            path_assumptions,
                        )
                if target_c.ret_phys_type is None:
                    if not allow_void:
                        raise SemanticError(
                            f"Void function '{cname}' cannot be used in a value expression",
                            call.span,
                        )
                    return NamedType("void")
                return target_c.ret_phys_type

            if cname in env and isinstance(env[cname], RefType) and isinstance(env[cname].target, FnType):
                raise SemanticError(
                    f"Variable '{cname}' holds a function reference ('{format_type(env[cname])}'); "
                    f"dereference it explicitly as '(@{cname})(...)'",
                    call.span,
                )
            raise SemanticError(f"Unknown function or predicate '{cname}'", call.span)

        # Indirect call `(@fn_ref)(args)`
        if isinstance(call.callee, UnaryExpr) and call.callee.op == "@":
            ref_t = self._infer_expr_type(
                call.callee.operand, env, assigned, contract, path_assumptions, add_obligation
            )
            if not (isinstance(ref_t, RefType) and isinstance(ref_t.target, FnType)):
                raise SemanticError(
                    f"Indirect call '(@...)(...)' requires a function reference '(fn(...) -> ...)#', got '{format_type(ref_t)}'",
                    call.span,
                )
            fn_t = ref_t.target
            if len(call.args) != len(fn_t.param_types):
                raise SemanticError(
                    f"Indirect call expected {len(fn_t.param_types)} argument(s), got {len(call.args)}",
                    call.span,
                )
            for idx, (at, pt) in enumerate(zip(arg_types, fn_t.param_types)):
                if at != pt:
                    raise SemanticError(
                        f"Indirect call argument {idx + 1} expected '{format_type(pt)}', got '{format_type(at)}'",
                        call.span,
                    )
            if contract is not None:
                contract.indirect_calls.append(call)
            if fn_t.return_type is None:
                if not allow_void:
                    raise SemanticError("Void indirect call cannot be used in a value expression", call.span)
                return NamedType("void")
            return fn_t.return_type

        raise SemanticError(
            f"Expression '{format_expr(call.callee)}' is not directly callable; use 'fn_name(...)' or '(@fn_ref)(...)'",
            call.span,
        )

    def _invalidate_mutable_assumptions(
        self,
        assumptions: List[Expr],
        env: Dict[str, TypeExpr],
        contract: FnContract,
    ) -> List[Expr]:
        ref_vars = {vn for vn, vt in env.items() if isinstance(vt, RefType)}
        invalid = set(contract.referenced_locals) | set(self.mems.keys()) | ref_vars
        return [a for a in assumptions if not (free_idents(a) & invalid)]

    def _compute_impure_fns(self) -> None:
        """Call-graph fixed-point identifying every function that is `ext`, takes a `#` ref
        parameter, writes `mem` or `@ptr`, makes an indirect `(@fp)(...)` call, or calls
        another impure function (independent of declaration order).
        """
        impure: Set[str] = set()
        direct_callees: Dict[str, Set[str]] = {}

        def scan_expr(e: Optional[Expr], callees: Set[str]) -> bool:
            """Returns True if `e` contains an indirect call or takes `#mem[i]` / `#local`."""
            if e is None or isinstance(e, (IntLit, BoolLit, Ident)):
                return False
            if isinstance(e, UnaryExpr):
                if e.op == "#":
                    if isinstance(e.operand, IndexExpr):
                        return True
                    if isinstance(e.operand, Ident) and e.operand.name not in self.fns and e.operand.name not in self.preds and e.operand.name not in ("u64", "Word", "bool", "Type"):
                        return True
                return scan_expr(e.operand, callees)
            if isinstance(e, BinaryExpr):
                l = scan_expr(e.left, callees)
                r = scan_expr(e.right, callees)
                return l or r
            if isinstance(e, IndexExpr):
                return scan_expr(e.base, callees) or scan_expr(e.index, callees)
            if isinstance(e, CallExpr):
                has_ind = False
                if isinstance(e.callee, Ident):
                    if e.callee.name in self.fns:
                        callees.add(e.callee.name)
                    elif e.callee.name not in self.preds:
                        has_ind = True
                else:
                    has_ind = True
                    scan_expr(e.callee, callees)
                for a in e.args:
                    if scan_expr(a, callees):
                        has_ind = True
                return has_ind
            return False

        def scan_stmts(stmts: Tuple[Stmt, ...], callees: Set[str]) -> bool:
            writes = False
            for st in stmts:
                if isinstance(st, LetStmt):
                    if scan_expr(st.init, callees):
                        writes = True
                elif isinstance(st, AssignStmt):
                    if not isinstance(st.target, Ident):
                        writes = True
                    if scan_expr(st.target, callees) or scan_expr(st.value, callees):
                        writes = True
                elif isinstance(st, MustStmt):
                    if scan_expr(st.expr, callees):
                        writes = True
                elif isinstance(st, IfStmt):
                    if scan_expr(st.cond, callees):
                        writes = True
                    if scan_stmts(st.then_body, callees):
                        writes = True
                    if scan_stmts(st.else_body, callees):
                        writes = True
                elif isinstance(st, WhileStmt):
                    if scan_expr(st.cond, callees):
                        writes = True
                    if scan_stmts(st.body, callees):
                        writes = True
                elif isinstance(st, ReturnStmt):
                    if scan_expr(st.value, callees):
                        writes = True
                elif isinstance(st, ExprStmt):
                    if scan_expr(st.expr, callees):
                        writes = True
            return writes

        for fname, fdecl in self.fns.items():
            fc = self.contracts[fname]
            if isinstance(fdecl, ExtFnDecl) or fc.is_ext:
                impure.add(fname)
                direct_callees[fname] = set()
                continue
            if any(isinstance(pt, RefType) for pt in fc.param_phys_types) or isinstance(fc.ret_phys_type, RefType):
                impure.add(fname)
            callees: Set[str] = set()
            if scan_stmts(fdecl.body, callees):
                impure.add(fname)
            direct_callees[fname] = callees

        changed = True
        while changed:
            changed = False
            for fname, callees in direct_callees.items():
                if fname not in impure and (callees & impure):
                    impure.add(fname)
                    changed = True

        self._impure_fns = impure

    def _is_pure_value_expr(self, expr: Expr) -> bool:
        if isinstance(expr, (IntLit, BoolLit, Ident)):
            return True
        if isinstance(expr, UnaryExpr):
            if expr.op in ("-", "~", "!", "@"):
                return self._is_pure_value_expr(expr.operand)
            return False
        if isinstance(expr, BinaryExpr):
            return self._is_pure_value_expr(expr.left) and self._is_pure_value_expr(expr.right)
        if isinstance(expr, IndexExpr):
            return isinstance(expr.base, Ident) and self._is_pure_value_expr(expr.index)
        if isinstance(expr, CallExpr) and isinstance(expr.callee, Ident):
            cname = expr.callee.name
            if cname in self.preds:
                return all(self._is_pure_value_expr(a) for a in expr.args)
            if cname in self.contracts and cname not in self._impure_fns:
                return all(self._is_pure_value_expr(a) for a in expr.args)
        return False


def _sema_to_lean_mod_name(stem: str) -> str:
    parts = re.split(r"[^a-zA-Z0-9]+", stem)
    camel = "".join(p[:1].upper() + p[1:] for p in parts if p)
    if not camel or camel[0].isdigit():
        camel = "Zs" + camel
    return camel


def _sema_canon_file_id(p: Path) -> str:
    raw = str(p.resolve())
    if os.name == "nt":
        rp = raw.replace("\\", "/")
        if len(rp) >= 3 and rp[1:3] == ":/" and "a" <= rp[0] <= "z":
            return rp[0].upper() + rp[1:]
        return rp
    return raw


def _sema_rel_label(path: Path, project_root: Optional[Path]) -> str:
    rp = path.resolve()
    if project_root is not None:
        try:
            rel = rp.relative_to(project_root.resolve())
            return rel.as_posix() if os.name == "nt" else str(rel)
        except ValueError:
            pass
    return rp.as_posix() if os.name == "nt" else str(rp)


def resolve_zs_import_path(
    imp_name: str,
    *,
    importer_path: Optional[Path] = None,
    project_root: Optional[Path] = None,
) -> Optional[Path]:
    cands: List[Path] = []
    if importer_path is not None:
        cands.append(importer_path.resolve().parent / f"{imp_name}.zs")
    if project_root is not None:
        pr = project_root.resolve()
        cands.extend(
            [
                pr / "src" / f"{imp_name}.zs",
                pr / "examples" / f"{imp_name}.zs",
                pr / f"{imp_name}.zs",
            ]
        )
    elif importer_path is None:
        cwd = Path.cwd().resolve()
        cands.extend(
            [
                cwd / f"{imp_name}.zs",
                cwd / "src" / f"{imp_name}.zs",
                cwd / "examples" / f"{imp_name}.zs",
            ]
        )
    for c in cands:
        if c.is_file():
            return c.resolve()
    return None


def analyze(
    program: Program,
    *,
    source_path: Optional[Path] = None,
    project_root: Optional[Path] = None,
    source_label: Optional[str] = None,
    open_buffers: Optional[Dict[str, str]] = None,
) -> CheckedProgram:
    if not program.imports:
        lbl = source_label or (
            _sema_rel_label(source_path, project_root) if source_path is not None else None
        )
        return SemanticAnalyzer(
            program,
            source_path=source_path.resolve() if source_path is not None else None,
            source_label=lbl,
        ).check()

    from .parser import parse

    resolved_root_src = source_path.resolve() if source_path is not None else None
    eff_proj_root = project_root.resolve() if project_root is not None else (
        resolved_root_src.parent if resolved_root_src is not None else None
    )
    root_lbl = source_label or (
        _sema_rel_label(resolved_root_src, eff_proj_root)
        if resolved_root_src is not None
        else "<memory>"
    )
    root_cid = _sema_canon_file_id(resolved_root_src) if resolved_root_src is not None else "<memory>"

    loaded: Dict[str, ImportedModuleInfo] = {}
    topo_cids: List[str] = []
    dep_closure_by_cid: Dict[str, List[ImportedModuleInfo]] = {}
    seen_by_mod: Dict[str, Tuple[str, Path]] = {}
    seen_by_mod_lower: Dict[str, Tuple[str, str, Path]] = {}
    seen_by_stem_lower: Dict[str, Tuple[str, Path]] = {}

    def _register_file_id(cid: str, sp: Path, err_span: Span) -> None:
        mod_name = _sema_to_lean_mod_name(sp.stem)
        mod_low = mod_name.lower()
        stem_low = sp.stem.lower()
        if mod_name in seen_by_mod and seen_by_mod[mod_name][0] != cid:
            raise SemanticError(
                f"Module name collision '{mod_name}' between '{seen_by_mod[mod_name][1]}' and '{sp}'",
                err_span,
            )
        if stem_low in seen_by_stem_lower and seen_by_stem_lower[stem_low][0] != cid:
            raise SemanticError(
                f"Output stem collision '{sp.stem}' between '{seen_by_stem_lower[stem_low][1]}' and '{sp}'",
                err_span,
            )
        if mod_low in seen_by_mod_lower and seen_by_mod_lower[mod_low][0] != cid:
            prev_mod, prev_sp = seen_by_mod_lower[mod_low][1], seen_by_mod_lower[mod_low][2]
            raise SemanticError(
                f"Case-insensitive module name collision ('{prev_mod}' vs '{mod_name}') between '{prev_sp}' and '{sp}'",
                err_span,
            )
        seen_by_mod[mod_name] = (cid, sp)
        seen_by_mod_lower[mod_low] = (cid, mod_name, sp)
        seen_by_stem_lower[stem_low] = (cid, sp)

    if resolved_root_src is not None:
        _register_file_id(root_cid, resolved_root_src, Span(1, 1))

    def _load_dep(dep_path: Path, visiting: List[Tuple[str, str]], imp_span: Span) -> ImportedModuleInfo:
        cid = _sema_canon_file_id(dep_path)
        lbl = _sema_rel_label(dep_path, eff_proj_root)
        for idx, (vcid, _vlbl) in enumerate(visiting):
            if vcid == cid:
                chain = " -> ".join([v[1] for v in visiting[idx:]] + [lbl])
                raise SemanticError(f"Cyclic import detected: {chain}", imp_span)
        if cid in loaded:
            return loaded[cid]
        _register_file_id(cid, dep_path, imp_span)

        raw = (
            open_buffers[cid]
            if (open_buffers is not None and cid in open_buffers)
            else dep_path.read_text(encoding="utf-8")
        )
        dep_prog = parse(raw)
        next_visiting = visiting + [(cid, lbl)]
        sub_deps: List[ImportedModuleInfo] = []
        sub_seen: Set[str] = set()
        for sub_imp in dep_prog.imports:
            sub_path = resolve_zs_import_path(
                sub_imp.module_name,
                importer_path=dep_path,
                project_root=eff_proj_root,
            )
            if sub_path is None:
                expected_p = dep_path.parent / f"{sub_imp.module_name}.zs"
                raise SemanticError(
                    f"Imported module '{sub_imp.module_name}' not found (expected '{expected_p}')",
                    sub_imp.span,
                )
            sub_info = _load_dep(sub_path, next_visiting, sub_imp.span)
            sub_cid = _sema_canon_file_id(sub_path)
            for anc in dep_closure_by_cid.get(sub_cid, []):
                anc_cid = _sema_canon_file_id(anc.source_path) if anc.source_path else anc.module_name
                if anc_cid not in sub_seen:
                    sub_seen.add(anc_cid)
                    sub_deps.append(anc)
            if sub_cid not in sub_seen:
                sub_seen.add(sub_cid)
                sub_deps.append(sub_info)

        dep_checked = SemanticAnalyzer(
            dep_prog,
            imported_modules=sub_deps,
            source_path=dep_path,
            source_label=lbl,
        ).check()
        info = ImportedModuleInfo(
            module_name=_sema_to_lean_mod_name(dep_path.stem),
            stem=dep_path.stem,
            source_path=dep_path,
            source_label=lbl,
            checked=dep_checked,
        )
        loaded[cid] = info
        dep_closure_by_cid[cid] = sub_deps
        if cid not in topo_cids:
            topo_cids.append(cid)
        return info

    root_deps: List[ImportedModuleInfo] = []
    root_seen: Set[str] = set()
    init_visiting = [(root_cid, root_lbl)]
    for imp in program.imports:
        dep_p = resolve_zs_import_path(
            imp.module_name,
            importer_path=resolved_root_src,
            project_root=eff_proj_root,
        )
        if dep_p is None:
            exp = (
                (resolved_root_src.parent / f"{imp.module_name}.zs")
                if resolved_root_src is not None
                else Path(f"{imp.module_name}.zs")
            )
            raise SemanticError(
                f"Imported module '{imp.module_name}' not found (expected '{exp}')",
                imp.span,
            )
        dinfo = _load_dep(dep_p, init_visiting, imp.span)
        dcid = _sema_canon_file_id(dep_p)
        for anc in dep_closure_by_cid.get(dcid, []):
            anc_cid = _sema_canon_file_id(anc.source_path) if anc.source_path else anc.module_name
            if anc_cid not in root_seen:
                root_seen.add(anc_cid)
                root_deps.append(anc)
        if dcid not in root_seen:
            root_seen.add(dcid)
            root_deps.append(dinfo)

    return SemanticAnalyzer(
        program,
        imported_modules=root_deps,
        source_path=resolved_root_src,
        source_label=root_lbl,
    ).check()


def analyze_file(
    source_path: Path,
    *,
    project_root: Optional[Path] = None,
    source_text_override: Optional[str] = None,
    open_buffers: Optional[Dict[str, str]] = None,
) -> CheckedProgram:
    from .parser import parse

    rp = source_path.resolve()
    raw = (
        source_text_override
        if source_text_override is not None
        else rp.read_text(encoding="utf-8")
    )
    return analyze(
        parse(raw),
        source_path=rp,
        project_root=project_root,
        open_buffers=open_buffers,
    )
