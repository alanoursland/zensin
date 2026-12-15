"""Static semantic analysis, definite-assignment checking, physical representation
inference, and contract ownership / proof-obligation extraction for Zs-0.
"""

from __future__ import annotations
from dataclasses import dataclass, field
from typing import Dict, FrozenSet, List, Optional, Set, Tuple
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


@dataclass
class CheckedProgram:
    program: Program
    consts: Dict[str, Tuple[TypeExpr, Expr]]
    mems: Dict[str, MemDecl]
    preds: Dict[str, PredDecl]
    fn_contracts: Dict[str, FnContract]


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


class SemanticAnalyzer:
    def __init__(self, program: Program):
        self.program = program
        self.consts: Dict[str, Tuple[TypeExpr, Expr]] = {}
        self.mems: Dict[str, MemDecl] = {}
        self.preds: Dict[str, PredDecl] = {}
        self.fns: Dict[str, FnDecl | ExtFnDecl] = {}
        self.contracts: Dict[str, FnContract] = {}
        self._impure_fns: Set[str] = set()

    def check(self) -> CheckedProgram:
        self._collect_top_decls()
        self._check_consts()
        self._check_preds()
        self._build_fn_headers()
        self._compute_impure_fns()
        for d in self.program.decls:
            if isinstance(d, FnDecl):
                self._check_fn_body(d)
        return CheckedProgram(
            program=self.program,
            consts=self.consts,
            mems=self.mems,
            preds=self.preds,
            fn_contracts=self.contracts,
        )

    # -----------------------------------------------------------------------
    # Pass 1: Top-Level Symbol Registration & Physical Type Resolution
    # -----------------------------------------------------------------------

    def _collect_top_decls(self) -> None:
        seen: Dict[str, Span] = {}
        for d in self.program.decls:
            if d.name in seen:
                raise SemanticError(
                    f"Duplicate top-level declaration '{d.name}' (first defined at {seen[d.name]})",
                    d.span,
                )
            seen[d.name] = d.span
            if isinstance(d, ConstDecl):
                self.consts[d.name] = (U64_TYPE, d.value)
            elif isinstance(d, MemDecl):
                phys = self._resolve_phys_type(d.elem_type, d.span, allow_preds=False)
                self.mems[d.name] = MemDecl(d.name, d.size, phys, d.span)
            elif isinstance(d, PredDecl):
                self.preds[d.name] = d
            elif isinstance(d, (FnDecl, ExtFnDecl)):
                self.fns[d.name] = d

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

    def _check_consts(self) -> None:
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

        env: Dict[str, TypeExpr] = {}
        for d in self.program.decls:
            if isinstance(d, ConstDecl):
                if _reads_mem(d.value):
                    raise SemanticError(
                        f"Constant '{d.name}' initializer cannot read runtime 'mem' arrays",
                        d.span,
                    )
                val_t = self._infer_expr_type(d.value, env, assigned=set(), contract=None)
                if d.type_ann is not None:
                    expected = self._resolve_phys_type(d.type_ann, d.span)
                    if val_t != expected:
                        raise SemanticError(
                            f"Constant '{d.name}' expected {format_type(expected)}, got {format_type(val_t)}",
                            d.span,
                        )
                self.consts[d.name] = (val_t, d.value)
                env[d.name] = val_t

    def _check_preds(self) -> None:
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

        checked_preds: Set[str] = set()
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

            # Classify `where (...)` clauses into Preconditions vs Postconditions
            header_env = {k: v[0] for k, v in self.consts.items()}
            for p, pt in zip(d.params, p_phys):
                header_env[p.name] = pt
            if ret_phys is not None:
                header_env[ret_name or "__ret"] = ret_phys

            for wc in d.where_clauses:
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
                        if callee_c.postconditions and all(
                            self._is_pure_value_expr(a) for a in st.init.args
                        ):
                            ret_key = callee_c.ret_name or "__ret"
                            sub_map = {ret_key: Ident(st.name, st.span)}
                            for p_obj, a_expr in zip(callee_c.params, st.init.args):
                                sub_map[p_obj.name] = a_expr
                            for post in callee_c.postconditions:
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
            return mem_decl.elem_type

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
            if contract is not None and isinstance(operand.base, Ident) and operand.base.name in self.mems:
                contract.writes_mem.add(operand.base.name)
            return RefType(elem_t)

        raise SemanticError(
            f"Cannot take '#' hash of temporary rvalue '{format_expr(operand)}'; bind it with 'let' first",
            sp,
        )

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
        for a in call.args:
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


def analyze(program: Program) -> CheckedProgram:
    return SemanticAnalyzer(program).check()
