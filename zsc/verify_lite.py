"""Fast Built-In Algebraic, Interval & Finite-Domain Obligation Verifier (`verify-lite`).

Inspects every extracted `ProofObligation` (`assumptions -> condition`) directly:
1. `PROVEN_ALGEBRAIC`: Discharged soundly by constant folding, hypothesis matching,
   exact non-wrapping 64-bit interval arithmetic `[lo, hi]`, and bitmask bounds laws
   (`(x & K) <= K`, `((x | K) & K) != 0`, `((x & ~K) & K) == 0`).
2. `PROVEN_EXHAUSTIVE_FINITE`: When free root variables are bounded to a small finite
   Cartesian product (<= 4,096 states) and expression evaluation is pure, checks 100%
   of the state space exhaustively.
3. `FALSIFIED`: Finds and shrinks a concrete assignment satisfying all path assumptions
   while violating the obligation condition (catching unprovable obligations or missing
   loop invariants before running Lean 4!).
4. `DEFERRED_TO_LEAN`: Unbounded 64-bit universal obligation that survived randomized
   & boundary falsification probes and awaits Lean 4 (`bv_decide` / tactic proof).
"""

from __future__ import annotations
from dataclasses import dataclass, field
import itertools
import random
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple
from .ast_nodes import (
    BinaryExpr,
    BoolLit,
    CallExpr,
    Expr,
    Ident,
    IndexExpr,
    IntLit,
    TypeExpr,
    UnaryExpr,
)
from .fuzzer import BOUNDARY_WORDS, MASK64, _shrink_u64_candidates
from .printer import format_expr
from .sema import BOOL_TYPE, U64_TYPE, CheckedProgram, FnContract, ProofObligation, free_idents, subst_expr


@dataclass
class ObligationVerdict:
    obligation: ProofObligation
    status: str  # PROVEN_ALGEBRAIC | PROVEN_EXHAUSTIVE_FINITE | DEFERRED_TO_LEAN | FALSIFIED
    reason: str
    counterexample: Optional[Dict[str, Any]] = None


@dataclass
class VerifyLiteSummary:
    verdicts: List[ObligationVerdict] = field(default_factory=list)

    @property
    def proven_algebraic(self) -> int:
        return sum(1 for v in self.verdicts if v.status == "PROVEN_ALGEBRAIC")

    @property
    def proven_finite(self) -> int:
        return sum(1 for v in self.verdicts if v.status == "PROVEN_EXHAUSTIVE_FINITE")

    @property
    def deferred_to_lean(self) -> int:
        return sum(1 for v in self.verdicts if v.status == "DEFERRED_TO_LEAN")

    @property
    def falsified(self) -> int:
        return sum(1 for v in self.verdicts if v.status == "FALSIFIED")


class _EvalTrap(Exception):
    pass


def _flatten_conjuncts(exprs: Sequence[Expr]) -> List[Expr]:
    out: List[Expr] = []
    for e in exprs:
        if isinstance(e, BinaryExpr) and e.op == "&&":
            out.extend(_flatten_conjuncts((e.left, e.right)))
        else:
            out.append(e)
    return out


class ObligationAnalyzer:
    def __init__(self, checked: CheckedProgram):
        self.checked = checked
        self.const_vals: Dict[str, Any] = {}
        for cname, (_t, cexpr) in checked.consts.items():
            self.const_vals[cname] = self._eval_pure(cexpr, {})

    def verify_all(self, max_finite_states: int = 4096, probe_budget: int = 400) -> VerifyLiteSummary:
        summary = VerifyLiteSummary()
        for c in self.checked.fn_contracts.values():
            if c.is_ext:
                continue
            for ob in c.obligations:
                summary.verdicts.append(
                    self.verify_obligation(ob, c, max_finite_states, probe_budget)
                )
        return summary

    def _expand_preds_and_consts(self, expr: Expr) -> Expr:
        if isinstance(expr, (IntLit, BoolLit)):
            return expr
        if isinstance(expr, Ident):
            if expr.name in self.const_vals:
                v = self.const_vals[expr.name]
                return BoolLit(v) if isinstance(v, bool) else IntLit(int(v))
            return expr
        if isinstance(expr, UnaryExpr):
            return UnaryExpr(expr.op, self._expand_preds_and_consts(expr.operand), expr.span)
        if isinstance(expr, BinaryExpr):
            return BinaryExpr(
                expr.op,
                self._expand_preds_and_consts(expr.left),
                self._expand_preds_and_consts(expr.right),
                expr.span,
            )
        if isinstance(expr, IndexExpr):
            return IndexExpr(
                expr.base,
                self._expand_preds_and_consts(expr.index),
                expr.span,
                expr.field_name,
            )
        if isinstance(expr, CallExpr) and isinstance(expr.callee, Ident):
            cname = expr.callee.name
            exp_args = tuple(self._expand_preds_and_consts(a) for a in expr.args)
            if cname in self.checked.preds:
                pdecl = self.checked.preds[cname]
                sub = {p.name: a for p, a in zip(pdecl.params, exp_args)}
                return self._expand_preds_and_consts(subst_expr(pdecl.body, sub))
            return CallExpr(expr.callee, exp_args, expr.span)
        return expr

    def _has_uninterpreted_ops(self, expr: Expr) -> bool:
        if isinstance(expr, (IntLit, BoolLit, Ident)):
            return False
        if isinstance(expr, IndexExpr):
            return True
        if isinstance(expr, UnaryExpr):
            if expr.op in ("#", "@"):
                return True
            return self._has_uninterpreted_ops(expr.operand)
        if isinstance(expr, BinaryExpr):
            return self._has_uninterpreted_ops(expr.left) or self._has_uninterpreted_ops(expr.right)
        if isinstance(expr, CallExpr):
            # Predicates were already expanded; remaining calls are functions
            return True
        return True

    def _eval_pure(self, expr: Expr, env: Dict[str, Any]) -> Any:
        if isinstance(expr, IntLit):
            return expr.value & MASK64
        if isinstance(expr, BoolLit):
            return expr.value
        if isinstance(expr, Ident):
            if expr.name in env:
                return env[expr.name]
            if expr.name in self.const_vals:
                return self.const_vals[expr.name]
            raise _EvalTrap(f"Unbound '{expr.name}'")
        if isinstance(expr, UnaryExpr):
            v = self._eval_pure(expr.operand, env)
            if expr.op == "-":
                return (-int(v)) & MASK64
            if expr.op == "~":
                return (~int(v)) & MASK64
            if expr.op == "!":
                return not bool(v)
            raise _EvalTrap(f"Unsupported unary '{expr.op}'")
        if isinstance(expr, BinaryExpr):
            if expr.op == "&&":
                lv = bool(self._eval_pure(expr.left, env))
                return lv and bool(self._eval_pure(expr.right, env))
            if expr.op == "||":
                lv = bool(self._eval_pure(expr.left, env))
                return lv or bool(self._eval_pure(expr.right, env))
            l = self._eval_pure(expr.left, env)
            r = self._eval_pure(expr.right, env)
            if expr.op == "+":
                return (int(l) + int(r)) & MASK64
            if expr.op == "-":
                return (int(l) - int(r)) & MASK64
            if expr.op == "*":
                return (int(l) * int(r)) & MASK64
            if expr.op == "/":
                if int(r) == 0:
                    raise _EvalTrap("div0")
                return (int(l) // int(r)) & MASK64
            if expr.op == "%":
                if int(r) == 0:
                    raise _EvalTrap("mod0")
                return (int(l) % int(r)) & MASK64
            if expr.op == "<<":
                if int(r) >= 64:
                    raise _EvalTrap("shl64")
                return (int(l) << int(r)) & MASK64
            if expr.op == ">>":
                if int(r) >= 64:
                    raise _EvalTrap("shr64")
                return (int(l) >> int(r)) & MASK64
            if expr.op == "&":
                return (int(l) & int(r)) & MASK64
            if expr.op == "|":
                return (int(l) | int(r)) & MASK64
            if expr.op == "^":
                return (int(l) ^ int(r)) & MASK64
            if expr.op == "==":
                return l == r
            if expr.op == "!=":
                return l != r
            if expr.op == "<":
                return int(l) < int(r)
            if expr.op == "<=":
                return int(l) <= int(r)
            if expr.op == ">":
                return int(l) > int(r)
            if expr.op == ">=":
                return int(l) >= int(r)
        if isinstance(expr, CallExpr) and isinstance(expr.callee, Ident):
            if expr.callee.name in self.checked.preds:
                exp = self._expand_preds_and_consts(expr)
                return self._eval_pure(exp, env)
        raise _EvalTrap(f"Cannot evaluate '{format_expr(expr)}' purely")

    def _compute_intervals(
        self, conjuncts: Sequence[Expr], var_types: Dict[str, TypeExpr]
    ) -> Tuple[Dict[str, Tuple[int, int]], Dict[str, Expr], bool]:
        """Propagates exact unsigned 64-bit `[lo, hi]` intervals and extracts acyclic
        `var == rhs` definitions. Returns `(intervals, defs, contradiction_found)`.
        """
        intervals: Dict[str, Tuple[int, int]] = {
            v: (0, MASK64) for v, t in var_types.items() if t == U64_TYPE
        }
        defs: Dict[str, Expr] = {}

        def eval_interval(e: Expr) -> Tuple[int, int]:
            if isinstance(e, IntLit):
                return (e.value, e.value)
            if isinstance(e, Ident) and e.name in intervals:
                return intervals[e.name]
            if isinstance(e, BinaryExpr):
                l_lo, l_hi = eval_interval(e.left)
                r_lo, r_hi = eval_interval(e.right)
                if e.op == "+" and (l_hi + r_hi) <= MASK64:
                    return (l_lo + r_lo, l_hi + r_hi)
                if e.op == "-" and l_lo >= r_hi:
                    return (l_lo - r_hi, l_hi - r_lo)
                if e.op == "*" and (l_hi * r_hi) <= MASK64:
                    return (l_lo * r_lo, l_hi * r_hi)
                if e.op == ">>" and r_lo == r_hi and 0 <= r_lo < 64:
                    return (l_lo >> r_lo, l_hi >> r_lo)
                if e.op == "<<" and r_lo == r_hi and 0 <= r_lo < 64 and (l_hi << r_lo) <= MASK64:
                    return (l_lo << r_lo, l_hi << r_lo)
                if e.op == "&":
                    if r_lo == r_hi:
                        return (0, min(l_hi, r_hi))
                    if l_lo == l_hi:
                        return (0, min(l_hi, r_hi))
                    return (0, min(l_hi, r_hi))
                if e.op == "%" and r_lo >= 1:
                    return (0, min(l_hi, r_hi - 1))
                if e.op == "/" and r_lo >= 1:
                    return (l_lo // r_hi, l_hi // r_lo)
            return (0, MASK64)

        def tighten(v: str, new_lo: int, new_hi: int) -> bool:
            if v not in intervals:
                return False
            old_lo, old_hi = intervals[v]
            lo = max(old_lo, new_lo)
            hi = min(old_hi, new_hi)
            if lo != old_lo or hi != old_hi:
                intervals[v] = (lo, hi)
                return True
            return False

        # Extract acyclic `let` equality definitions first
        for c in conjuncts:
            if (
                isinstance(c, BinaryExpr)
                and c.op == "=="
                and isinstance(c.left, Ident)
                and c.left.name in var_types
                and c.left.name not in defs
                and c.left.name not in free_idents(c.right)
            ):
                # Ensure acyclic wrt existing defs
                rhs_sub = subst_expr(c.right, defs)
                if c.left.name not in free_idents(rhs_sub):
                    defs[c.left.name] = rhs_sub

        for _pass in range(4):
            changed = False
            for c in conjuncts:
                if isinstance(c, BinaryExpr):
                    if isinstance(c.left, Ident) and c.left.name in intervals:
                        v = c.left.name
                        r_lo, r_hi = eval_interval(c.right)
                        if c.op == "==":
                            changed |= tighten(v, r_lo, r_hi)
                        elif c.op == "<":
                            changed |= tighten(v, 0, r_hi - 1)
                        elif c.op == "<=":
                            changed |= tighten(v, 0, r_hi)
                        elif c.op == ">":
                            changed |= tighten(v, r_lo + 1, MASK64)
                        elif c.op == ">=":
                            changed |= tighten(v, r_lo, MASK64)
                    if isinstance(c.right, Ident) and c.right.name in intervals:
                        v = c.right.name
                        l_lo, l_hi = eval_interval(c.left)
                        if c.op == "==":
                            changed |= tighten(v, l_lo, l_hi)
                        elif c.op == "<":
                            changed |= tighten(v, l_lo + 1, MASK64)
                        elif c.op == "<=":
                            changed |= tighten(v, l_lo, MASK64)
                        elif c.op == ">":
                            changed |= tighten(v, 0, l_hi - 1)
                        elif c.op == ">=":
                            changed |= tighten(v, 0, l_hi)
                    # `(v >> K) == 0` with 0 < K < 64 implies `v <= (1 << K) - 1`!
                    if (
                        c.op == "=="
                        and c.right == IntLit(0)
                        and isinstance(c.left, BinaryExpr)
                        and c.left.op == ">>"
                        and isinstance(c.left.left, Ident)
                        and isinstance(c.left.right, IntLit)
                        and 0 < c.left.right.value < 64
                    ):
                        k = c.left.right.value
                        changed |= tighten(c.left.left.name, 0, (1 << k) - 1)
                elif (
                    isinstance(c, UnaryExpr)
                    and c.op == "!"
                    and isinstance(c.operand, BinaryExpr)
                    and c.operand.op == "=="
                    and isinstance(c.operand.left, Ident)
                    and isinstance(c.operand.right, IntLit)
                ):
                    v = c.operand.left.name
                    k = c.operand.right.value
                    if v in intervals:
                        lo, hi = intervals[v]
                        if k == lo:
                            changed |= tighten(v, lo + 1, hi)
                        elif k == hi:
                            changed |= tighten(v, lo, hi - 1)

            for lo, hi in intervals.values():
                if lo > hi:
                    return intervals, defs, True
            if not changed:
                break

        return intervals, defs, False

    def _prove_algebraic_goal(
        self,
        goal: Expr,
        conjuncts: Sequence[Expr],
        intervals: Dict[str, Tuple[int, int]],
        defs: Dict[str, Expr],
    ) -> Optional[str]:
        # 1. Exact hypothesis match
        if goal in conjuncts:
            return "exact match with active path assumption"

        # Expand acyclic `let` defs inside goal for algebraic pattern checks
        g_sub = goal
        for _ in range(4):
            nxt = subst_expr(g_sub, defs)
            if nxt == g_sub:
                break
            g_sub = nxt
        if g_sub in conjuncts:
            return "matches active path assumption after let-unfolding"

        # 2. Constant folding if free of variables
        if not free_idents(g_sub) and not self._has_uninterpreted_ops(g_sub):
            try:
                if self._eval_pure(g_sub, {}) is True:
                    return f"evaluates to constant true ('{format_expr(g_sub)}')"
            except _EvalTrap:
                pass

        # 3. Interval arithmetic comparison proof (`lhs < rhs`, `lhs <= rhs`, `lhs != rhs`, `lhs == rhs`)
        def iv(e: Expr) -> Tuple[int, int]:
            if isinstance(e, IntLit):
                return (e.value, e.value)
            if isinstance(e, Ident) and e.name in intervals:
                return intervals[e.name]
            if isinstance(e, BinaryExpr):
                l0, l1 = iv(e.left)
                r0, r1 = iv(e.right)
                if e.op == "+" and (l1 + r1) <= MASK64:
                    return (l0 + r0, l1 + r1)
                if e.op == "-" and l0 >= r1:
                    return (l0 - r1, l1 - r0)
                if e.op == "*" and (l1 * r1) <= MASK64:
                    return (l0 * r0, l1 * r1)
                if e.op == ">>" and r0 == r1 and 0 <= r0 < 64:
                    return (l0 >> r0, l1 >> r0)
                if e.op == "<<" and r0 == r1 and 0 <= r0 < 64 and (l1 << r0) <= MASK64:
                    return (l0 << r0, l1 << r0)
                if e.op == "&":
                    return (0, min(l1, r1))
                if e.op == "%" and r0 >= 1:
                    return (0, min(l1, r1 - 1))
            return (0, MASK64)

        for candidate_g in (goal, g_sub):
            if isinstance(candidate_g, BinaryExpr):
                if candidate_g.op == "&&":
                    r1 = self._prove_algebraic_goal(candidate_g.left, conjuncts, intervals, defs)
                    r2 = self._prove_algebraic_goal(candidate_g.right, conjuncts, intervals, defs)
                    if r1 and r2:
                        return f"conjunction of ({r1}) and ({r2})"
                l0, l1 = iv(candidate_g.left)
                r0, r1 = iv(candidate_g.right)
                if candidate_g.op == "<" and l1 < r0:
                    return f"interval bound [{l0}, {l1}] < [{r0}, {r1}]"
                if candidate_g.op == "<=" and l1 <= r0:
                    return f"interval bound [{l0}, {l1}] <= [{r0}, {r1}]"
                if candidate_g.op == ">" and l0 > r1:
                    return f"interval bound [{l0}, {l1}] > [{r0}, {r1}]"
                if candidate_g.op == ">=" and l0 >= r1:
                    return f"interval bound [{l0}, {l1}] >= [{r0}, {r1}]"
                if candidate_g.op == "!=" and (l1 < r0 or r1 < l0):
                    return f"disjoint intervals [{l0}, {l1}] != [{r0}, {r1}]"
                if candidate_g.op == "==" and l0 == l1 == r0 == r1:
                    return f"singleton interval equality ({l0} == {r0})"
                if candidate_g.op in ("==", "<=", ">=") and candidate_g.left == candidate_g.right:
                    return "reflexivity"

                # Universal unsigned bitmask bound: `(a & b) <= a` and `(a & b) <= b`
                if (
                    candidate_g.op == "<="
                    and isinstance(candidate_g.left, BinaryExpr)
                    and candidate_g.left.op == "&"
                    and (
                        candidate_g.left.left == candidate_g.right
                        or candidate_g.left.right == candidate_g.right
                    )
                ):
                    return "unsigned bitmask reduction `(a & b) <= a`"
                if (
                    candidate_g.op == ">="
                    and isinstance(candidate_g.right, BinaryExpr)
                    and candidate_g.right.op == "&"
                    and (
                        candidate_g.right.left == candidate_g.left
                        or candidate_g.right.right == candidate_g.left
                    )
                ):
                    return "unsigned bitmask reduction `a >= (a & b)`"

                # Bitwise algebraic identities:
                # `((a & ~b) == 0)` when `a == (b & mask)` -> `((b & mask) & ~b) == 0`!
                if (
                    candidate_g.op == "=="
                    and candidate_g.right == IntLit(0)
                    and isinstance(candidate_g.left, BinaryExpr)
                    and candidate_g.left.op == "&"
                ):
                    and_l = candidate_g.left.left
                    and_r = candidate_g.left.right
                    # `(x & (~y)) == 0` where `x` is `(y & m)` or `(m & y)`
                    if isinstance(and_r, UnaryExpr) and and_r.op == "~":
                        y = and_r.operand
                        if and_l == y:
                            return "bitwise complement identity `(y & ~y) == 0`"
                        if isinstance(and_l, BinaryExpr) and and_l.op == "&" and (
                            and_l.left == y or and_l.right == y
                        ):
                            return "bitwise monotonicity identity `((y & m) & ~y) == 0`"
                    # `((x & (~mask)) & mask) == 0`
                    if (
                        isinstance(and_l, BinaryExpr)
                        and and_l.op == "&"
                        and isinstance(and_l.right, UnaryExpr)
                        and and_l.right.op == "~"
                        and and_l.right.operand == and_r
                    ):
                        return "bitwise clear-mask identity `((x & ~m) & m) == 0`"

                # `((x | m) & m) != 0` when `m` is proven nonzero (`m_lo >= 1`)
                if (
                    candidate_g.op == "!="
                    and candidate_g.right == IntLit(0)
                    and isinstance(candidate_g.left, BinaryExpr)
                    and candidate_g.left.op == "&"
                    and isinstance(candidate_g.left.left, BinaryExpr)
                    and candidate_g.left.left.op == "|"
                ):
                    or_e = candidate_g.left.left
                    m = candidate_g.left.right
                    m_lo, _ = iv(m)
                    if m_lo >= 1 and (or_e.right == m or or_e.left == m):
                        return "bitwise set-mask identity `((x | m) & m) != 0` for m > 0"

                # Modular power-of-two alignment preservation:
                # For `mask = (1 << k) - 1`, `((a + b) & mask) == 0` holds universally in BitVec 64
                # whenever `(a & mask) == 0` and `(b & mask) == 0`!
                if (
                    candidate_g.op == "=="
                    and candidate_g.right == IntLit(0)
                    and isinstance(candidate_g.left, BinaryExpr)
                    and candidate_g.left.op == "&"
                    and isinstance(candidate_g.left.right, IntLit)
                    and isinstance(candidate_g.left.left, BinaryExpr)
                    and candidate_g.left.left.op in ("+", "-")
                ):
                    mask_val = candidate_g.left.right.value
                    if mask_val > 0 and (mask_val & (mask_val + 1)) == 0:
                        a_e = candidate_g.left.left.left
                        b_e = candidate_g.left.left.right
                        a_aligned = BinaryExpr("==", BinaryExpr("&", a_e, IntLit(mask_val)), IntLit(0))
                        b_aligned = BinaryExpr("==", BinaryExpr("&", b_e, IntLit(mask_val)), IntLit(0))
                        r_a = self._prove_algebraic_goal(a_aligned, conjuncts, intervals, defs)
                        r_b = self._prove_algebraic_goal(b_aligned, conjuncts, intervals, defs)
                        if r_a and r_b:
                            return f"power-of-two alignment preserved modulo 2^64 (mask={hex(mask_val)})"

        return None

    def _prove_with_case_splits(
        self,
        goal: Expr,
        conjuncts: List[Expr],
        var_types: Dict[str, TypeExpr],
        depth: int,
    ) -> Optional[str]:
        intervals, defs, contradiction = self._compute_intervals(conjuncts, var_types)
        if contradiction:
            return "unreachable branch (contradictory bounds)"
        direct = self._prove_algebraic_goal(goal, conjuncts, intervals, defs)
        if direct is not None:
            return direct
        if depth < 4:
            for idx, c in enumerate(conjuncts):
                if isinstance(c, BinaryExpr) and c.op == "||":
                    base = conjuncts[:idx] + conjuncts[idx + 1 :]
                    left_cs = base + _flatten_conjuncts((c.left,))
                    right_cs = base + _flatten_conjuncts((c.right,))
                    r_left = self._prove_with_case_splits(goal, left_cs, var_types, depth + 1)
                    if r_left is not None:
                        r_right = self._prove_with_case_splits(goal, right_cs, var_types, depth + 1)
                        if r_right is not None:
                            return f"case-split Or.elim ({r_left}; {r_right})"
                    break
        return None

    def verify_obligation(
        self,
        ob: ProofObligation,
        c: FnContract,
        max_finite_states: int = 4096,
        probe_budget: int = 400,
    ) -> ObligationVerdict:
        exp_assumps = [self._expand_preds_and_consts(a) for a in ob.path_assumptions]
        exp_goal = self._expand_preds_and_consts(ob.condition)
        conjuncts = _flatten_conjuncts(exp_assumps)

        # Collect free variable physical types
        all_vars = set(free_idents(exp_goal))
        for a in conjuncts:
            all_vars |= free_idents(a)
        var_types: Dict[str, TypeExpr] = {}
        for p, pt in zip(c.params, c.param_phys_types):
            if p.name in all_vars:
                var_types[p.name] = pt
        for v, vt in c.local_phys_types.items():
            if v in all_vars and v not in var_types:
                var_types[v] = vt

        intervals, defs, contradiction = self._compute_intervals(conjuncts, var_types)
        if contradiction:
            return ObligationVerdict(
                obligation=ob,
                status="PROVEN_ALGEBRAIC",
                reason="unreachable path (contradictory interval bounds -> False)",
            )

        alg_reason = self._prove_with_case_splits(exp_goal, conjuncts, var_types, depth=0)
        if alg_reason is not None:
            return ObligationVerdict(
                obligation=ob,
                status="PROVEN_ALGEBRAIC",
                reason=alg_reason,
            )

        # Check if obligation can be evaluated purely over free root variables
        pure_eval = (not self._has_uninterpreted_ops(exp_goal)) and all(
            not self._has_uninterpreted_ops(a) for a in conjuncts
        )
        if not pure_eval or any(vt not in (U64_TYPE, BOOL_TYPE) for vt in var_types.values()):
            return ObligationVerdict(
                obligation=ob,
                status="DEFERRED_TO_LEAN",
                reason="involves memory/pointer or function calls; deferred to Lean 4 proof suite",
            )

        # Order derived `defs` topologically so root variables drive all derived `let` locals!
        root_vars = [v for v in var_types if v not in defs]
        derived_order: List[Tuple[str, Expr]] = []
        remaining_defs = dict(defs)
        while remaining_defs:
            progressed = False
            ready_set = set(root_vars) | {k for k, _ in derived_order}
            for k, rhs in list(remaining_defs.items()):
                if free_idents(rhs) <= ready_set:
                    derived_order.append((k, rhs))
                    del remaining_defs[k]
                    progressed = True
            if not progressed:
                # Cycle or unresolved dependency: promote remaining to root_vars
                for k in remaining_defs:
                    root_vars.append(k)
                break

        def evaluate_assignment(root_env: Dict[str, Any]) -> Optional[bool]:
            """Returns None if assumptions don't hold; True if goal holds; False if FALSIFIED!"""
            env = dict(root_env)
            try:
                for dk, drhs in derived_order:
                    env[dk] = self._eval_pure(drhs, env)
                for a in conjuncts:
                    if not bool(self._eval_pure(a, env)):
                        return None
                return bool(self._eval_pure(exp_goal, env))
            except _EvalTrap:
                return None

        # 2. Check if root variables form a small finite Cartesian product (<= max_finite_states)
        domain_lists: List[Sequence[Any]] = []
        total_states = 1
        finite_ok = True
        for rv in root_vars:
            vt = var_types[rv]
            if vt == BOOL_TYPE:
                dom: Sequence[Any] = (False, True)
            else:
                lo, hi = intervals.get(rv, (0, MASK64))
                span_size = hi - lo + 1
                if span_size > max_finite_states:
                    finite_ok = False
                    break
                dom = range(lo, hi + 1)
            total_states *= len(dom)
            if total_states > max_finite_states:
                finite_ok = False
                break
            domain_lists.append(dom)

        if finite_ok:
            checked_count = 0
            for combo in itertools.product(*domain_lists):
                root_env = dict(zip(root_vars, combo))
                res = evaluate_assignment(root_env)
                if res is False:
                    return ObligationVerdict(
                        obligation=ob,
                        status="FALSIFIED",
                        reason=f"counterexample found during exhaustive check ({total_states} states)",
                        counterexample=root_env,
                    )
                if res is True:
                    checked_count += 1
            return ObligationVerdict(
                obligation=ob,
                status="PROVEN_EXHAUSTIVE_FINITE",
                reason=f"exhaustively verified across all {total_states} domain state(s) ({checked_count} reachable)",
            )

        # 3. Unbounded 64-bit domain: probe boundary & interval-guided samples for counterexamples
        rng = random.Random(0xBEEF_2026)
        for trial in range(probe_budget):
            root_env = {}
            for rv in root_vars:
                vt = var_types[rv]
                if vt == BOOL_TYPE:
                    root_env[rv] = rng.choice((False, True))
                else:
                    lo, hi = intervals.get(rv, (0, MASK64))
                    if trial < len(BOUNDARY_WORDS) and lo <= BOUNDARY_WORDS[trial] <= hi:
                        root_env[rv] = BOUNDARY_WORDS[trial]
                    elif hi - lo <= 1_000_000:
                        root_env[rv] = rng.randint(lo, hi)
                    else:
                        pick = rng.randint(0, 3)
                        if pick == 0:
                            cands = [w for w in BOUNDARY_WORDS if lo <= w <= hi]
                            root_env[rv] = rng.choice(cands) if cands else lo
                        elif pick == 1:
                            root_env[rv] = lo
                        elif pick == 2:
                            root_env[rv] = hi
                        else:
                            root_env[rv] = rng.randint(lo, hi)
            res = evaluate_assignment(root_env)
            if res is False:
                shrunk = self._shrink_env(root_vars, var_types, root_env, evaluate_assignment)
                return ObligationVerdict(
                    obligation=ob,
                    status="FALSIFIED",
                    reason="obligation falsified by concrete counterexample",
                    counterexample=shrunk,
                )

        return ObligationVerdict(
            obligation=ob,
            status="DEFERRED_TO_LEAN",
            reason=f"survived {probe_budget} boundary/interval probes; universal 64-bit proof deferred to Lean 4",
        )

    @staticmethod
    def _shrink_env(
        root_vars: List[str],
        var_types: Dict[str, TypeExpr],
        init_env: Dict[str, Any],
        evaluate_assignment,
    ) -> Dict[str, Any]:
        best = dict(init_env)
        for _ in range(4):
            improved = False
            for rv in root_vars:
                if var_types[rv] == BOOL_TYPE and best[rv] is True:
                    trial = dict(best)
                    trial[rv] = False
                    if evaluate_assignment(trial) is False:
                        best = trial
                        improved = True
                elif var_types[rv] == U64_TYPE and isinstance(best[rv], int) and best[rv] > 0:
                    for cand in _shrink_u64_candidates(best[rv]):
                        trial = dict(best)
                        trial[rv] = cand
                        if evaluate_assignment(trial) is False:
                            best = trial
                            improved = True
                            break
            if not improved:
                break
        return best


def verify_lite(checked: CheckedProgram) -> VerifyLiteSummary:
    return ObligationAnalyzer(checked).verify_all()
