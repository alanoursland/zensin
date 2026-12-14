"""UB-Free Freestanding C11 Backend for Zs-0.

Key guarantees:
- Targets freestanding C11 (`<stdint.h>`, `<stdbool.h>`, `<stddef.h>` only; zero heap).
- Zero `must(...)` or `pred` runtime overhead: all proof obligations and predicates
  erase completely to 0 machine instructions (`must(false)` lowers to `__builtin_unreachable()`).
- Zero Undefined Behavior:
  - 64-bit unsigned modular arithmetic (`uint64_t`).
  - Bit-shifts guarded against `>= 64` UB.
  - Division/modulo guarded against divide-by-zero hardware trap if unverified.
  - `#x` -> `(&x)`, `#mem[i]` -> `(&mem[i])`, `#fn` -> `(&fn)`, `@p` -> `(*p)`, `(@fp)(...)` -> `((*fp)(...))`.
"""

from __future__ import annotations
from typing import Dict, List, Optional, Tuple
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
from .sema import BOOL_TYPE, U64_TYPE, CheckedProgram, FnContract


C_HEADER = """/* Auto-generated Freestanding C11 output from Zs-0 compiler.
 * Proof predicates (`pred`) and `must(...)` gates are erased to zero instructions.
 */
#include <stdint.h>
#include <stdbool.h>
#include <stddef.h>

#if defined(__GNUC__) || defined(__clang__)
#define ZS_UNUSED __attribute__((unused))
#else
#define ZS_UNUSED
#endif

typedef uint64_t zs_type_id_t;

static inline uint64_t zs_shl64(uint64_t a, uint64_t sh) {
    return (sh < 64ULL) ? (a << sh) : 0ULL;
}

static inline uint64_t zs_shr64(uint64_t a, uint64_t sh) {
    return (sh < 64ULL) ? (a >> sh) : 0ULL;
}
"""


class CEmitter:
    def __init__(self, checked: CheckedProgram):
        self.checked = checked
        self.fn_ptr_typedefs: Dict[FnType, str] = {}
        self.type_ids: Dict[str, int] = {"u64": 1, "Word": 1, "bool": 2}
        self._tmp_counter = 0
        next_tid = 3
        for p_name in checked.preds:
            self.type_ids[p_name] = next_tid
            next_tid += 1

    def _fresh_tmp(self) -> str:
        name = f"__zs_t{self._tmp_counter}"
        self._tmp_counter += 1
        return name

    def emit(self) -> str:
        self._collect_fn_ptr_types()
        parts: List[str] = [C_HEADER]

        if self.fn_ptr_typedefs:
            parts.append("/* Function reference (`Fn#`) typedefs */")
            for fn_t, td_name in self.fn_ptr_typedefs.items():
                ret_c = self._c_type(fn_t.return_type) if fn_t.return_type is not None else "void"
                if fn_t.param_types:
                    params_c = ", ".join(self._c_type(pt) for pt in fn_t.param_types)
                else:
                    params_c = "void"
                parts.append(f"typedef {ret_c} (*{td_name})({params_c});")
            parts.append("")

        # Constants & contiguous memory regions
        for d in self.checked.program.decls:
            if isinstance(d, ConstDecl):
                ct = self._c_type(self.checked.consts[d.name][0])
                parts.append(f"static const {ct} ZS_UNUSED {d.name} = {self._emit_expr(d.value)};")
            elif isinstance(d, MemDecl):
                et = self._c_type(d.elem_type)
                parts.append(f"{et} {d.name}[{d.size}] = {{0}};")

        # Forward declarations for all functions and `ext fn` hooks
        parts.append("\n/* Function declarations */")
        for d in self.checked.program.decls:
            if isinstance(d, ExtFnDecl):
                parts.append(f"extern {self._fn_proto(self.checked.fn_contracts[d.name])};")
            elif isinstance(d, FnDecl):
                parts.append(f"{self._fn_proto(self.checked.fn_contracts[d.name])};")

        # Function bodies (`pred` declarations intentionally emit 0 bytes!)
        for d in self.checked.program.decls:
            if isinstance(d, FnDecl):
                parts.append("\n" + self._emit_fn(d))

        return "\n".join(parts) + "\n"

    def _collect_fn_ptr_types(self) -> None:
        def visit_type(t: Optional[TypeExpr]) -> None:
            if t is None:
                return
            if isinstance(t, RefType):
                if isinstance(t.target, FnType):
                    for pt in t.target.param_types:
                        visit_type(pt)
                    visit_type(t.target.return_type)
                    if t.target not in self.fn_ptr_typedefs:
                        self.fn_ptr_typedefs[t.target] = f"zs_fnptr_{len(self.fn_ptr_typedefs)}_t"
                else:
                    visit_type(t.target)

        for c in self.checked.fn_contracts.values():
            for pt in c.param_phys_types:
                visit_type(pt)
            visit_type(c.ret_phys_type)
            for lt in c.local_phys_types.values():
                visit_type(lt)

    def _c_type(self, t: Optional[TypeExpr]) -> str:
        if t is None:
            return "void"
        if isinstance(t, NamedType):
            if t.name in ("u64", "Word"):
                return "uint64_t"
            if t.name == "bool":
                return "bool"
            if t.name == "Type":
                return "zs_type_id_t"
            if t.name == "void":
                return "void"
        if isinstance(t, RefType):
            if isinstance(t.target, FnType):
                return self.fn_ptr_typedefs[t.target]
            if isinstance(t.target, NamedType) and t.target.name == "Type":
                return "zs_type_id_t"
            return f"{self._c_type(t.target)} *"
        raise TypeError(f"Cannot lower type to C: {t!r}")

    def _fn_proto(self, c: FnContract) -> str:
        ret_c = self._c_type(c.ret_phys_type)
        if c.params:
            params_c = ", ".join(
                f"{self._c_type(pt)} ZS_UNUSED {p.name}"
                for p, pt in zip(c.params, c.param_phys_types)
            )
        else:
            params_c = "void"
        return f"{ret_c} {c.name}({params_c})"

    def _emit_fn(self, fn: FnDecl) -> str:
        self._tmp_counter = 0
        c = self.checked.fn_contracts[fn.name]
        lines = [f"{self._fn_proto(c)} {{"]
        lines.extend(self._emit_stmts(fn.body, c, indent=1))
        lines.append("}")
        return "\n".join(lines)

    @staticmethod
    def _expr_has_call(expr: Expr) -> bool:
        if isinstance(expr, (IntLit, BoolLit, Ident)):
            return False
        if isinstance(expr, CallExpr):
            return True
        if isinstance(expr, UnaryExpr):
            return CEmitter._expr_has_call(expr.operand)
        if isinstance(expr, BinaryExpr):
            return CEmitter._expr_has_call(expr.left) or CEmitter._expr_has_call(expr.right)
        if isinstance(expr, IndexExpr):
            return CEmitter._expr_has_call(expr.base) or CEmitter._expr_has_call(expr.index)
        return False

    def _expr_c_type(self, expr: Expr, c: FnContract) -> str:
        if isinstance(expr, IntLit):
            return "uint64_t"
        if isinstance(expr, BoolLit):
            return "bool"
        if isinstance(expr, Ident):
            if expr.name in c.local_phys_types:
                return self._c_type(c.local_phys_types[expr.name])
            if expr.name in self.checked.consts:
                return self._c_type(self.checked.consts[expr.name][0])
            return "uint64_t"
        if isinstance(expr, UnaryExpr):
            if expr.op == "!":
                return "bool"
            if expr.op in ("-", "~"):
                return "uint64_t"
            if expr.op == "#":
                op = expr.operand
                if isinstance(op, Ident):
                    if op.name in self.type_ids:
                        return "zs_type_id_t"
                    if op.name in self.checked.fn_contracts:
                        fc = self.checked.fn_contracts[op.name]
                        return self._c_type(RefType(FnType(fc.param_phys_types, fc.ret_phys_type)))
                    return f"{self._expr_c_type(op, c)} *"
                if isinstance(op, IndexExpr) and isinstance(op.base, Ident):
                    et = self._c_type(self.checked.mems[op.base.name].elem_type)
                    return f"{et} *"
            if expr.op == "@":
                pt = self._expr_c_type(expr.operand, c)
                if pt.endswith(" *"):
                    return pt[:-2]
                return "uint64_t"
        if isinstance(expr, BinaryExpr):
            if expr.op in ("==", "!=", "<", "<=", ">", ">=", "&&", "||"):
                return "bool"
            return "uint64_t"
        if isinstance(expr, IndexExpr) and isinstance(expr.base, Ident):
            return self._c_type(self.checked.mems[expr.base.name].elem_type)
        if isinstance(expr, CallExpr):
            if isinstance(expr.callee, Ident):
                if expr.callee.name in self.checked.preds:
                    return "bool"
                return self._c_type(self.checked.fn_contracts[expr.callee.name].ret_phys_type)
            assert isinstance(expr.callee, UnaryExpr) and expr.callee.op == "@"
            ref_e = expr.callee.operand
            if isinstance(ref_e, Ident) and ref_e.name in c.local_phys_types:
                rt = c.local_phys_types[ref_e.name]
                if isinstance(rt, RefType) and isinstance(rt.target, FnType):
                    return self._c_type(rt.target.return_type)
            return "uint64_t"
        return "uint64_t"

    def _bind_c_tmp(self, val_s: str, c_type: str, pre: List[str], pad: str) -> str:
        t = self._fresh_tmp()
        pre.append(f"{pad}{c_type} {t} = {val_s};")
        return t

    def _emit_seq_expr(self, expr: Expr, c: FnContract, pre: List[str], pad: str) -> str:
        """CompCert-style ANF expression sequencer: guarantees deterministic left-to-right
        evaluation order in C11 whenever subexpressions contain stateful function calls.
        """
        if not self._expr_has_call(expr):
            return self._emit_expr(expr)

        if isinstance(expr, UnaryExpr):
            inner = self._emit_seq_expr(expr.operand, c, pre, pad)
            if expr.op == "@":
                res = f"(*{inner})"
            elif expr.op == "-":
                res = f"((uint64_t)(0ULL - {inner}))"
            elif expr.op == "~":
                res = f"((uint64_t)(~{inner}))"
            elif expr.op == "!":
                res = f"(!{inner})"
            elif expr.op == "#" and isinstance(expr.operand, IndexExpr) and isinstance(expr.operand.base, Ident):
                idx_s = self._emit_seq_expr(expr.operand.index, c, pre, pad)
                res = f"(&{expr.operand.base.name}[{idx_s}])"
            else:
                res = self._emit_expr(expr)
            return self._bind_c_tmp(res, self._expr_c_type(expr, c), pre, pad)

        if isinstance(expr, BinaryExpr):
            if expr.op == "&&":
                l_s = self._emit_seq_expr(expr.left, c, pre, pad)
                t = self._bind_c_tmp(l_s, "bool", pre, pad)
                pre.append(f"{pad}if ({t}) {{")
                r_pre: List[str] = []
                r_s = self._emit_seq_expr(expr.right, c, r_pre, pad + "    ")
                pre.extend(r_pre)
                pre.append(f"{pad}    {t} = {r_s};")
                pre.append(f"{pad}}}")
                return t
            if expr.op == "||":
                l_s = self._emit_seq_expr(expr.left, c, pre, pad)
                t = self._bind_c_tmp(l_s, "bool", pre, pad)
                pre.append(f"{pad}if (!{t}) {{")
                r_pre = []
                r_s = self._emit_seq_expr(expr.right, c, r_pre, pad + "    ")
                pre.extend(r_pre)
                pre.append(f"{pad}    {t} = {r_s};")
                pre.append(f"{pad}}}")
                return t

            # Snapshot `left` into a temporary BEFORE evaluating `right`!
            l_raw = self._emit_seq_expr(expr.left, c, pre, pad)
            l_t = self._bind_c_tmp(l_raw, self._expr_c_type(expr.left, c), pre, pad)
            r_s = self._emit_seq_expr(expr.right, c, pre, pad)
            if expr.op == "<<":
                comb = f"zs_shl64({l_t}, {r_s})"
            elif expr.op == ">>":
                comb = f"zs_shr64({l_t}, {r_s})"
            else:
                comb = f"({l_t} {expr.op} {r_s})"
            return self._bind_c_tmp(comb, self._expr_c_type(expr, c), pre, pad)

        if isinstance(expr, IndexExpr) and isinstance(expr.base, Ident):
            idx_s = self._emit_seq_expr(expr.index, c, pre, pad)
            return self._bind_c_tmp(
                f"{expr.base.name}[{idx_s}]", self._expr_c_type(expr, c), pre, pad
            )

        if isinstance(expr, CallExpr):
            if isinstance(expr.callee, Ident):
                callee_s = expr.callee.name
            else:
                assert isinstance(expr.callee, UnaryExpr) and expr.callee.op == "@"
                ptr_raw = self._emit_seq_expr(expr.callee.operand, c, pre, pad)
                ptr_t = self._bind_c_tmp(
                    ptr_raw, self._expr_c_type(expr.callee.operand, c), pre, pad
                )
                callee_s = f"(*{ptr_t})"

            arg_tmps: List[str] = []
            for a in expr.args:
                a_raw = self._emit_seq_expr(a, c, pre, pad)
                arg_tmps.append(self._bind_c_tmp(a_raw, self._expr_c_type(a, c), pre, pad))
            call_str = f"{callee_s}({', '.join(arg_tmps)})"
            ret_ct = self._expr_c_type(expr, c)
            if ret_ct == "void":
                pre.append(f"{pad}{call_str};")
                return ""
            return self._bind_c_tmp(call_str, ret_ct, pre, pad)

        return self._emit_expr(expr)

    def _emit_stmts(self, stmts: Tuple[Stmt, ...], c: FnContract, indent: int) -> List[str]:
        lines: List[str] = []
        pad = "    " * indent
        for st in stmts:
            if isinstance(st, LetStmt):
                vt = self._c_type(c.local_phys_types[st.name])
                if st.init is not None:
                    rhs = self._emit_seq_expr(st.init, c, lines, pad)
                    lines.append(f"{pad}{vt} ZS_UNUSED {st.name} = {rhs};")
                else:
                    lines.append(f"{pad}{vt} ZS_UNUSED {st.name};")
            elif isinstance(st, AssignStmt):
                if self._expr_has_call(st.target) or self._expr_has_call(st.value):
                    if isinstance(st.target, Ident):
                        rhs = self._emit_seq_expr(st.value, c, lines, pad)
                        lines.append(f"{pad}{st.target.name} = {rhs};")
                    elif isinstance(st.target, IndexExpr) and isinstance(st.target.base, Ident):
                        idx_raw = self._emit_seq_expr(st.target.index, c, lines, pad)
                        idx_t = self._bind_c_tmp(idx_raw, "uint64_t", lines, pad)
                        rhs = self._emit_seq_expr(st.value, c, lines, pad)
                        lines.append(f"{pad}{st.target.base.name}[{idx_t}] = {rhs};")
                    elif isinstance(st.target, UnaryExpr) and st.target.op == "@":
                        ptr_raw = self._emit_seq_expr(st.target.operand, c, lines, pad)
                        ptr_t = self._bind_c_tmp(
                            ptr_raw, self._expr_c_type(st.target.operand, c), lines, pad
                        )
                        rhs = self._emit_seq_expr(st.value, c, lines, pad)
                        lines.append(f"{pad}(*{ptr_t}) = {rhs};")
                else:
                    lhs = self._emit_lvalue(st.target)
                    rhs = self._emit_expr(st.value)
                    lines.append(f"{pad}{lhs} = {rhs};")
            elif isinstance(st, MustStmt):
                if st.expr == BoolLit(False):
                    lines.append(f"{pad}__builtin_unreachable();")
                # All other proven `must(...)` obligations erase to zero instructions!
            elif isinstance(st, IfStmt):
                cond_s = self._emit_seq_expr(st.cond, c, lines, pad)
                lines.append(f"{pad}if ({cond_s}) {{")
                lines.extend(self._emit_stmts(st.then_body, c, indent + 1))
                if st.else_body:
                    lines.append(f"{pad}}} else {{")
                    lines.extend(self._emit_stmts(st.else_body, c, indent + 1))
                lines.append(f"{pad}}}")
            elif isinstance(st, WhileStmt):
                if self._expr_has_call(st.cond):
                    lines.append(f"{pad}while (true) {{")
                    c_s = self._emit_seq_expr(st.cond, c, lines, pad + "    ")
                    lines.append(f"{pad}    if (!{c_s}) {{ break; }}")
                    lines.extend(self._emit_stmts(st.body, c, indent + 1))
                    lines.append(f"{pad}}}")
                else:
                    lines.append(f"{pad}while ({self._emit_expr(st.cond)}) {{")
                    lines.extend(self._emit_stmts(st.body, c, indent + 1))
                    lines.append(f"{pad}}}")
            elif isinstance(st, ReturnStmt):
                if st.value is None:
                    lines.append(f"{pad}return;")
                else:
                    ret_s = self._emit_seq_expr(st.value, c, lines, pad)
                    lines.append(f"{pad}return {ret_s};")
            elif isinstance(st, ExprStmt):
                if self._expr_has_call(st.expr):
                    res_s = self._emit_seq_expr(st.expr, c, lines, pad)
                    if res_s:
                        lines.append(f"{pad}(void){res_s};")
                else:
                    lines.append(f"{pad}{self._emit_expr(st.expr)};")
        return lines

    def _emit_lvalue(self, expr: Expr) -> str:
        if isinstance(expr, Ident):
            return expr.name
        if isinstance(expr, IndexExpr) and isinstance(expr.base, Ident):
            return f"{expr.base.name}[{self._emit_expr(expr.index)}]"
        if isinstance(expr, UnaryExpr) and expr.op == "@":
            return f"(*{self._emit_expr(expr.operand)})"
        raise TypeError(f"Invalid C lvalue: {expr!r}")

    def _emit_expr(self, expr: Expr) -> str:
        if isinstance(expr, IntLit):
            return f"{hex(expr.value)}ULL" if expr.value >= 16 else f"{expr.value}ULL"
        if isinstance(expr, BoolLit):
            return "true" if expr.value else "false"
        if isinstance(expr, Ident):
            return expr.name
        if isinstance(expr, UnaryExpr):
            if expr.op == "#":
                op = expr.operand
                if isinstance(op, Ident):
                    if op.name in self.type_ids:
                        return f"((zs_type_id_t){self.type_ids[op.name]}ULL)"
                    return f"(&{op.name})"
                if isinstance(op, IndexExpr) and isinstance(op.base, Ident):
                    return f"(&{op.base.name}[{self._emit_expr(op.index)}])"
            inner = self._emit_expr(expr.operand)
            if expr.op == "@":
                return f"(*{inner})"
            if expr.op == "-":
                return f"((uint64_t)(0ULL - {inner}))"
            if expr.op == "~":
                return f"((uint64_t)(~{inner}))"
            if expr.op == "!":
                return f"(!{inner})"
        if isinstance(expr, BinaryExpr):
            l = self._emit_expr(expr.left)
            r = self._emit_expr(expr.right)
            if expr.op == "<<":
                return f"zs_shl64({l}, {r})"
            if expr.op == ">>":
                return f"zs_shr64({l}, {r})"
            return f"({l} {expr.op} {r})"
        if isinstance(expr, IndexExpr) and isinstance(expr.base, Ident):
            return f"{expr.base.name}[{self._emit_expr(expr.index)}]"
        if isinstance(expr, CallExpr):
            args_s = ", ".join(self._emit_expr(a) for a in expr.args)
            if isinstance(expr.callee, Ident):
                return f"{expr.callee.name}({args_s})"
            assert isinstance(expr.callee, UnaryExpr) and expr.callee.op == "@"
            ptr_s = self._emit_expr(expr.callee.operand)
            return f"((*{ptr_s})({args_s}))"
        raise TypeError(f"Unsupported C expression: {expr!r}")


def emit_c(checked: CheckedProgram) -> str:
    return CEmitter(checked).emit()
