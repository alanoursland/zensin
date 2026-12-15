"""Verified-Style `#![no_std]` Rust Backend for Zs-0.

Key properties:
- Zero `std` or heap dependency (`core::hint::unreachable_unchecked` only).
- Bit-exact 64-bit modular arithmetic via `.wrapping_add`, `.wrapping_sub`,
  `.wrapping_mul`, `.wrapping_neg`, and guarded `< 64` shifts.
- Avoids Rust 2024 `static_mut_refs` UB by using raw pointer projection (`&raw mut`)
  rather than intermediate `&mut` aliases on global `mem` regions and `#x` locals.
- Erases all `pred` definitions and `must(...)` proof obligations to zero instructions
  (`must(false)` lowers to diverging `unsafe { core::hint::unreachable_unchecked() }`,
  integrating seamlessly with `rustc`'s definite-assignment analysis!).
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
    RefType,
    ReturnStmt,
    Stmt,
    TypeExpr,
    UnaryExpr,
    WhileStmt,
)
from .sema import CheckedProgram, FnContract


RUST_PRELUDE = """// Auto-generated `#![no_std]` Rust output from Zs-0 proving compiler.
// Proof predicates (`pred`) and `must(...)` gates are erased to zero instructions.
#![allow(dead_code, unused_variables, unused_assignments, unused_comparisons, unused_mut, unused_unsafe, non_upper_case_globals, unused_parens, non_snake_case)]

pub type ZsTypeId = u64;

#[inline(always)]
fn zs_shl64(a: u64, sh: u64) -> u64 {
    if sh < 64 { a.wrapping_shl(sh as u32) } else { 0 }
}

#[inline(always)]
fn zs_shr64(a: u64, sh: u64) -> u64 {
    if sh < 64 { a.wrapping_shr(sh as u32) } else { 0 }
}

#[inline(always)]
fn zs_div64(a: u64, b: u64) -> u64 {
    if b != 0 { a / b } else { 0 }
}

#[inline(always)]
fn zs_mod64(a: u64, b: u64) -> u64 {
    if b != 0 { a % b } else { 0 }
}
"""


class RustEmitter:
    def __init__(
        self,
        checked: CheckedProgram,
        include_no_std_attr: bool = True,
        extern_c_abi: bool = False,
    ):
        self.checked = checked
        self.include_no_std_attr = include_no_std_attr
        self.extern_c_abi = extern_c_abi
        self.type_ids: Dict[str, int] = {"u64": 1, "Word": 1, "bool": 2}
        next_tid = 3
        for p_name in checked.preds:
            self.type_ids[p_name] = next_tid
            next_tid += 1

    def emit(self) -> str:
        parts: List[str] = []
        if self.include_no_std_attr:
            parts.append("#![no_std]")
        parts.append(RUST_PRELUDE)

        # Constants & contiguous `mem` arrays
        for d in self.checked.program.decls:
            if isinstance(d, ConstDecl):
                rt = self._rs_type(self.checked.consts[d.name][0])
                parts.append(f"pub const {d.name}: {rt} = {self._emit_expr(d.value)};")
            elif isinstance(d, MemDecl):
                m = self.checked.mems[d.name]
                et = self._rs_type(m.elem_type)
                z = "false" if et == "bool" else "0"
                mangle_attr = "#[no_mangle]\n" if self.extern_c_abi else ""
                parts.append(f"{mangle_attr}pub static mut {d.name}: [{et}; {m.capacity}] = [{z}; {m.capacity}];")

        # External hardware hooks (`ext fn`)
        ext_decls = [d for d in self.checked.program.decls if isinstance(d, ExtFnDecl)]
        if ext_decls:
            parts.append('\nextern "C" {')
            for ed in ext_decls:
                c = self.checked.fn_contracts[ed.name]
                parts.append(f"    pub {self._fn_sig(c, allow_mut_params=False)};")
            parts.append("}")

        # Functions (`pred` declarations intentionally erase to 0 bytes!)
        for d in self.checked.program.decls:
            if isinstance(d, FnDecl):
                parts.append("\n" + self._emit_fn(d))

        return "\n".join(parts) + "\n"

    def _rs_type(self, t: Optional[TypeExpr]) -> str:
        if t is None:
            return "()"
        if isinstance(t, NamedType):
            if t.name in ("u64", "Word"):
                return "u64"
            if t.name == "u8":
                return "u8"
            if t.name == "bytes":
                return "*const u8"
            if t.name == "mut_bytes":
                return "*mut u8"
            if t.name == "bool":
                return "bool"
            if t.name == "Type":
                return "ZsTypeId"
            if t.name == "void":
                return "()"
        if isinstance(t, RefType):
            if isinstance(t.target, FnType):
                p_s = ", ".join(self._rs_type(pt) for pt in t.target.param_types)
                abi_s = 'extern "C" ' if self.extern_c_abi else ""
                if t.target.return_type is None:
                    return f"{abi_s}fn({p_s})"
                return f"{abi_s}fn({p_s}) -> {self._rs_type(t.target.return_type)}"
            if isinstance(t.target, NamedType) and t.target.name == "Type":
                return "ZsTypeId"
            return f"*mut {self._rs_type(t.target)}"
        raise TypeError(f"Cannot lower type to Rust: {t!r}")

    def _fn_sig(self, c: FnContract, allow_mut_params: bool = True) -> str:
        mut_kw = "mut " if allow_mut_params else ""
        params_s = ", ".join(
            f"{mut_kw}{p.name}: {self._rs_type(pt)}"
            for p, pt in zip(c.params, c.param_phys_types)
        )
        if c.ret_phys_type is None:
            return f"fn {c.name}({params_s})"
        return f"fn {c.name}({params_s}) -> {self._rs_type(c.ret_phys_type)}"

    def _emit_fn(self, fn: FnDecl) -> str:
        c = self.checked.fn_contracts[fn.name]
        if self.extern_c_abi:
            prefix = '#[no_mangle]\npub extern "C" '
        else:
            prefix = "pub "
        lines = [f"{prefix}{self._fn_sig(c)} {{"]
        lines.extend(self._emit_stmts(fn.body, c, indent=1))
        lines.append("}")
        return "\n".join(lines)

    def _emit_stmts(self, stmts: Tuple[Stmt, ...], c: FnContract, indent: int) -> List[str]:
        lines: List[str] = []
        pad = "    " * indent
        for st in stmts:
            if isinstance(st, LetStmt):
                vt = self._rs_type(c.local_phys_types[st.name])
                if st.init is not None:
                    lines.append(f"{pad}let mut {st.name}: {vt} = {self._emit_expr(st.init)};")
                else:
                    lines.append(f"{pad}let mut {st.name}: {vt};")
            elif isinstance(st, AssignStmt):
                rhs = self._emit_expr(st.value)
                if isinstance(st.target, Ident):
                    lines.append(f"{pad}{st.target.name} = {rhs};")
                elif isinstance(st.target, IndexExpr) and isinstance(st.target.base, Ident):
                    arr = st.target.base.name
                    et = self._rs_type(self.checked.mems[arr].elem_type)
                    idx = self._emit_expr(self.checked.slot_index(st.target))
                    if et == "u8":
                        rhs = f"({rhs}) as u8"
                    lines.append(
                        f"{pad}{{ let __idx = ({idx}) as usize; let __val = {rhs}; "
                        f"unsafe {{ *(&raw mut {arr} as *mut {et}).add(__idx) = __val; }} }}"
                    )
                elif isinstance(st.target, UnaryExpr) and st.target.op == "@":
                    ptr = self._emit_expr(st.target.operand)
                    lines.append(
                        f"{pad}{{ let __ptr = {ptr}; let __val = {rhs}; "
                        f"unsafe {{ *__ptr = __val; }} }}"
                    )
            elif isinstance(st, MustStmt):
                if st.expr == BoolLit(False):
                    lines.append(f"{pad}unsafe {{ core::hint::unreachable_unchecked(); }}")
                # All other proven `must(...)` obligations erase to zero instructions!
            elif isinstance(st, IfStmt):
                lines.append(f"{pad}if {self._emit_expr(st.cond)} {{")
                lines.extend(self._emit_stmts(st.then_body, c, indent + 1))
                if st.else_body:
                    lines.append(f"{pad}}} else {{")
                    lines.extend(self._emit_stmts(st.else_body, c, indent + 1))
                lines.append(f"{pad}}}")
            elif isinstance(st, WhileStmt):
                lines.append(f"{pad}while {self._emit_expr(st.cond)} {{")
                lines.extend(self._emit_stmts(st.body, c, indent + 1))
                lines.append(f"{pad}}}")
            elif isinstance(st, ReturnStmt):
                if st.value is None:
                    lines.append(f"{pad}return;")
                else:
                    lines.append(f"{pad}return {self._emit_expr(st.value)};")
            elif isinstance(st, ExprStmt):
                lines.append(f"{pad}{self._emit_expr(st.expr)};")
        return lines

    def _emit_expr(self, expr: Expr) -> str:
        if isinstance(expr, IntLit):
            return f"{hex(expr.value)}u64" if expr.value >= 16 else f"{expr.value}u64"
        if isinstance(expr, BoolLit):
            return "true" if expr.value else "false"
        if isinstance(expr, Ident):
            return expr.name
        if isinstance(expr, UnaryExpr):
            if expr.op == "#":
                op = expr.operand
                if isinstance(op, Ident):
                    if op.name in self.type_ids:
                        return f"{self.type_ids[op.name]}u64"
                    if op.name in self.checked.fn_contracts:
                        fn_c = self.checked.fn_contracts[op.name]
                        fn_t = RefType(FnType(fn_c.param_phys_types, fn_c.ret_phys_type))
                        return f"({op.name} as {self._rs_type(fn_t)})"
                    return f"(&raw mut {op.name})"
                if isinstance(op, IndexExpr) and isinstance(op.base, Ident):
                    arr = op.base.name
                    et = self._rs_type(self.checked.mems[arr].elem_type)
                    idx_s = self._emit_expr(self.checked.slot_index(op))
                    return f"unsafe {{ (&raw mut {arr} as *mut {et}).add(({idx_s}) as usize) }}"
            inner = self._emit_expr(expr.operand)
            if expr.op == "@":
                return f"unsafe {{ *({inner}) }}"
            if expr.op == "-":
                return f"({inner}).wrapping_neg()"
            if expr.op == "~":
                return f"(!({inner}))"
            if expr.op == "!":
                return f"(!({inner}))"
        if isinstance(expr, BinaryExpr):
            l = self._emit_expr(expr.left)
            r = self._emit_expr(expr.right)
            if expr.op == "+":
                return f"({l}).wrapping_add({r})"
            if expr.op == "-":
                return f"({l}).wrapping_sub({r})"
            if expr.op == "*":
                return f"({l}).wrapping_mul({r})"
            if expr.op == "/":
                return f"zs_div64({l}, {r})"
            if expr.op == "%":
                return f"zs_mod64({l}, {r})"
            if expr.op == "<<":
                return f"zs_shl64({l}, {r})"
            if expr.op == ">>":
                return f"zs_shr64({l}, {r})"
            return f"({l} {expr.op} {r})"
        if isinstance(expr, IndexExpr) and isinstance(expr.base, Ident):
            arr = expr.base.name
            et = self._rs_type(self.checked.mems[arr].elem_type)
            idx_s = self._emit_expr(self.checked.slot_index(expr))
            load = f"unsafe {{ *(&raw const {arr} as *const {et}).add(({idx_s}) as usize) }}"
            return f"({load} as u64)" if et == "u8" else load
        if isinstance(expr, CallExpr):
            args_s = ", ".join(self._emit_expr(a) for a in expr.args)
            if isinstance(expr.callee, Ident):
                cname = expr.callee.name
                if cname in self.checked.fn_contracts and self.checked.fn_contracts[cname].is_ext:
                    return f"unsafe {{ {cname}({args_s}) }}"
                return f"{cname}({args_s})"
            assert isinstance(expr.callee, UnaryExpr) and expr.callee.op == "@"
            ptr_s = self._emit_expr(expr.callee.operand)
            return f"({ptr_s})({args_s})"
        raise TypeError(f"Unsupported Rust expression: {expr!r}")


def emit_rust(
    checked: CheckedProgram,
    include_no_std_attr: bool = True,
    extern_c_abi: bool = False,
) -> str:
    return RustEmitter(
        checked,
        include_no_std_attr=include_no_std_attr,
        extern_c_abi=extern_c_abi,
    ).emit()
