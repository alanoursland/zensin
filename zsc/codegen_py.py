"""Deterministic 64-bit Python simulation & contract-checking backend for Zs-0."""

from __future__ import annotations
from types import ModuleType
from typing import Dict, List, Optional, Set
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
    Ident,
    IfStmt,
    IndexExpr,
    IntLit,
    LetStmt,
    MemDecl,
    MustStmt,
    PredDecl,
    ReturnStmt,
    Stmt,
    UnaryExpr,
    WhileStmt,
)
from .printer import format_expr
from .sema import CheckedProgram, FnContract, byte_view, subst_expr


RUNTIME_PRELUDE = '''"""Auto-generated Zs-0 Python simulation module."""
from __future__ import annotations

MASK64 = 0xFFFF_FFFF_FFFF_FFFF


class ZsError(Exception):
    """Base exception for Zs-0 runtime traps and contract failures."""


class ZsMustError(ZsError):
    """Raised when a `must(...)`, precondition, postcondition, or invariant fails."""


class ZsTrapError(ZsError):
    """Raised on hardware/UB trap (division by zero, shift >= 64, out-of-bounds index)."""


class _Cell:
    __slots__ = ("val",)
    def __init__(self, val=0):
        self.val = val


class ZsVarRef:
    __slots__ = ("cell", "name")
    def __init__(self, cell: _Cell, name: str = ""):
        self.cell = cell
        self.name = name
    def read(self):
        return self.cell.val
    def write(self, val) -> None:
        self.cell.val = val
    def __eq__(self, other: object) -> bool:
        return isinstance(other, ZsVarRef) and self.cell is other.cell
    def __repr__(self) -> str:
        return f"#var({self.name}={self.cell.val!r})"


class ZsMemRef:
    __slots__ = ("arr", "idx", "name")
    def __init__(self, arr: list, idx: int, name: str = ""):
        if idx < 0 or idx >= len(arr):
            raise ZsTrapError(f"Out-of-bounds hash #{name}[{idx}] (size {len(arr)})")
        self.arr = arr
        self.idx = idx
        self.name = name
    def read(self):
        return self.arr[self.idx]
    def write(self, val) -> None:
        self.arr[self.idx] = val
    def __eq__(self, other: object) -> bool:
        return isinstance(other, ZsMemRef) and self.arr is other.arr and self.idx == other.idx
    def __repr__(self) -> str:
        return f"#{self.name}[{self.idx}]"


class ZsFnRef:
    __slots__ = ("fn", "name")
    def __init__(self, fn, name: str):
        self.fn = fn
        self.name = name
    def call(self, *args):
        return self.fn(*args)
    def __eq__(self, other: object) -> bool:
        return isinstance(other, ZsFnRef) and self.name == other.name
    def __repr__(self) -> str:
        return f"#{self.name}"


class ZsTypeRef:
    __slots__ = ("name",)
    def __init__(self, name: str):
        self.name = name
    def __eq__(self, other: object) -> bool:
        return isinstance(other, ZsTypeRef) and self.name == other.name
    def __repr__(self) -> str:
        return f"#{self.name}"


def _u64_div(a: int, b: int, loc: str) -> int:
    if b == 0:
        raise ZsTrapError(f"Division by zero at {loc}")
    return (a // b) & MASK64


def _u64_mod(a: int, b: int, loc: str) -> int:
    if b == 0:
        raise ZsTrapError(f"Modulo by zero at {loc}")
    return (a % b) & MASK64


def _u64_shl(a: int, sh: int, loc: str) -> int:
    if sh < 0 or sh >= 64:
        raise ZsTrapError(f"Left shift count {sh} >= 64 at {loc}")
    return (a << sh) & MASK64


def _u64_shr(a: int, sh: int, loc: str) -> int:
    if sh < 0 or sh >= 64:
        raise ZsTrapError(f"Right shift count {sh} >= 64 at {loc}")
    return (a >> sh) & MASK64


def _mem_get(arr: list, name: str, idx: int, loc: str):
    if idx < 0 or idx >= len(arr):
        raise ZsTrapError(f"Out-of-bounds read {name}[{idx}] (size {len(arr)}) at {loc}")
    return arr[idx]


def _mem_set(arr: list, name: str, idx: int, val, loc: str) -> None:
    if idx < 0 or idx >= len(arr):
        raise ZsTrapError(f"Out-of-bounds write {name}[{idx}] (size {len(arr)}) at {loc}")
    if isinstance(arr, bytearray) and not 0 <= val < 256:
        raise ZsMustError(f"Byte value out of range at {loc}")
    arr[idx] = val


def _field_value(pred, value, loc):
    if not pred(value):
        raise ZsMustError(f"Field predicate {pred.__name__} failed at {loc}")
    return value


def _byte_slice(ref, count, writable):
    if not isinstance(ref, ZsMemRef) or not isinstance(ref.arr, bytearray):
        raise ZsTrapError("Expected a byte buffer")
    if not 0 <= count <= len(ref.arr) - ref.idx:
        raise ZsTrapError(f"Out-of-bounds byte slice at {ref.name}[{ref.idx}]")
    view = memoryview(ref.arr)[ref.idx:ref.idx + count]
    return view if writable else view.toreadonly()


_EXT_HOOKS = {}

def register_ext(name: str, fn) -> None:
    _EXT_HOOKS[name] = fn
'''


class PythonEmitter:
    def __init__(self, checked: CheckedProgram):
        self.checked = checked
        self.fn_names = set(checked.fn_contracts.keys())
        self.pred_names = set(checked.preds.keys())
        self.mem_names = set(checked.mems.keys())

    def emit(self) -> str:
        out: List[str] = [RUNTIME_PRELUDE]

        # Memory reset table for reproducible fuzzing & fault injection
        mem_inits: List[str] = []
        for d in self.checked.program.decls:
            if isinstance(d, ConstDecl):
                out.append(f"{d.name} = {self._emit_expr(d.value, set())}")
            elif isinstance(d, MemDecl):
                m = self.checked.mems[d.name]
                init = f"bytearray({m.size})" if m.is_byte else f"[0] * {m.capacity}"
                out.append(f"{d.name} = {init}")
                mem_inits.append(f"    {d.name}[:] = {init}")
            elif isinstance(d, PredDecl):
                p_list = ", ".join(p.name for p in d.params)
                body_s = self._emit_expr(d.body, set())
                out.append(f"\ndef {d.name}({p_list}) -> bool:\n    return bool({body_s})")
            elif isinstance(d, ExtFnDecl):
                out.append(self._emit_ext_fn(d))
            elif isinstance(d, FnDecl):
                out.append(self._emit_fn(d))

        out.append("\ndef reset_all_mem() -> None:")
        if mem_inits:
            out.extend(mem_inits)
        else:
            out.append("    pass")
        return "\n".join(out) + "\n"

    def _emit_ext_fn(self, d: ExtFnDecl) -> str:
        c = self.checked.fn_contracts[d.name]
        p_list = ", ".join(p.name for p in d.params)
        lines = [f"\ndef {d.name}({p_list}):"]
        for pre in c.preconditions:
            cond_s = self._emit_expr(pre, set())
            msg = f"Precondition failed in ext '{d.name}': {format_expr(pre)}"
            lines.append(f"    if not ({cond_s}): raise ZsMustError({msg!r})")
        lines.append(
            f"    if {d.name!r} not in _EXT_HOOKS:\n"
            f"        raise ZsTrapError(\"Unbound ext fn '{d.name}' called in Python simulation\")"
        )
        borrows = []
        for p, pt in zip(d.params, c.param_phys_types):
            view = byte_view(pt)
            if view:
                writable, i = view
                borrows.append(f"_byte_slice({p.name}, {d.params[i].name}, {writable}) as {p.name}")
        if borrows:
            lines.append(f"    with {', '.join(borrows)}:")
        pad = "        " if borrows else "    "
        lines.append(f"{pad}_res = _EXT_HOOKS[{d.name!r}]({p_list})")
        if c.ret_phys_type is not None and c.postconditions:
            ret_var = c.ret_name or "__ret"
            for post in c.postconditions:
                inst = subst_expr(post, {ret_var: Ident("_res")})
                cond_s = self._emit_expr(inst, set())
                msg = f"Postcondition failed in ext '{d.name}': {format_expr(post)}"
                lines.append(f"    if not ({cond_s}): raise ZsMustError({msg!r})")
        lines.append("    return _res")
        return "\n".join(lines)

    def _emit_fn(self, fn: FnDecl) -> str:
        c = self.checked.fn_contracts[fn.name]
        boxed = c.referenced_locals
        p_list = ", ".join(p.name for p in fn.params)
        lines = [f"\ndef {fn.name}({p_list}):"]

        # Wrap referenced parameters into _Cell so `#param` can mutate them cleanly
        for p in fn.params:
            if p.name in boxed:
                lines.append(f"    {p.name} = _Cell({p.name})")

        # Entry preconditions
        for pre in c.preconditions:
            cond_s = self._emit_expr(pre, boxed)
            msg = f"Precondition failed at '{fn.name}' ({fn.span}): {format_expr(pre)}"
            lines.append(f"    if not ({cond_s}): raise ZsMustError({msg!r})")

        body_lines = self._emit_stmts(fn.body, c, boxed, indent=1)
        if not body_lines:
            lines.append("    pass")
        else:
            lines.extend(body_lines)
        return "\n".join(lines)

    def _emit_stmts(
        self, stmts: tuple[Stmt, ...], c: FnContract, boxed: Set[str], indent: int
    ) -> List[str]:
        lines: List[str] = []
        pad = "    " * indent
        for st in stmts:
            if isinstance(st, LetStmt):
                init_s = self._emit_expr(st.init, boxed) if st.init is not None else "None"
                if st.name in boxed:
                    lines.append(f"{pad}{st.name} = _Cell({init_s})")
                else:
                    lines.append(f"{pad}{st.name} = {init_s}")
            elif isinstance(st, AssignStmt):
                val_s = self._emit_expr(st.value, boxed)
                if isinstance(st.target, Ident):
                    if st.target.name in boxed:
                        lines.append(f"{pad}{st.target.name}.val = {val_s}")
                    else:
                        lines.append(f"{pad}{st.target.name} = {val_s}")
                elif isinstance(st.target, IndexExpr) and isinstance(st.target.base, Ident):
                    arr_name = st.target.base.name
                    idx_s = self._slot(st.target, boxed)
                    if st.target.field_name:
                        m = self.checked.mems[arr_name]
                        f = next(f for f in m.fields if f.name == st.target.field_name)
                        if f.type_ann.name in self.pred_names:
                            val_s = f"_field_value({f.type_ann.name}, {val_s}, {str(st.span)!r})"
                    lines.append(f"{pad}_mem_set({arr_name}, {arr_name!r}, {idx_s}, {val_s}, {str(st.span)!r})")
                elif isinstance(st.target, UnaryExpr) and st.target.op == "@":
                    ptr_s = self._emit_expr(st.target.operand, boxed)
                    lines.append(f"{pad}({ptr_s}).write({val_s})")
            elif isinstance(st, MustStmt):
                cond_s = self._emit_expr(st.expr, boxed)
                msg = f"must({format_expr(st.expr)}) failed in '{c.name}' at {st.span}"
                lines.append(f"{pad}if not ({cond_s}): raise ZsMustError({msg!r})")
            elif isinstance(st, IfStmt):
                lines.append(f"{pad}if {self._emit_expr(st.cond, boxed)}:")
                then_l = self._emit_stmts(st.then_body, c, boxed, indent + 1)
                lines.extend(then_l or [f"{pad}    pass"])
                if st.else_body:
                    lines.append(f"{pad}else:")
                    else_l = self._emit_stmts(st.else_body, c, boxed, indent + 1)
                    lines.extend(else_l or [f"{pad}    pass"])
            elif isinstance(st, WhileStmt):
                for inv in st.invariants:
                    inv_s = self._emit_expr(inv, boxed)
                    msg = f"Loop invariant failed on entry in '{c.name}' at {inv.span}: {format_expr(inv)}"
                    lines.append(f"{pad}if not ({inv_s}): raise ZsMustError({msg!r})")
                lines.append(f"{pad}while {self._emit_expr(st.cond, boxed)}:")
                body_l = self._emit_stmts(st.body, c, boxed, indent + 1)
                lines.extend(body_l or [f"{pad}    pass"])
                for inv in st.invariants:
                    inv_s = self._emit_expr(inv, boxed)
                    msg = f"Loop invariant broken after iteration in '{c.name}' at {inv.span}: {format_expr(inv)}"
                    lines.append(f"{pad}    if not ({inv_s}): raise ZsMustError({msg!r})")
            elif isinstance(st, ReturnStmt):
                if st.value is None:
                    lines.append(f"{pad}return None")
                else:
                    val_s = self._emit_expr(st.value, boxed)
                    if c.postconditions:
                        lines.append(f"{pad}_ret_val = {val_s}")
                        ret_key = c.ret_name or "__ret"
                        for post in c.postconditions:
                            cond_s = self._emit_expr_with_override(post, boxed, {ret_key: "_ret_val"})
                            msg = f"Postcondition failed in '{c.name}' at {st.span}: {format_expr(post)}"
                            lines.append(f"{pad}if not ({cond_s}): raise ZsMustError({msg!r})")
                        lines.append(f"{pad}return _ret_val")
                    else:
                        lines.append(f"{pad}return {val_s}")
            elif isinstance(st, ExprStmt):
                lines.append(f"{pad}{self._emit_expr(st.expr, boxed)}")
        return lines

    def _emit_expr_with_override(
        self, expr: Expr, boxed: Set[str], overrides: Dict[str, str]
    ) -> str:
        if isinstance(expr, Ident) and expr.name in overrides:
            return overrides[expr.name]
        if isinstance(expr, UnaryExpr) and expr.op != "#":
            inner = self._emit_expr_with_override(expr.operand, boxed, overrides)
            if expr.op == "@":
                return f"({inner}).read()"
            if expr.op == "-":
                return f"((-{inner}) & MASK64)"
            if expr.op == "~":
                return f"((~{inner}) & MASK64)"
            if expr.op == "!":
                return f"(not ({inner}))"
        if isinstance(expr, BinaryExpr):
            l = self._emit_expr_with_override(expr.left, boxed, overrides)
            r = self._emit_expr_with_override(expr.right, boxed, overrides)
            return self._combine_binary(expr.op, l, r, str(expr.span))
        if isinstance(expr, CallExpr):
            args_s = ", ".join(self._emit_expr_with_override(a, boxed, overrides) for a in expr.args)
            if isinstance(expr.callee, Ident):
                return f"{expr.callee.name}({args_s})"
            ptr_s = self._emit_expr_with_override(expr.callee.operand, boxed, overrides)  # type: ignore[union-attr]
            return f"({ptr_s}).call({args_s})"
        if isinstance(expr, IndexExpr) and isinstance(expr.base, Ident):
            arr = expr.base.name
            idx_s = self._slot(expr, boxed, overrides)
            return f"_mem_get({arr}, {arr!r}, {idx_s}, {str(expr.span)!r})"
        return self._emit_expr(expr, boxed)

    def _slot(self, access: IndexExpr, boxed: Set[str], overrides: Optional[Dict[str, str]] = None) -> str:
        # Keep the product unbounded in simulation to trap even wrapping row indices.
        i = self._emit_expr_with_override(access.index, boxed, overrides or {})
        fields = self.checked.mems[access.base.name].fields
        if not fields:
            return i
        offset = next(j for j, f in enumerate(fields) if f.name == access.field_name)
        return f"(({i}) * {len(fields)} + {offset})"

    def _emit_expr(self, expr: Expr, boxed: Set[str]) -> str:
        if isinstance(expr, IntLit):
            return hex(expr.value) if expr.value >= 16 else str(expr.value)
        if isinstance(expr, BoolLit):
            return "True" if expr.value else "False"
        if isinstance(expr, Ident):
            if expr.name in boxed:
                return f"{expr.name}.val"
            return expr.name
        if isinstance(expr, UnaryExpr):
            if expr.op == "#":
                op = expr.operand
                if isinstance(op, Ident):
                    if op.name in self.fn_names:
                        return f"ZsFnRef({op.name}, {op.name!r})"
                    if op.name in self.pred_names or op.name in ("u64", "Word", "bool"):
                        return f"ZsTypeRef({op.name!r})"
                    return f"ZsVarRef({op.name}, {op.name!r})"
                if isinstance(op, IndexExpr) and isinstance(op.base, Ident):
                    idx_s = self._slot(op, boxed)
                    return f"ZsMemRef({op.base.name}, {idx_s}, {op.base.name!r})"
            inner = self._emit_expr(expr.operand, boxed)
            if expr.op == "@":
                return f"({inner}).read()"
            if expr.op == "-":
                return f"((-{inner}) & MASK64)"
            if expr.op == "~":
                return f"((~{inner}) & MASK64)"
            if expr.op == "!":
                return f"(not ({inner}))"
        if isinstance(expr, BinaryExpr):
            l = self._emit_expr(expr.left, boxed)
            r = self._emit_expr(expr.right, boxed)
            return self._combine_binary(expr.op, l, r, str(expr.span))
        if isinstance(expr, IndexExpr) and isinstance(expr.base, Ident):
            arr = expr.base.name
            idx_s = self._slot(expr, boxed)
            return f"_mem_get({arr}, {arr!r}, {idx_s}, {str(expr.span)!r})"
        if isinstance(expr, CallExpr):
            args_s = ", ".join(self._emit_expr(a, boxed) for a in expr.args)
            if isinstance(expr.callee, Ident):
                return f"{expr.callee.name}({args_s})"
            assert isinstance(expr.callee, UnaryExpr) and expr.callee.op == "@"
            ptr_s = self._emit_expr(expr.callee.operand, boxed)
            return f"({ptr_s}).call({args_s})"
        raise TypeError(f"Unsupported expr in PythonEmitter: {expr!r}")

    @staticmethod
    def _combine_binary(op: str, l: str, r: str, loc: str) -> str:
        if op in ("+", "-", "*"):
            return f"(({l} {op} {r}) & MASK64)"
        if op == "/":
            return f"_u64_div({l}, {r}, {loc!r})"
        if op == "%":
            return f"_u64_mod({l}, {r}, {loc!r})"
        if op == "<<":
            return f"_u64_shl({l}, {r}, {loc!r})"
        if op == ">>":
            return f"_u64_shr({l}, {r}, {loc!r})"
        if op in ("&", "|", "^"):
            return f"(({l} {op} {r}) & MASK64)"
        if op in ("==", "!=", "<", "<=", ">", ">="):
            return f"({l} {op} {r})"
        if op == "&&":
            return f"(({l}) and ({r}))"
        if op == "||":
            return f"(({l}) or ({r}))"
        raise ValueError(f"Unknown binary op '{op}'")


def emit_python(checked: CheckedProgram) -> str:
    return PythonEmitter(checked).emit()


def load_python_module(checked: CheckedProgram, module_name: str = "zs_sim") -> ModuleType:
    code = emit_python(checked)
    mod = ModuleType(module_name)
    exec(compile(code, f"<{module_name}>", "exec"), mod.__dict__)
    return mod
