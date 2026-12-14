"""Canonical pretty-printer for Zs-0 ASTs.

Satisfies the round-trip invertibility law:
    parse(print_program(ast)) == ast
eliminating precedence or structural ambiguity between the parser and printer.
"""

from __future__ import annotations
from typing import List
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
    Stmt,
    TopDecl,
    TypeExpr,
    UnaryExpr,
    WhileStmt,
)
from .parser import PRECEDENCE


def format_type(t: TypeExpr) -> str:
    if isinstance(t, NamedType):
        if t.args:
            args_s = ", ".join(format_expr(a) for a in t.args)
            return f"{t.name}({args_s})"
        return t.name
    if isinstance(t, FnType):
        params_s = ", ".join(format_type(p) for p in t.param_types)
        if t.return_type is None:
            return f"fn({params_s}) -> ()"
        return f"fn({params_s}) -> {format_type(t.return_type)}"
    if isinstance(t, RefType):
        if isinstance(t.target, FnType):
            return f"({format_type(t.target)})#"
        return f"{format_type(t.target)}#"
    raise TypeError(f"Unknown TypeExpr: {t!r}")


def format_param(p: Param) -> str:
    if p.type_ann is None:
        return p.name
    return f"{p.name}: {format_type(p.type_ann)}"


def format_return_spec(ret: ReturnSpec) -> str:
    if ret.name is None and ret.type_ann is None:
        return "()"
    if ret.name is not None and ret.type_ann is not None:
        return f"({ret.name}: {format_type(ret.type_ann)})"
    if ret.name is not None:
        return f"({ret.name})"
    assert ret.type_ann is not None
    return format_type(ret.type_ann)


def format_expr(expr: Expr, parent_prec: int = 0, is_right_child: bool = False) -> str:
    if isinstance(expr, IntLit):
        if expr.raw and expr.raw.lower().startswith(("0x", "0b")):
            return expr.raw
        return str(expr.value)
    if isinstance(expr, BoolLit):
        return "true" if expr.value else "false"
    if isinstance(expr, Ident):
        return expr.name
    if isinstance(expr, UnaryExpr):
        inner = format_expr(expr.operand, parent_prec=100)
        if isinstance(expr.operand, BinaryExpr):
            inner = f"({format_expr(expr.operand)})"
        return f"{expr.op}{inner}"
    if isinstance(expr, IndexExpr):
        base_s = format_expr(expr.base, parent_prec=200)
        if isinstance(expr.base, (UnaryExpr, BinaryExpr)):
            base_s = f"({format_expr(expr.base)})"
        return f"{base_s}[{format_expr(expr.index)}]"
    if isinstance(expr, CallExpr):
        callee_s = format_expr(expr.callee)
        if not isinstance(expr.callee, (Ident, IndexExpr, CallExpr)):
            callee_s = f"({callee_s})"
        args_s = ", ".join(format_expr(a) for a in expr.args)
        return f"{callee_s}({args_s})"
    if isinstance(expr, BinaryExpr):
        my_prec = PRECEDENCE[expr.op]
        left_s = format_expr(expr.left, parent_prec=my_prec, is_right_child=False)
        right_s = format_expr(expr.right, parent_prec=my_prec, is_right_child=True)
        rendered = f"{left_s} {expr.op} {right_s}"
        need_parens = (my_prec < parent_prec) or (is_right_child and my_prec == parent_prec)
        return f"({rendered})" if need_parens else rendered
    raise TypeError(f"Unknown Expr: {expr!r}")


def _format_stmts(stmts: tuple[Stmt, ...], indent: int) -> List[str]:
    lines: List[str] = []
    pad = "    " * indent
    for st in stmts:
        if isinstance(st, LetStmt):
            s = f"{pad}let {st.name}"
            if st.type_ann is not None:
                s += f": {format_type(st.type_ann)}"
            if st.init is not None:
                s += f" = {format_expr(st.init)}"
            lines.append(s)
        elif isinstance(st, AssignStmt):
            lines.append(f"{pad}{format_expr(st.target)} = {format_expr(st.value)}")
        elif isinstance(st, MustStmt):
            if st.subject is not None and st.predicate_type is not None:
                lines.append(f"{pad}must({st.subject}: {format_type(st.predicate_type)})")
            else:
                lines.append(f"{pad}must({format_expr(st.expr)})")
        elif isinstance(st, IfStmt):
            lines.append(f"{pad}if {format_expr(st.cond)} {{")
            lines.extend(_format_stmts(st.then_body, indent + 1))
            if st.else_body:
                if len(st.else_body) == 1 and isinstance(st.else_body[0], IfStmt):
                    nested = _format_stmts(st.else_body, indent)
                    nested[0] = f"{pad}}} else {nested[0].lstrip()}"
                    lines.extend(nested)
                else:
                    lines.append(f"{pad}}} else {{")
                    lines.extend(_format_stmts(st.else_body, indent + 1))
                    lines.append(f"{pad}}}")
            else:
                lines.append(f"{pad}}}")
        elif isinstance(st, WhileStmt):
            hdr = f"{pad}while {format_expr(st.cond)}"
            if st.invariants:
                inv_s = ", ".join(format_expr(e) for e in st.invariants)
                hdr += f" invariant ({inv_s})"
            lines.append(f"{hdr} {{")
            lines.extend(_format_stmts(st.body, indent + 1))
            lines.append(f"{pad}}}")
        elif isinstance(st, ReturnStmt):
            if st.value is None:
                lines.append(f"{pad}return")
            else:
                lines.append(f"{pad}return {format_expr(st.value)}")
        elif isinstance(st, ExprStmt):
            lines.append(f"{pad}{format_expr(st.expr)}")
        else:
            raise TypeError(f"Unknown Stmt: {st!r}")
    return lines


def format_decl(d: TopDecl) -> str:
    if isinstance(d, ConstDecl):
        t_s = f": {format_type(d.type_ann)}" if d.type_ann else ""
        return f"const {d.name}{t_s} = {format_expr(d.value)}"
    if isinstance(d, MemDecl):
        if isinstance(d.elem_type, NamedType) and d.elem_type.name == "u64" and not d.elem_type.args:
            return f"mem {d.name}[{d.size}]"
        return f"mem {d.name}[{d.size}]: {format_type(d.elem_type)}"
    if isinstance(d, PredDecl):
        params_s = ", ".join(format_param(p) for p in d.params)
        return f"pred {d.name}({params_s}) {{\n    {format_expr(d.body)}\n}}"
    if isinstance(d, ExtFnDecl):
        params_s = ", ".join(format_param(p) for p in d.params)
        ret_s = f" -> {format_return_spec(d.ret)}" if d.ret is not None else ""
        where_s = ""
        if d.where_clauses:
            where_s = " where (" + ", ".join(format_expr(c) for c in d.where_clauses) + ")"
        return f"ext fn {d.name}({params_s}){ret_s}{where_s}"
    if isinstance(d, FnDecl):
        params_s = ", ".join(format_param(p) for p in d.params)
        ret_s = f" -> {format_return_spec(d.ret)}" if d.ret is not None else ""
        where_s = ""
        if d.where_clauses:
            where_s = "\nwhere (" + ", ".join(format_expr(c) for c in d.where_clauses) + ")"
        lines = [f"fn {d.name}({params_s}){ret_s}{where_s} {{"]
        lines.extend(_format_stmts(d.body, 1))
        lines.append("}")
        return "\n".join(lines)
    raise TypeError(f"Unknown TopDecl: {d!r}")


def print_program(prog: Program) -> str:
    return "\n\n".join(format_decl(d) for d in prog.decls) + ("\n" if prog.decls else "")
