"""Canonical pretty-printer and comment-preserving formatter for Zs-0 ASTs.

Satisfies:
1. AST round-trip invertibility:
       parse(print_program(ast)) == ast
2. Lossless comment preservation (`format_source_preserving_comments`):
       parse(format_source_preserving_comments(src)) == parse(src)
       extract_comment_texts(format_source_preserving_comments(src)) == extract_comment_texts(src)
"""

from __future__ import annotations
from dataclasses import dataclass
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
    ImportDecl,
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
    StructDecl,
    TopDecl,
    TypeExpr,
    UnaryExpr,
    WhileStmt,
)
from .parser import PRECEDENCE, parse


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
        suffix = f".{expr.field_name}" if expr.field_name else ""
        return f"{base_s}[{format_expr(expr.index)}]{suffix}"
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


def _format_stmts(stmts: Tuple[Stmt, ...], indent: int) -> List[str]:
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
    if isinstance(d, StructDecl):
        fields = "\n".join(f"    {format_param(f)}" for f in d.fields)
        return f"struct {d.name} {{\n{fields}\n}}"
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


def format_import(imp: ImportDecl) -> str:
    return f"import {imp.module_name}"


def print_program(prog: Program) -> str:
    sections: List[str] = []
    if prog.imports:
        sections.append("\n".join(format_import(imp) for imp in prog.imports))
    for d in prog.decls:
        sections.append(format_decl(d))
    return ("\n\n".join(sections) + "\n") if sections else ""


# ---------------------------------------------------------------------------
# Comment-Preserving Canonical Source Formatter
# ---------------------------------------------------------------------------


@dataclass
class _ScannedComment:
    start_line: int
    end_line: int
    text: str
    kind: str  # "standalone" | "eol" | "midline"
    preceded_by_blank: bool = False


def _scan_comments_and_braces(
    source: str,
) -> Tuple[List[_ScannedComment], Dict[int, int]]:
    """Extracts all `//` and nestable `/* ... */` comments with their line roles,
    plus a map `{open_brace_line: matching_close_brace_line}` (first `{` on a line -> its `}`).
    """
    comments: List[_ScannedComment] = []
    brace_stack: List[int] = []
    brace_close_by_open: Dict[int, int] = {}

    n = len(source)
    i = 0
    line = 1
    code_on_line = False
    line_blank_prev = False
    current_line_is_blank = True

    while i < n:
        ch = source[i]
        if ch == "\r":
            i += 1
            continue
        if ch == "\n":
            if current_line_is_blank:
                line_blank_prev = True
            else:
                line_blank_prev = False
            line += 1
            code_on_line = False
            current_line_is_blank = True
            i += 1
            continue
        if ch in (" ", "\t"):
            i += 1
            continue

        # Single-line comment `// ...`
        if ch == "/" and i + 1 < n and source[i + 1] == "/":
            start_i = i
            start_ln = line
            had_code_before = code_on_line
            while i < n and source[i] not in ("\n", "\r"):
                i += 1
            raw_c = source[start_i:i].rstrip()
            comments.append(
                _ScannedComment(
                    start_line=start_ln,
                    end_line=start_ln,
                    text=raw_c,
                    kind="eol" if had_code_before else "standalone",
                    preceded_by_blank=(not had_code_before) and line_blank_prev,
                )
            )
            current_line_is_blank = False
            continue

        # Nestable block comment `/* ... */`
        if ch == "/" and i + 1 < n and source[i + 1] == "*":
            start_i = i
            start_ln = line
            had_code_before = code_on_line
            depth = 1
            i += 2
            while i < n and depth > 0:
                if source[i] == "\n":
                    line += 1
                    i += 1
                elif source[i] == "/" and i + 1 < n and source[i + 1] == "*":
                    depth += 1
                    i += 2
                elif source[i] == "*" and i + 1 < n and source[i + 1] == "/":
                    depth -= 1
                    i += 2
                else:
                    i += 1
            end_ln = line
            raw_c = source[start_i:i]
            # Check if non-comment code follows on `end_ln`
            j = i
            has_code_after = False
            while j < n and source[j] not in ("\n", "\r"):
                if source[j] not in (" ", "\t"):
                    if not (
                        source[j] == "/"
                        and j + 1 < n
                        and source[j + 1] in ("/", "*")
                    ):
                        has_code_after = True
                    break
                j += 1

            if has_code_after:
                ckind = "midline"
            elif had_code_before:
                ckind = "eol"
            else:
                ckind = "standalone"

            comments.append(
                _ScannedComment(
                    start_line=start_ln,
                    end_line=end_ln,
                    text=raw_c,
                    kind=ckind,
                    preceded_by_blank=(ckind == "standalone") and line_blank_prev,
                )
            )
            current_line_is_blank = False
            if has_code_after:
                code_on_line = True
            continue

        # Code character
        current_line_is_blank = False
        code_on_line = True
        if ch == "{":
            brace_stack.append(line)
        elif ch == "}" and brace_stack:
            open_ln = brace_stack.pop()
            # Keep outermost `{` on `open_ln` if multiple braces share a line
            brace_close_by_open[open_ln] = line
        i += 1

    return comments, brace_close_by_open


def extract_comment_texts(source: str) -> List[str]:
    """Returns every comment token (`//...` and `/*...*/`) in source order."""
    scanned, _ = _scan_comments_and_braces(source)
    return [c.text.strip() for c in scanned]


class _CommentWeavingPrinter:
    def __init__(self, prog: Program, source: str) -> None:
        self.prog = prog
        self.source = source
        self.comments, self.brace_close = _scan_comments_and_braces(source)
        self.standalone: List[_ScannedComment] = [
            c for c in self.comments if c.kind == "standalone"
        ]
        self.eol_by_line: Dict[int, List[str]] = {}
        for c in self.comments:
            if c.kind == "eol":
                self.eol_by_line.setdefault(c.start_line, []).append(c.text)
        self.has_midline: bool = any(c.kind == "midline" for c in self.comments)
        self._st_idx: int = 0
        self._consumed_eol_lines: set[int] = set()

    def _take_eol(self, start_line: int, end_line: Optional[int] = None) -> str:
        hi = end_line if end_line is not None else start_line
        parts: List[str] = []
        for ln in range(start_line, hi + 1):
            if ln not in self._consumed_eol_lines and ln in self.eol_by_line:
                self._consumed_eol_lines.add(ln)
                parts.extend(self.eol_by_line[ln])
        return ("  " + " ".join(parts)) if parts else ""

    def _flush_standalone_up_to(
        self, max_line: int, indent: int, out: List[str], allow_leading_blank: bool = True
    ) -> None:
        pad = "    " * indent
        while self._st_idx < len(self.standalone) and self.standalone[self._st_idx].start_line <= max_line:
            c = self.standalone[self._st_idx]
            self._st_idx += 1
            if c.preceded_by_blank and allow_leading_blank and out and out[-1] != "" and not out[-1].endswith("{"):
                out.append("")
            c_lines = c.text.splitlines()
            if len(c_lines) == 1:
                out.append(f"{pad}{c_lines[0].strip()}")
            else:
                out.append(f"{pad}{c_lines[0].strip()}")
                for sub in c_lines[1:]:
                    out.append(f"{pad}{sub.strip()}" if sub.strip() else "")

    def _find_open_brace_line(self, start_line: int, fallback: int) -> int:
        for ln in range(start_line, fallback + 5):
            if ln in self.brace_close:
                return ln
        return start_line

    def render(self) -> str:
        out: List[str] = []
        for idx, imp in enumerate(self.prog.imports):
            self._flush_standalone_up_to(
                imp.span.line,
                indent=0,
                out=out,
                allow_leading_blank=(idx > 0 or bool(out)),
            )
            out.append(f"import {imp.module_name}{self._take_eol(imp.span.line)}")

        for idx, d in enumerate(self.prog.decls):
            if (idx > 0 or self.prog.imports) and out and out[-1] != "":
                out.append("")
            self._flush_standalone_up_to(
                d.span.line,
                indent=0,
                out=out,
                allow_leading_blank=(idx > 0 or bool(out)),
            )
            self._emit_decl(d, out)

        # Flush any trailing EOF comments
        if self._st_idx < len(self.standalone):
            if out and out[-1] != "":
                out.append("")
            self._flush_standalone_up_to(10**9, indent=0, out=out, allow_leading_blank=True)

        return ("\n".join(out).rstrip() + "\n") if out else ""

    def _emit_decl(self, d: TopDecl, out: List[str]) -> None:
        if isinstance(d, ConstDecl):
            t_s = f": {format_type(d.type_ann)}" if d.type_ann else ""
            out.append(f"const {d.name}{t_s} = {format_expr(d.value)}{self._take_eol(d.span.line)}")
            return

        if isinstance(d, StructDecl):
            last = d.fields[-1].span.line if d.fields else d.span.line
            open_ln = self._find_open_brace_line(d.span.line, last)
            close_ln = self.brace_close.get(open_ln, last + 1)
            out.append(f"struct {d.name} {{{self._take_eol(d.span.line, open_ln)}")
            for f in d.fields:
                self._flush_standalone_up_to(f.span.line, indent=1, out=out)
                out.append(f"    {format_param(f)}{self._take_eol(f.span.line)}")
            self._flush_standalone_up_to(close_ln - 1, indent=1, out=out)
            out.append(f"}}{self._take_eol(close_ln)}")
            return

        if isinstance(d, MemDecl):
            if isinstance(d.elem_type, NamedType) and d.elem_type.name == "u64" and not d.elem_type.args:
                base = f"mem {d.name}[{d.size}]"
            else:
                base = f"mem {d.name}[{d.size}]: {format_type(d.elem_type)}"
            out.append(f"{base}{self._take_eol(d.span.line)}")
            return

        if isinstance(d, PredDecl):
            open_ln = self._find_open_brace_line(d.span.line, d.body.span.line)
            close_ln = self.brace_close.get(open_ln, d.body.span.line + 1)
            params_s = ", ".join(format_param(p) for p in d.params)
            out.append(f"pred {d.name}({params_s}) {{{self._take_eol(d.span.line, open_ln)}")
            self._flush_standalone_up_to(d.body.span.line, indent=1, out=out)
            out.append(f"    {format_expr(d.body)}{self._take_eol(d.body.span.line)}")
            self._flush_standalone_up_to(close_ln - 1, indent=1, out=out)
            out.append(f"}}{self._take_eol(close_ln)}")
            return

        if isinstance(d, ExtFnDecl):
            params_s = ", ".join(format_param(p) for p in d.params)
            ret_s = f" -> {format_return_spec(d.ret)}" if d.ret is not None else ""
            where_s = ""
            end_ln = d.span.line
            if d.where_clauses:
                where_s = " where (" + ", ".join(format_expr(c) for c in d.where_clauses) + ")"
                end_ln = max(end_ln, max(c.span.line for c in d.where_clauses))
            out.append(f"ext fn {d.name}({params_s}){ret_s}{where_s}{self._take_eol(d.span.line, end_ln)}")
            return

        if isinstance(d, FnDecl):
            first_body_ln = d.body[0].span.line if d.body else (d.span.line + 2)
            open_ln = self._find_open_brace_line(d.span.line, first_body_ln)
            close_ln = self.brace_close.get(open_ln, first_body_ln + 1)
            params_s = ", ".join(format_param(p) for p in d.params)
            ret_s = f" -> {format_return_spec(d.ret)}" if d.ret is not None else ""
            if d.where_clauses:
                where_s = "where (" + ", ".join(format_expr(c) for c in d.where_clauses) + ")"
                out.append(f"fn {d.name}({params_s}){ret_s}{self._take_eol(d.span.line)}")
                out.append(f"{where_s} {{{self._take_eol(d.span.line + 1, open_ln)}")
            else:
                out.append(f"fn {d.name}({params_s}){ret_s} {{{self._take_eol(d.span.line, open_ln)}")
            self._emit_stmts(d.body, indent=1, block_close_line=close_ln, out=out)
            out.append(f"}}{self._take_eol(close_ln)}")
            return

    def _emit_stmts(
        self, stmts: Tuple[Stmt, ...], indent: int, block_close_line: int, out: List[str]
    ) -> None:
        pad = "    " * indent
        for st in stmts:
            self._flush_standalone_up_to(st.span.line, indent=indent, out=out)
            if isinstance(st, LetStmt):
                s = f"{pad}let {st.name}"
                if st.type_ann is not None:
                    s += f": {format_type(st.type_ann)}"
                if st.init is not None:
                    s += f" = {format_expr(st.init)}"
                out.append(f"{s}{self._take_eol(st.span.line)}")
            elif isinstance(st, AssignStmt):
                out.append(
                    f"{pad}{format_expr(st.target)} = {format_expr(st.value)}{self._take_eol(st.span.line)}"
                )
            elif isinstance(st, MustStmt):
                if st.subject is not None and st.predicate_type is not None:
                    base = f"{pad}must({st.subject}: {format_type(st.predicate_type)})"
                else:
                    base = f"{pad}must({format_expr(st.expr)})"
                out.append(f"{base}{self._take_eol(st.span.line)}")
            elif isinstance(st, ReturnStmt):
                base = f"{pad}return" if st.value is None else f"{pad}return {format_expr(st.value)}"
                out.append(f"{base}{self._take_eol(st.span.line)}")
            elif isinstance(st, ExprStmt):
                out.append(f"{pad}{format_expr(st.expr)}{self._take_eol(st.span.line)}")
            elif isinstance(st, WhileStmt):
                first_b = st.body[0].span.line if st.body else (st.span.line + 1)
                open_ln = self._find_open_brace_line(st.span.line, first_b)
                close_ln = self.brace_close.get(open_ln, block_close_line)
                hdr = f"{pad}while {format_expr(st.cond)}"
                if st.invariants:
                    inv_s = ", ".join(format_expr(e) for e in st.invariants)
                    hdr += f" invariant ({inv_s})"
                out.append(f"{hdr} {{{self._take_eol(st.span.line, open_ln)}")
                self._emit_stmts(st.body, indent + 1, close_ln, out)
                out.append(f"{pad}}}{self._take_eol(close_ln)}")
            elif isinstance(st, IfStmt):
                self._emit_if_chain(st, indent, block_close_line, out, prefix=f"{pad}if")

        self._flush_standalone_up_to(block_close_line - 1, indent=indent, out=out)

    def _emit_if_chain(
        self,
        st: IfStmt,
        indent: int,
        outer_close_line: int,
        out: List[str],
        prefix: str,
    ) -> None:
        pad = "    " * indent
        first_t = st.then_body[0].span.line if st.then_body else (st.span.line + 1)
        open_ln = self._find_open_brace_line(st.span.line, first_t)
        then_close_ln = self.brace_close.get(open_ln, outer_close_line)
        out.append(f"{prefix} {format_expr(st.cond)} {{{self._take_eol(st.span.line, open_ln)}")
        self._emit_stmts(st.then_body, indent + 1, then_close_ln, out)

        if st.else_body:
            if len(st.else_body) == 1 and isinstance(st.else_body[0], IfStmt):
                elif_st = st.else_body[0]
                # Check if there are standalone comments between `} else` and `if`
                self._flush_standalone_up_to(then_close_ln, indent=indent + 1, out=out)
                self._emit_if_chain(
                    elif_st,
                    indent,
                    outer_close_line,
                    out,
                    prefix=f"{pad}}} else if",
                )
            else:
                first_e = st.else_body[0].span.line
                else_open_ln = self._find_open_brace_line(then_close_ln, first_e)
                else_close_ln = self.brace_close.get(else_open_ln, outer_close_line)
                out.append(f"{pad}}} else {{{self._take_eol(then_close_ln, else_open_ln)}")
                self._emit_stmts(st.else_body, indent + 1, else_close_ln, out)
                out.append(f"{pad}}}{self._take_eol(else_close_ln)}")
        else:
            out.append(f"{pad}}}{self._take_eol(then_close_ln)}")


def format_source_preserving_comments(source: str) -> str:
    """Canonically formats Zensin `.zs` source while preserving 100% of `//` and `/* ... */`
    comments and verifying both AST equivalence and exact comment-stream preservation.
    """
    prog = parse(source)
    orig_comments = extract_comment_texts(source)
    if not orig_comments:
        return print_program(prog)

    weaver = _CommentWeavingPrinter(prog, source)
    if weaver.has_midline:
        # Mid-expression `/* ... */` block comments exist: normalize indentation line-by-line
        # without stripping inline expression trivia so zero comments can ever be lost.
        candidate = _reindent_preserving_all_trivia(source)
    else:
        candidate = weaver.render()

    # Hard mathematical non-loss invariant: NEVER return an edit that drops/reorders a comment or changes the AST!
    if extract_comment_texts(candidate) != orig_comments or parse(candidate) != prog:
        fallback = _reindent_preserving_all_trivia(source)
        if extract_comment_texts(fallback) == orig_comments and parse(fallback) == prog:
            return fallback
        return source
    return candidate


def _reindent_preserving_all_trivia(source: str) -> str:
    """Fallback indentation normalizer for files containing mid-expression `/* ... */` comments."""
    lines = source.splitlines()
    out: List[str] = []
    depth = 0
    in_block_comment = 0
    for raw in lines:
        stripped = raw.strip()
        if not stripped:
            if out and out[-1] != "":
                out.append("")
            continue
        leading_closes = 0
        if in_block_comment == 0:
            j = 0
            while j < len(stripped) and stripped[j] == "}":
                leading_closes += 1
                j += 1
        eff_depth = max(0, depth - leading_closes)
        out.append(("    " * eff_depth) + stripped)

        # Update brace depth & block comment depth across `stripped`
        k = 0
        while k < len(stripped):
            if in_block_comment == 0:
                if stripped[k] == "/" and k + 1 < len(stripped) and stripped[k + 1] == "/":
                    break
                if stripped[k] == "/" and k + 1 < len(stripped) and stripped[k + 1] == "*":
                    in_block_comment = 1
                    k += 2
                    continue
                if stripped[k] == "{":
                    depth += 1
                elif stripped[k] == "}":
                    depth = max(0, depth - 1)
                k += 1
            else:
                if stripped[k] == "/" and k + 1 < len(stripped) and stripped[k + 1] == "*":
                    in_block_comment += 1
                    k += 2
                elif stripped[k] == "*" and k + 1 < len(stripped) and stripped[k + 1] == "/":
                    in_block_comment -= 1
                    k += 2
                else:
                    k += 1
    return ("\n".join(out).rstrip() + "\n") if out else ""
