"""Pure LL(1) / Pratt recursive-descent parser for Zs-0.

Zero symbol-table lookups: every declaration, statement, type, and expression
is disambiguated strictly from local tokens.
"""

from __future__ import annotations
from typing import List, Optional, Tuple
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
    Span,
    Stmt,
    StructDecl,
    TopDecl,
    TypeExpr,
    UnaryExpr,
    WhileStmt,
)
from .lexer import Token, tokenize


class ParseError(Exception):
    def __init__(self, message: str, span: Span):
        super().__init__(f"Parse error at {span}: {message}")
        self.span = span


PRECEDENCE = {
    "||": 1,
    "&&": 2,
    "==": 3,
    "!=": 3,
    "<": 3,
    "<=": 3,
    ">": 3,
    ">=": 3,
    "|": 4,
    "^": 5,
    "&": 6,
    "<<": 7,
    ">>": 7,
    "+": 8,
    "-": 8,
    "*": 9,
    "/": 9,
    "%": 9,
}

COMPARISON_OPS = {"==", "!=", "<", "<=", ">", ">="}
PREFIX_OPS = {"-", "~", "!", "#", "@"}


class Parser:
    def __init__(self, tokens: List[Token]):
        self.tokens = tokens
        self.pos = 0

    def peek(self, offset: int = 0) -> Token:
        idx = self.pos + offset
        if idx >= len(self.tokens):
            return self.tokens[-1]
        return self.tokens[idx]

    def advance(self) -> Token:
        tok = self.peek()
        if tok.kind != "EOF":
            self.pos += 1
        return tok

    def match(self, *kinds: str) -> Optional[Token]:
        if self.peek().kind in kinds:
            return self.advance()
        return None

    def expect(self, kind: str, msg: Optional[str] = None) -> Token:
        tok = self.peek()
        if tok.kind != kind:
            detail = msg or f"Expected '{kind}', got '{tok.value or tok.kind}'"
            raise ParseError(detail, tok.span)
        return self.advance()

    def skip_newlines(self) -> None:
        while self.peek().kind == "NL":
            self.advance()

    def expect_stmt_end(self) -> None:
        tok = self.peek()
        if tok.kind == "NL":
            self.advance()
            self.skip_newlines()
        elif tok.kind in ("}", "EOF"):
            return
        else:
            raise ParseError(
                f"Expected newline or '}}' after statement, got '{tok.value or tok.kind}'",
                tok.span,
            )

    # -----------------------------------------------------------------------
    # Top-Level Program
    # -----------------------------------------------------------------------

    def parse_program(self) -> Program:
        imports: List[ImportDecl] = []
        seen_imports: set[str] = set()
        self.skip_newlines()
        while self.peek().kind == "import":
            imp = self.parse_import_decl()
            if imp.module_name in seen_imports:
                raise ParseError(f"Duplicate import '{imp.module_name}'", imp.span)
            seen_imports.add(imp.module_name)
            imports.append(imp)
            self.skip_newlines()
        decls: List[TopDecl] = []
        while self.peek().kind != "EOF":
            decls.append(self.parse_top_decl())
            self.skip_newlines()
        return Program(tuple(decls), tuple(imports))

    def parse_import_decl(self) -> ImportDecl:
        kw = self.expect("import")
        mod_tok = self.expect("IDENT", "Expected module identifier after 'import'")
        self.expect_stmt_end()
        return ImportDecl(module_name=mod_tok.value, span=kw.span)

    def parse_top_decl(self) -> TopDecl:
        tok = self.peek()
        if tok.kind == "import":
            raise ParseError(
                "'import' declarations must appear at the top of the module before other declarations",
                tok.span,
            )
        if tok.kind == "const":
            return self.parse_const_decl()
        if tok.kind == "struct":
            return self.parse_struct_decl()
        if tok.kind == "mem":
            return self.parse_mem_decl()
        if tok.kind == "pred":
            return self.parse_pred_decl()
        if tok.kind == "ext":
            return self.parse_ext_decl()
        if tok.kind == "fn":
            return self.parse_fn_decl()
        raise ParseError(
            f"Expected top-level declaration ('import', 'fn', 'pred', 'const', 'struct', 'mem', 'ext'), got '{tok.value or tok.kind}'",
            tok.span,
        )

    def parse_const_decl(self) -> ConstDecl:
        kw = self.expect("const")
        name_tok = self.expect("IDENT", "Expected constant name after 'const'")
        type_ann: Optional[TypeExpr] = None
        if self.match(":"):
            type_ann = self.parse_type()
        self.expect("=", "Expected '=' in const declaration")
        val = self.parse_expr()
        self.expect_stmt_end()
        return ConstDecl(name=name_tok.value, type_ann=type_ann, value=val, span=kw.span)

    def parse_struct_decl(self) -> StructDecl:
        kw = self.expect("struct")
        name = self.expect("IDENT")
        self.skip_newlines()
        self.expect("{")
        self.skip_newlines()
        fields = []
        while self.peek().kind != "}":
            f = self.expect("IDENT", "Expected struct field name")
            ty = self.parse_type() if self.match(":") else NamedType("u64", span=f.span)
            fields.append(Param(f.value, ty, f.span))
            if self.match(","):
                self.skip_newlines()
            else:
                self.expect_stmt_end()
        self.expect("}")
        return StructDecl(name.value, tuple(fields), kw.span)

    def parse_mem_decl(self) -> MemDecl:
        kw = self.expect("mem")
        name_tok = self.expect("IDENT", "Expected memory array name after 'mem'")
        self.expect("[", "Expected '[' with array capacity in 'mem' declaration")
        size_tok = self.expect("INT", "Expected integer capacity inside 'mem name[N]'")
        size = self._parse_int_value(size_tok)
        if size <= 0:
            raise ParseError("Memory capacity must be > 0", size_tok.span)
        self.expect("]")
        elem_type: TypeExpr = NamedType("u64", span=kw.span)
        if self.match(":"):
            elem_type = self.parse_type()
        self.expect_stmt_end()
        return MemDecl(name=name_tok.value, size=size, elem_type=elem_type, span=kw.span)

    def parse_pred_decl(self) -> PredDecl:
        kw = self.expect("pred")
        name_tok = self.expect("IDENT", "Expected predicate name after 'pred'")
        params = self.parse_param_list()
        if not params:
            raise ParseError("Predicate must take at least one parameter", kw.span)
        self.skip_newlines()
        self.expect("{", "Expected '{' starting predicate body")
        self.skip_newlines()
        if self.peek().kind == "return":
            self.advance()
        body = self.parse_expr()
        self.skip_newlines()
        self.expect("}", "Expected '}' after predicate body expression")
        self.skip_newlines()
        return PredDecl(name=name_tok.value, params=params, body=body, span=kw.span)

    def parse_ext_decl(self) -> ExtFnDecl:
        kw = self.expect("ext")
        self.expect("fn", "Expected 'fn' after 'ext'")
        name_tok = self.expect("IDENT", "Expected function name after 'ext fn'")
        params = self.parse_param_list()
        ret = self.parse_optional_return_spec()
        where_clauses = self.parse_optional_where()
        self.expect_stmt_end()
        return ExtFnDecl(
            name=name_tok.value,
            params=params,
            ret=ret,
            where_clauses=where_clauses,
            span=kw.span,
        )

    def parse_fn_decl(self) -> FnDecl:
        kw = self.expect("fn")
        name_tok = self.expect("IDENT", "Expected function name after 'fn'")
        params = self.parse_param_list()
        ret = self.parse_optional_return_spec()
        where_clauses = self.parse_optional_where()
        self.skip_newlines()
        body = self.parse_block()
        return FnDecl(
            name=name_tok.value,
            params=params,
            ret=ret,
            where_clauses=where_clauses,
            body=body,
            span=kw.span,
        )

    def parse_param_list(self) -> Tuple[Param, ...]:
        self.expect("(")
        params: List[Param] = []
        if self.peek().kind != ")":
            while True:
                p_tok = self.expect("IDENT", "Expected parameter name")
                t_ann: Optional[TypeExpr] = None
                if self.match(":"):
                    t_ann = self.parse_type()
                params.append(Param(name=p_tok.value, type_ann=t_ann, span=p_tok.span))
                if not self.match(","):
                    break
                if self.peek().kind == ")":
                    break
        self.expect(")")
        return tuple(params)

    def parse_optional_return_spec(self) -> Optional[ReturnSpec]:
        if not self.match("->"):
            return None
        sp = self.peek().span
        if self.match("("):
            if self.match(")"):
                return ReturnSpec(name=None, type_ann=None, span=sp)
            # Either `(name: Type)`, `(name)`, or `(Type)` where `(name: Type)` is named return
            if self.peek().kind == "IDENT" and self.peek(1).kind == ":":
                r_name = self.advance().value
                self.expect(":")
                r_type = self.parse_type()
                self.expect(")")
                return ReturnSpec(name=r_name, type_ann=r_type, span=sp)
            if self.peek().kind == "IDENT" and self.peek(1).kind == ")":
                # Untyped named return slot `-> (res)` if lowercase, or type `-> (u64)`?
                # Convention: bare `-> u64` is unnamed type; `-> (res)` is named untyped return!
                ident_tok = self.advance()
                self.expect(")")
                if ident_tok.value in ("u64", "Word", "bool"):
                    return ReturnSpec(name=None, type_ann=NamedType(ident_tok.value, span=ident_tok.span), span=sp)
                return ReturnSpec(name=ident_tok.value, type_ann=None, span=sp)
            r_type = self.parse_type()
            self.expect(")")
            return ReturnSpec(name=None, type_ann=r_type, span=sp)
        r_type = self.parse_type()
        return ReturnSpec(name=None, type_ann=r_type, span=sp)

    def parse_optional_where(self) -> Tuple[Expr, ...]:
        save_pos = self.pos
        self.skip_newlines()
        if not self.match("where"):
            self.pos = save_pos
            return ()
        self.expect("(", "Expected '(' after 'where'")
        clauses: List[Expr] = []
        if self.peek().kind != ")":
            while True:
                clauses.append(self.parse_predicate_or_expr())
                if not self.match(","):
                    break
                if self.peek().kind == ")":
                    break
        self.expect(")")
        return tuple(clauses)

    # -----------------------------------------------------------------------
    # Types / Shapes (`u64`, `PageAligned`, `u64#`, `fn(u64) -> u64#`)
    # -----------------------------------------------------------------------

    def parse_type(self) -> TypeExpr:
        tok = self.peek()
        if tok.kind == "(":
            self.advance()
            inner = self.parse_type()
            self.expect(")")
            base: TypeExpr = inner
        elif tok.kind == "fn":
            fn_tok = self.advance()
            self.expect("(")
            p_types: List[TypeExpr] = []
            if self.peek().kind != ")":
                while True:
                    p_types.append(self.parse_type())
                    if not self.match(","):
                        break
                    if self.peek().kind == ")":
                        break
            self.expect(")")
            ret_t: Optional[TypeExpr] = None
            if self.match("->"):
                if self.peek().kind == "(" and self.peek(1).kind == ")":
                    self.advance()
                    self.advance()
                    ret_t = None
                else:
                    ret_t = self.parse_base_type()
            base = FnType(tuple(p_types), ret_t, span=fn_tok.span)
        else:
            base = self.parse_base_type_atom()

        while self.peek().kind == "#":
            hash_tok = self.advance()
            base = RefType(target=base, span=hash_tok.span)
        return base

    def parse_base_type(self) -> TypeExpr:
        base = self.parse_base_type_atom()
        while self.peek().kind == "#":
            hash_tok = self.advance()
            base = RefType(target=base, span=hash_tok.span)
        return base

    def parse_base_type_atom(self) -> TypeExpr:
        name_tok = self.expect("IDENT", "Expected type or predicate name")
        args: List[Expr] = []
        if self.match("("):
            if self.peek().kind != ")":
                while True:
                    args.append(self.parse_expr())
                    if not self.match(","):
                        break
                    if self.peek().kind == ")":
                        break
            self.expect(")")
        return NamedType(name=name_tok.value, args=tuple(args), span=name_tok.span)

    # -----------------------------------------------------------------------
    # Blocks & Statements
    # -----------------------------------------------------------------------

    def parse_block(self) -> Tuple[Stmt, ...]:
        self.expect("{")
        self.skip_newlines()
        stmts: List[Stmt] = []
        while self.peek().kind not in ("}", "EOF"):
            stmts.append(self.parse_stmt())
            self.skip_newlines()
        self.expect("}")
        return tuple(stmts)

    def parse_stmt(self) -> Stmt:
        tok = self.peek()
        if tok.kind == "let":
            return self.parse_let_stmt()
        if tok.kind == "must":
            return self.parse_must_stmt()
        if tok.kind == "if":
            return self.parse_if_stmt()
        if tok.kind == "while":
            return self.parse_while_stmt()
        if tok.kind == "return":
            return self.parse_return_stmt()
        return self.parse_assign_or_expr_stmt()

    def parse_let_stmt(self) -> LetStmt:
        kw = self.expect("let")
        name_tok = self.expect("IDENT", "Expected variable name after 'let'")
        t_ann: Optional[TypeExpr] = None
        if self.match(":"):
            t_ann = self.parse_type()
        init: Optional[Expr] = None
        if self.match("="):
            init = self.parse_expr()
        self.expect_stmt_end()
        return LetStmt(name=name_tok.value, type_ann=t_ann, init=init, span=kw.span)

    def parse_must_stmt(self) -> MustStmt:
        kw = self.expect("must")
        self.expect("(", "Expected '(' after 'must'")
        if self.peek().kind == "IDENT" and self.peek(1).kind == ":":
            subj_tok = self.advance()
            self.expect(":")
            pred_t = self.parse_type()
            self.expect(")")
            self.expect_stmt_end()
            desugared = self._type_check_to_expr(Ident(subj_tok.value, subj_tok.span), pred_t)
            return MustStmt(
                expr=desugared,
                subject=subj_tok.value,
                predicate_type=pred_t,
                span=kw.span,
            )
        expr = self.parse_expr()
        self.expect(")")
        self.expect_stmt_end()
        return MustStmt(expr=expr, span=kw.span)

    def parse_predicate_or_expr(self) -> Expr:
        if self.peek().kind == "IDENT" and self.peek(1).kind == ":":
            subj_tok = self.advance()
            self.expect(":")
            pred_t = self.parse_type()
            return self._type_check_to_expr(Ident(subj_tok.value, subj_tok.span), pred_t)
        return self.parse_expr()

    @staticmethod
    def _type_check_to_expr(subject: Expr, pred_t: TypeExpr) -> Expr:
        if isinstance(pred_t, NamedType):
            if pred_t.name in ("u64", "Word", "bool"):
                return BoolLit(True, span=subject.span)
            return CallExpr(
                callee=Ident(pred_t.name, span=pred_t.span),
                args=(subject,) + pred_t.args,
                span=subject.span,
            )
        return BoolLit(True, span=subject.span)

    def parse_if_stmt(self) -> IfStmt:
        kw = self.expect("if")
        cond = self.parse_expr()
        self.skip_newlines()
        then_body = self.parse_block()
        else_body: Tuple[Stmt, ...] = ()
        # Look ahead across optional newline ONLY if followed by `else`
        save_pos = self.pos
        self.skip_newlines()
        if self.match("else"):
            self.skip_newlines()
            if self.peek().kind == "if":
                else_body = (self.parse_if_stmt(),)
            else:
                else_body = self.parse_block()
        else:
            self.pos = save_pos
        return IfStmt(cond=cond, then_body=then_body, else_body=else_body, span=kw.span)

    def parse_while_stmt(self) -> WhileStmt:
        kw = self.expect("while")
        cond = self.parse_expr()
        invariants: List[Expr] = []
        self.skip_newlines()
        if self.match("invariant"):
            self.expect("(", "Expected '(' after 'invariant'")
            if self.peek().kind != ")":
                while True:
                    invariants.append(self.parse_predicate_or_expr())
                    if not self.match(","):
                        break
                    if self.peek().kind == ")":
                        break
            self.expect(")")
            self.skip_newlines()
        body = self.parse_block()
        return WhileStmt(
            cond=cond,
            invariants=tuple(invariants),
            body=body,
            span=kw.span,
        )

    def parse_return_stmt(self) -> ReturnStmt:
        kw = self.expect("return")
        if self.peek().kind in ("NL", "}", "EOF"):
            self.expect_stmt_end()
            return ReturnStmt(value=None, span=kw.span)
        if self.peek().kind == "(" and self.peek(1).kind == ")":
            self.advance()
            self.advance()
            self.expect_stmt_end()
            return ReturnStmt(value=None, span=kw.span)
        val = self.parse_expr()
        self.expect_stmt_end()
        return ReturnStmt(value=val, span=kw.span)

    def parse_assign_or_expr_stmt(self) -> Stmt:
        start_span = self.peek().span
        expr = self.parse_expr()
        if self.match("="):
            if not self._is_assignable_place(expr):
                raise ParseError(
                    "Invalid assignment target (must be variable, array element 'arr[i]', or dereference '@ref')",
                    start_span,
                )
            rhs = self.parse_expr()
            self.expect_stmt_end()
            return AssignStmt(target=expr, value=rhs, span=start_span)
        if isinstance(expr, CallExpr):
            self.expect_stmt_end()
            return ExprStmt(expr=expr, span=start_span)
        raise ParseError(
            "Standalone expression is not a valid statement (expected call or assignment)",
            start_span,
        )

    @staticmethod
    def _is_assignable_place(expr: Expr) -> bool:
        if isinstance(expr, (Ident, IndexExpr)):
            return True
        if isinstance(expr, UnaryExpr) and expr.op == "@":
            return True
        return False

    # -----------------------------------------------------------------------
    # Expressions (Pratt Precedence Climbing)
    # -----------------------------------------------------------------------

    def parse_expr(self, min_prec: int = 1) -> Expr:
        left = self.parse_unary()
        while True:
            op_tok = self.peek()
            prec = PRECEDENCE.get(op_tok.kind)
            if prec is None or prec < min_prec:
                break
            self.advance()
            right = self.parse_expr(prec + 1)
            if (
                op_tok.kind in COMPARISON_OPS
                and isinstance(left, BinaryExpr)
                and left.op in COMPARISON_OPS
            ):
                raise ParseError(
                    "Chained comparison operators are non-associative; combine with '&&'",
                    op_tok.span,
                )
            left = BinaryExpr(op=op_tok.kind, left=left, right=right, span=op_tok.span)
        return left

    def parse_unary(self) -> Expr:
        tok = self.peek()
        if tok.kind in PREFIX_OPS:
            self.advance()
            operand = self.parse_unary()
            return UnaryExpr(op=tok.kind, operand=operand, span=tok.span)
        return self.parse_postfix()

    def parse_postfix(self) -> Expr:
        expr = self.parse_primary()
        while True:
            if self.peek().kind == "(":
                call_tok = self.advance()
                args: List[Expr] = []
                if self.peek().kind != ")":
                    while True:
                        args.append(self.parse_expr())
                        if not self.match(","):
                            break
                        if self.peek().kind == ")":
                            break
                self.expect(")")
                expr = CallExpr(callee=expr, args=tuple(args), span=call_tok.span)
            elif self.peek().kind == "[":
                idx_tok = self.advance()
                idx_expr = self.parse_expr()
                self.expect("]")
                field_name = self.expect("IDENT", "Expected field name after '.'").value if self.match(".") else None
                expr = IndexExpr(expr, idx_expr, idx_tok.span, field_name)
            else:
                break
        return expr

    def parse_primary(self) -> Expr:
        tok = self.peek()
        if tok.kind == "INT":
            self.advance()
            val = self._parse_int_value(tok)
            if val < 0 or val > 0xFFFF_FFFF_FFFF_FFFF:
                raise ParseError(f"Integer literal {tok.value} exceeds 64-bit u64 range", tok.span)
            return IntLit(value=val, raw=tok.value, span=tok.span)
        if tok.kind == "true":
            self.advance()
            return BoolLit(value=True, span=tok.span)
        if tok.kind == "false":
            self.advance()
            return BoolLit(value=False, span=tok.span)
        if tok.kind == "IDENT":
            self.advance()
            return Ident(name=tok.value, span=tok.span)
        if tok.kind == "(":
            self.advance()
            if self.peek().kind == ")":
                raise ParseError("Empty '()' is only allowed in return signatures or 'return ()'", tok.span)
            inner = self.parse_expr()
            self.expect(")")
            return inner
        raise ParseError(
            f"Expected expression, got '{tok.value or tok.kind}'",
            tok.span,
        )

    @staticmethod
    def _parse_int_value(tok: Token) -> int:
        clean = tok.value.replace("_", "")
        if clean.startswith(("0x", "0X")):
            return int(clean[2:], 16)
        if clean.startswith(("0b", "0B")):
            return int(clean[2:], 2)
        return int(clean, 10)


def parse(source: str) -> Program:
    tokens = tokenize(source)
    return Parser(tokens).parse_program()
