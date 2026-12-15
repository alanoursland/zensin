"""AST node definitions for Zs-0 (Minimal Scalar + Memory + #/@ + must Seed).

Designed to stay tiny (~10 core statement/declaration forms) and map 1-to-1
onto Python, Lean 4, and Freestanding C with zero hidden IR desugaring.
"""

from __future__ import annotations
from dataclasses import dataclass, field
from typing import List, Optional, Tuple, Union


@dataclass(frozen=True)
class Span:
    line: int = 0
    col: int = 0

    def __str__(self) -> str:
        return f"{self.line}:{self.col}"


# ---------------------------------------------------------------------------
# Types / Shapes
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class NamedType:
    """Base shape or predicate name, e.g. `u64`, `bool`, `PageAligned`."""
    name: str
    args: Tuple["Expr", ...] = ()
    span: Span = field(default_factory=Span, compare=False)


@dataclass(frozen=True)
class FnType:
    """Function signature shape for function references, e.g. `fn(u64, u64) -> u64`."""
    param_types: Tuple["TypeExpr", ...]
    return_type: Optional["TypeExpr"]
    span: Span = field(default_factory=Span, compare=False)


@dataclass(frozen=True)
class RefType:
    """Postfix `#` reference type, e.g. `u64#`, `u64##`, `fn(u64) -> u64#`."""
    target: "TypeExpr"
    span: Span = field(default_factory=Span, compare=False)


TypeExpr = Union[NamedType, FnType, RefType]


# ---------------------------------------------------------------------------
# Expressions
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class IntLit:
    value: int
    raw: str = ""
    span: Span = field(default_factory=Span, compare=False, hash=False)

    def __eq__(self, other: object) -> bool:
        if not isinstance(other, IntLit):
            return NotImplemented
        return self.value == other.value


@dataclass(frozen=True)
class BoolLit:
    value: bool
    span: Span = field(default_factory=Span, compare=False)


@dataclass(frozen=True)
class Ident:
    name: str
    span: Span = field(default_factory=Span, compare=False)


@dataclass(frozen=True)
class UnaryExpr:
    """Prefix unary ops: `-`, `~`, `!`, `#` (hash-of), `@` (value-at)."""
    op: str
    operand: "Expr"
    span: Span = field(default_factory=Span, compare=False)


@dataclass(frozen=True)
class BinaryExpr:
    op: str
    left: "Expr"
    right: "Expr"
    span: Span = field(default_factory=Span, compare=False)


@dataclass(frozen=True)
class IndexExpr:
    """Contiguous memory / array indexing `base[index]`."""
    base: "Expr"
    index: "Expr"
    span: Span = field(default_factory=Span, compare=False)
    field_name: Optional[str] = None


@dataclass(frozen=True)
class CallExpr:
    """Function call: direct `foo(args)` or indirect `(@fn_ref)(args)`."""
    callee: "Expr"
    args: Tuple["Expr", ...]
    span: Span = field(default_factory=Span, compare=False)


Expr = Union[IntLit, BoolLit, Ident, UnaryExpr, BinaryExpr, IndexExpr, CallExpr]


# ---------------------------------------------------------------------------
# Statements
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class LetStmt:
    name: str
    type_ann: Optional[TypeExpr]
    init: Optional[Expr]
    span: Span = field(default_factory=Span, compare=False)


@dataclass(frozen=True)
class AssignStmt:
    target: Expr  # Ident, IndexExpr, or UnaryExpr('@', ...)
    value: Expr
    span: Span = field(default_factory=Span, compare=False)


@dataclass(frozen=True)
class MustStmt:
    """`must(expr)` or `must(ident: TypeExpr)`."""
    expr: Expr
    subject: Optional[str] = None
    predicate_type: Optional[TypeExpr] = None
    label: Optional[str] = None
    span: Span = field(default_factory=Span, compare=False)


@dataclass(frozen=True)
class IfStmt:
    cond: Expr
    then_body: Tuple["Stmt", ...]
    else_body: Tuple["Stmt", ...] = ()
    span: Span = field(default_factory=Span, compare=False)


@dataclass(frozen=True)
class WhileStmt:
    cond: Expr
    invariants: Tuple[Expr, ...]
    body: Tuple["Stmt", ...]
    span: Span = field(default_factory=Span, compare=False)


@dataclass(frozen=True)
class ReturnStmt:
    value: Optional[Expr]
    span: Span = field(default_factory=Span, compare=False)


@dataclass(frozen=True)
class ExprStmt:
    expr: CallExpr
    span: Span = field(default_factory=Span, compare=False)


Stmt = Union[LetStmt, AssignStmt, MustStmt, IfStmt, WhileStmt, ReturnStmt, ExprStmt]


# ---------------------------------------------------------------------------
# Top-Level Declarations
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class Param:
    name: str
    type_ann: Optional[TypeExpr] = None
    span: Span = field(default_factory=Span, compare=False)


@dataclass(frozen=True)
class ReturnSpec:
    """`-> u64` or `-> (addr: u64)` or `-> ()`."""
    name: Optional[str]
    type_ann: Optional[TypeExpr]
    span: Span = field(default_factory=Span, compare=False)


@dataclass(frozen=True)
class ConstDecl:
    name: str
    type_ann: Optional[TypeExpr]
    value: Expr
    span: Span = field(default_factory=Span, compare=False)


@dataclass(frozen=True)
class StructDecl:
    name: str
    fields: Tuple[Param, ...]
    span: Span = field(default_factory=Span, compare=False)


@dataclass(frozen=True)
class MemDecl:
    """Fixed contiguous global word array: `mem page_bitmap[64]`."""
    name: str
    size: int
    elem_type: TypeExpr = field(default_factory=lambda: NamedType("u64"))
    span: Span = field(default_factory=Span, compare=False)
    fields: Tuple[Param, ...] = ()  # Resolved in checked.mems only. size counts rows.

    @property
    def capacity(self) -> int:
        return self.size * max(1, len(self.fields))

    @property
    def is_byte(self) -> bool:
        return self.elem_type == NamedType("u8")

    def slot(self, access: IndexExpr) -> Expr:
        """Physical index for a checked projection, evaluating the row once."""
        if access.field_name is None:
            return access.index
        offset = next(i for i, f in enumerate(self.fields) if f.name == access.field_name)
        base = BinaryExpr("*", access.index, IntLit(len(self.fields)), access.span)
        return BinaryExpr("+", base, IntLit(offset), access.span) if offset else base


@dataclass(frozen=True)
class PredDecl:
    """First-class Zs boolean predicate: `pred PageAligned(addr: u64) { ... }`."""
    name: str
    params: Tuple[Param, ...]
    body: Expr
    span: Span = field(default_factory=Span, compare=False)


@dataclass(frozen=True)
class ExtFnDecl:
    """External / privileged hardware hook: `ext fn read_csr_mstatus() -> (val: u64)`."""
    name: str
    params: Tuple[Param, ...]
    ret: Optional[ReturnSpec]
    where_clauses: Tuple[Expr, ...] = ()
    span: Span = field(default_factory=Span, compare=False)


@dataclass(frozen=True)
class FnDecl:
    name: str
    params: Tuple[Param, ...]
    ret: Optional[ReturnSpec]
    where_clauses: Tuple[Expr, ...]
    body: Tuple[Stmt, ...]
    span: Span = field(default_factory=Span, compare=False)


@dataclass(frozen=True)
class ImportDecl:
    """Explicit module import: `import frame_allocator`."""
    module_name: str
    span: Span = field(default_factory=Span, compare=False)


TopDecl = Union[ConstDecl, StructDecl, MemDecl, PredDecl, ExtFnDecl, FnDecl]


@dataclass(frozen=True)
class Program:
    decls: Tuple[TopDecl, ...]
    imports: Tuple[ImportDecl, ...] = ()
