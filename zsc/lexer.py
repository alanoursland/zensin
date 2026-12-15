"""Zero-backtracking tokenizer for Zs-0 with newline statement termination."""

from __future__ import annotations
from dataclasses import dataclass
from typing import List
from .ast_nodes import Span


KEYWORDS = {
    "import",
    "let",
    "fn",
    "pred",
    "const",
    "mem",
    "struct",
    "ext",
    "must",
    "where",
    "invariant",
    "if",
    "else",
    "while",
    "return",
    "true",
    "false",
}

TWO_CHAR_TOKENS = {
    "->",
    "==",
    "!=",
    "<=",
    ">=",
    "<<",
    ">>",
    "&&",
    "||",
}

ONE_CHAR_TOKENS = {
    "(",
    ")",
    "[",
    "]",
    "{",
    "}",
    ":",
    ".",
    ",",
    ";",
    "=",
    "+",
    "-",
    "*",
    "/",
    "%",
    "&",
    "|",
    "^",
    "~",
    "!",
    "<",
    ">",
    "#",
    "@",
}


class LexError(Exception):
    def __init__(self, message: str, span: Span):
        super().__init__(f"Lex error at {span}: {message}")
        self.span = span


@dataclass(frozen=True)
class Token:
    kind: str   # KEYWORD, IDENT, INT, NL, EOF, or literal operator/delimiter symbol
    value: str
    span: Span


def tokenize(source: str) -> List[Token]:
    tokens: List[Token] = []
    n = len(source)
    i = 0
    line = 1
    col = 1
    paren_depth = 0  # Tracks `(` and `[` nesting to suppress insignificant newlines

    def emit_nl(sp: Span) -> None:
        if paren_depth > 0:
            return
        if tokens and tokens[-1].kind not in ("NL", "{"):
            tokens.append(Token("NL", "\\n", sp))

    while i < n:
        ch = source[i]

        # Newline
        if ch == "\n":
            emit_nl(Span(line, col))
            i += 1
            line += 1
            col = 1
            continue

        if ch == "\r":
            i += 1
            continue

        # Horizontal whitespace
        if ch in (" ", "\t"):
            i += 1
            col += 1
            continue

        # Single-line comment `// ...`
        if ch == "/" and i + 1 < n and source[i + 1] == "/":
            while i < n and source[i] != "\n":
                i += 1
                col += 1
            continue

        # Nestable block comment `/* ... */`
        if ch == "/" and i + 1 < n and source[i + 1] == "*":
            start_span = Span(line, col)
            i += 2
            col += 2
            depth = 1
            while i < n and depth > 0:
                if source[i] == "/" and i + 1 < n and source[i + 1] == "*":
                    depth += 1
                    i += 2
                    col += 2
                elif source[i] == "*" and i + 1 < n and source[i + 1] == "/":
                    depth -= 1
                    i += 2
                    col += 2
                elif source[i] == "\n":
                    i += 1
                    line += 1
                    col = 1
                else:
                    i += 1
                    col += 1
            if depth != 0:
                raise LexError("Unterminated block comment", start_span)
            continue

        start_span = Span(line, col)

        # Integer literals: decimal, `0x...`, `0b...`, with optional `_` separators
        if ch.isdigit():
            start = i
            if ch == "0" and i + 1 < n and source[i + 1] in ("x", "X", "b", "B"):
                base_char = source[i + 1].lower()
                i += 2
                col += 2
                digits_seen = 0
                while i < n and (source[i].isalnum() or source[i] == "_"):
                    c = source[i]
                    if c != "_":
                        valid = (c in "01") if base_char == "b" else (c in "0123456789abcdefABCDEF")
                        if not valid:
                            raise LexError(f"Invalid digit '{c}' in base-{base_char} literal", Span(line, col))
                        digits_seen += 1
                    i += 1
                    col += 1
                if digits_seen == 0:
                    raise LexError("Expected digits after integer base prefix", start_span)
            else:
                while i < n and (source[i].isdigit() or source[i] == "_"):
                    i += 1
                    col += 1
                if i < n and source[i].isalpha():
                    raise LexError(f"Unexpected trailing character '{source[i]}' in integer literal", Span(line, col))
            raw = source[start:i]
            tokens.append(Token("INT", raw, start_span))
            continue

        # Identifiers & keywords
        if ch.isalpha() or ch == "_":
            start = i
            while i < n and (source[i].isalnum() or source[i] == "_"):
                i += 1
                col += 1
            word = source[start:i]
            kind = word if word in KEYWORDS else "IDENT"
            tokens.append(Token(kind, word, start_span))
            continue

        # Two-character operators
        if i + 1 < n and source[i : i + 2] in TWO_CHAR_TOKENS:
            op = source[i : i + 2]
            tokens.append(Token(op, op, start_span))
            i += 2
            col += 2
            continue

        # Single-character operators and delimiters
        if ch in ONE_CHAR_TOKENS:
            if ch in ("(", "["):
                paren_depth += 1
            elif ch in (")", "]"):
                paren_depth = max(0, paren_depth - 1)
            if ch == ";":
                emit_nl(start_span)
            else:
                tokens.append(Token(ch, ch, start_span))
            i += 1
            col += 1
            continue

        raise LexError(f"Unexpected character '{ch}'", start_span)

    emit_nl(Span(line, col))
    tokens.append(Token("EOF", "", Span(line, col)))
    return tokens
