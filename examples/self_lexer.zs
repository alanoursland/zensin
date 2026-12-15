// Self-Hosting Seed Milestone: A Verified Zs-0 Lexical Tokenizer Written in Zs-0 Itself!
// Tokenizes ASCII `.zs` source from `src_buf[256]` into `(tok_kinds[256], tok_vals[256])`,
// matching `zsc/lexer.py` rules:
//   - 1-token keyword recognition via injective 64-bit packed-ASCII matching (`<= 8` bytes)
//   - `// ...` comment skipping
//   - `(...)` and `[...]` paren-depth newline suppression
//   - Two-character operators (`->`, `==`, `!=`, `<=`, `>=`, `<<`, `>>`, `&&`, `||`)
//   - `#` and `@` hash-at operators, decimal & `0x` hex integer literals

const SRC_CAP: u64 = 256
const TOK_CAP: u64 = 256
const LONG_IDENT_BIT: u64 = 0x8000000000000000

// Token Kind IDs
const TOK_EOF: u64 = 0
const TOK_NL: u64 = 1
const TOK_IDENT: u64 = 2
const TOK_INT: u64 = 3

const TOK_KW_FN: u64 = 10
const TOK_KW_LET: u64 = 11
const TOK_KW_MUST: u64 = 12
const TOK_KW_PRED: u64 = 13
const TOK_KW_CONST: u64 = 14
const TOK_KW_MEM: u64 = 15
const TOK_KW_EXT: u64 = 16
const TOK_KW_WHERE: u64 = 17
const TOK_KW_IF: u64 = 18
const TOK_KW_ELSE: u64 = 19
const TOK_KW_WHILE: u64 = 20
const TOK_KW_RETURN: u64 = 21
const TOK_KW_IMPORT: u64 = 22
const TOK_KW_STRUCT: u64 = 23

const TOK_ARROW: u64 = 30
const TOK_EQEQ: u64 = 31
const TOK_NEQ: u64 = 32
const TOK_LE: u64 = 33
const TOK_GE: u64 = 34
const TOK_SHL: u64 = 35
const TOK_SHR: u64 = 36
const TOK_ANDAND: u64 = 37
const TOK_OROR: u64 = 38

// Single-char punctuation tokens use `(100 + ascii_code)` for 1-to-1 disambiguation!
const TOK_PUNCT_BASE: u64 = 100

// Injective 64-bit big-endian packed ASCII constants for Zs-0 keywords
const PACK_FN: u64 = 0x666E
const PACK_IF: u64 = 0x6966
const PACK_LET: u64 = 0x6C6574
const PACK_MEM: u64 = 0x6D656D
const PACK_EXT: u64 = 0x657874
const PACK_MUST: u64 = 0x6D757374
const PACK_PRED: u64 = 0x70726564
const PACK_ELSE: u64 = 0x656C7365
const PACK_CONST: u64 = 0x636F6E7374
const PACK_WHERE: u64 = 0x7768657265
const PACK_WHILE: u64 = 0x7768696C65
const PACK_RETURN: u64 = 0x72657475726E
const PACK_STRUCT: u64 = 0x737472756374
const PACK_IMPORT: u64 = 0x696D706F7274

mem src_buf[256]
mem tok_kinds[256]
mem tok_vals[256]

pred ValidSrcLen(n: u64) {
    n <= SRC_CAP
}

pred ValidTokIdx(idx: u64) {
    idx < TOK_CAP
}

fn is_alpha_or_underscore(ch: u64) -> (ok: bool) {
    return ((ch >= 65) && (ch <= 90)) || ((ch >= 97) && (ch <= 122)) || (ch == 95)
}

fn is_digit(ch: u64) -> (ok: bool) {
    return (ch >= 48) && (ch <= 57)
}

fn is_alnum_or_underscore(ch: u64) -> (ok: bool) {
    return is_alpha_or_underscore(ch) || is_digit(ch)
}

fn is_hex_or_underscore(ch: u64) -> (ok: bool) {
    return is_digit(ch) || ((ch >= 65) && (ch <= 70)) || ((ch >= 97) && (ch <= 102)) || (ch == 95)
}

fn hex_digit_val(ch: u64) -> (val: u64) {
    if (ch >= 48) && (ch <= 57) {
        return ch - 48
    } else if (ch >= 65) && (ch <= 70) {
        return (ch - 65) + 10
    } else {
        return (ch - 97) + 10
    }
}

fn classify_packed_word(packed: u64) -> (kind: u64) {
    if packed == PACK_FN {
        return TOK_KW_FN
    } else if packed == PACK_LET {
        return TOK_KW_LET
    } else if packed == PACK_MUST {
        return TOK_KW_MUST
    } else if packed == PACK_PRED {
        return TOK_KW_PRED
    } else if packed == PACK_CONST {
        return TOK_KW_CONST
    } else if packed == PACK_MEM {
        return TOK_KW_MEM
    } else if packed == PACK_EXT {
        return TOK_KW_EXT
    } else if packed == PACK_WHERE {
        return TOK_KW_WHERE
    } else if packed == PACK_IF {
        return TOK_KW_IF
    } else if packed == PACK_ELSE {
        return TOK_KW_ELSE
    } else if packed == PACK_WHILE {
        return TOK_KW_WHILE
    } else if packed == PACK_RETURN {
        return TOK_KW_RETURN
    } else if packed == PACK_STRUCT {
        return TOK_KW_STRUCT
    } else if packed == PACK_IMPORT {
        return TOK_KW_IMPORT
    } else {
        return TOK_IDENT
    }
}

fn classify_two_char_op(c0: u64, c1: u64) -> (kind: u64) {
    // '->' (45, 62)
    if (c0 == 45) && (c1 == 62) {
        return TOK_ARROW
    }
    // '==' (61, 61)
    if (c0 == 61) && (c1 == 61) {
        return TOK_EQEQ
    }
    // '!=' (33, 61)
    if (c0 == 33) && (c1 == 61) {
        return TOK_NEQ
    }
    // '<=' (60, 61)
    if (c0 == 60) && (c1 == 61) {
        return TOK_LE
    }
    // '>=' (62, 61)
    if (c0 == 62) && (c1 == 61) {
        return TOK_GE
    }
    // '<<' (60, 60)
    if (c0 == 60) && (c1 == 60) {
        return TOK_SHL
    }
    // '>>' (62, 62)
    if (c0 == 62) && (c1 == 62) {
        return TOK_SHR
    }
    // '&&' (38, 38)
    if (c0 == 38) && (c1 == 38) {
        return TOK_ANDAND
    }
    // '||' (124, 124)
    if (c0 == 124) && (c1 == 124) {
        return TOK_OROR
    }
    return 0
}

fn emit_token(count_ptr: u64#, kind: u64, val: u64) {
    let idx = @count_ptr
    if idx < (TOK_CAP - 1) {
        must(idx < TOK_CAP)
        tok_kinds[idx] = kind
        tok_vals[idx] = val
        @count_ptr = idx + 1
    }
}

fn maybe_emit_newline(count_ptr: u64#, paren_depth: u64) {
    if paren_depth == 0 {
        let count = @count_ptr
        if count > 0 {
            let prev_idx = count - 1
            if prev_idx < TOK_CAP {
                let prev_k = tok_kinds[prev_idx]
                // Suppress duplicate NL or NL immediately after '{' (ASCII 123 -> 223)
                if (prev_k != TOK_NL) && (prev_k != (TOK_PUNCT_BASE + 123)) {
                    emit_token(count_ptr, TOK_NL, 10)
                }
            }
        }
    }
}

fn read_tok_kind(idx: ValidTokIdx) -> (k: u64) {
    return tok_kinds[idx]
}

fn read_tok_val(idx: ValidTokIdx) -> (v: u64) {
    return tok_vals[idx]
}

fn tokenize_buffer(src_len: ValidSrcLen) -> (num_tokens: u64) {
    let i: u64 = 0
    let count: u64 = 0
    let paren_depth: u64 = 0

    while i < src_len invariant (i <= src_len, src_len <= SRC_CAP) {
        must(i < SRC_CAP)
        let ch = src_buf[i]

        if ch == 10 {
            // 1. Newline '\n'
            maybe_emit_newline(#count, paren_depth)
            i = i + 1
        } else if (ch == 13) || (ch == 32) || (ch == 9) {
            // 2. Horizontal whitespace / '\r'
            i = i + 1
        } else if (ch == 47) && ((i + 1) < src_len) && (src_buf[i + 1] == 47) {
            // 3. Single-line comment `// ...`
            let after_slashes = i + 2
            must(after_slashes <= src_len)
            i = after_slashes
            while (i < src_len) && (src_buf[i] != 10) invariant (i <= src_len, src_len <= SRC_CAP) {
                i = i + 1
            }
        } else if is_digit(ch) {
            // 4. Integer literal (`0x...` hex or decimal)
            let val: u64 = 0
            if (ch == 48) && ((i + 1) < src_len) && ((src_buf[i + 1] == 120) || (src_buf[i + 1] == 88)) {
                let hex_start = i + 2
                must(hex_start <= src_len)
                i = hex_start
                while (i < src_len) && is_hex_or_underscore(src_buf[i]) invariant (i <= src_len, src_len <= SRC_CAP) {
                    let hc = src_buf[i]
                    if hc != 95 {
                        val = (val << 4) | hex_digit_val(hc)
                    }
                    i = i + 1
                }
            } else {
                while (i < src_len) && (is_digit(src_buf[i]) || (src_buf[i] == 95)) invariant (i <= src_len, src_len <= SRC_CAP) {
                    let dc = src_buf[i]
                    if dc != 95 {
                        val = (val * 10) + (dc - 48)
                    }
                    i = i + 1
                }
            }
            emit_token(#count, TOK_INT, val)
        } else if is_alpha_or_underscore(ch) {
            // 5. Identifier or Keyword (64-bit injective packed ASCII for length <= 8)
            let packed: u64 = 0
            let char_len: u64 = 0
            while (i < src_len) && is_alnum_or_underscore(src_buf[i]) invariant (i <= src_len, src_len <= SRC_CAP) {
                let ic = src_buf[i]
                if char_len < 8 {
                    packed = (packed << 8) | ic
                } else {
                    packed = packed | LONG_IDENT_BIT
                }
                char_len = char_len + 1
                i = i + 1
            }
            let kw_or_id = classify_packed_word(packed)
            emit_token(#count, kw_or_id, packed)
        } else {
            // 6. Two-character operators or single-character punctuation
            let two_k: u64 = 0
            if (i + 1) < src_len {
                two_k = classify_two_char_op(ch, src_buf[i + 1])
            }
            if two_k != 0 {
                emit_token(#count, two_k, 0)
                i = i + 2
            } else {
                // '(' == 40, '[' == 91
                if (ch == 40) || (ch == 91) {
                    paren_depth = paren_depth + 1
                } else if (ch == 41) || (ch == 93) {
                    // ')' == 41, ']' == 93
                    if paren_depth > 0 {
                        paren_depth = paren_depth - 1
                    }
                }

                // ';' == 59 acts as inline statement newline
                if ch == 59 {
                    maybe_emit_newline(#count, paren_depth)
                } else {
                    emit_token(#count, TOK_PUNCT_BASE + ch, ch)
                }
                i = i + 1
            }
        }
    }

    maybe_emit_newline(#count, paren_depth)
    if count < TOK_CAP {
        tok_kinds[count] = TOK_EOF
        tok_vals[count] = 0
        count = count + 1
    }
    return count
}
