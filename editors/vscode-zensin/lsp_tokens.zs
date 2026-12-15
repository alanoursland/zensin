// Verified Zensin LSP 3.17 Semantic-Token & Authority-Boundary Engine (`lsp_tokens.zs`)
// Dogfoods Zensin inside its own VS Code / LSP plugin:
//   - Proven 100% UB-free and bounds-safe by the Lean 4 kernel (`Gate.LspTokensGate`)
//   - Classifies contract gates (`must`, `where`, `invariant`, `pred`), hardware trust
//     boundaries (`ext`, `mem`), `#`/`@` reference sigils, `UpperCamel` refinement types,
//     `ALL_CAPS` constants, function call sites, numbers, and comments
//   - Emits exact LSP 3.17 5-word delta-encoded `SemanticTokens.data` into `lsp_data[40960]`

const LSP_SRC_CAP: u64 = 65536
const LSP_MAX_TOKENS: u64 = 8192
const LSP_DATA_CAP: u64 = 40960
const LONG_IDENT_BIT: u64 = 0x8000000000000000

// LSP Semantic Token Type Indices (matches legend in `zsc/lsp.py` and `package.json`)
const ST_KEYWORD: u64 = 0
const ST_MACRO: u64 = 1      // Contract & Proof Gates: `must`, `where`, `invariant`, `pred`
const ST_MODIFIER: u64 = 2   // Hardware & Memory Boundaries: `ext`, `mem`
const ST_TYPE: u64 = 3       // `u64`, `bool`, `Word`, `Type`, `UpperCamelCase` refinements
const ST_FUNCTION: u64 = 4   // Function declarations & call sites
const ST_VARIABLE: u64 = 5   // Locals, parameters, constants
const ST_NUMBER: u64 = 6     // Integer literals (`123`, `0x...`, `0b...`)
const ST_OPERATOR: u64 = 7   // `#`, `@`, `->`, `==`, arithmetic/bitwise ops
const ST_COMMENT: u64 = 8    // `// ...` and single-line `/* ... */` spans

// LSP Semantic Token Modifier Bitflags
const MOD_NONE: u64 = 0
const MOD_DECLARATION: u64 = 1
const MOD_READONLY: u64 = 2
const MOD_REFERENCE_SIGIL: u64 = 4   // `#` and `@` indirection operators
const MOD_CONTRACT_GATE: u64 = 8     // `must`, `where`, `invariant`, `pred`
const MOD_EXT_BOUNDARY: u64 = 16     // `ext`, `mem` trust boundary

// Injective 64-bit big-endian packed ASCII constants for <= 8-byte keywords & builtins
const PACK_FN: u64 = 0x666E
const PACK_IF: u64 = 0x6966
const PACK_LET: u64 = 0x6C6574
const PACK_MEM: u64 = 0x6D656D
const PACK_EXT: u64 = 0x657874
const PACK_U64: u64 = 0x753634
const PACK_MUST: u64 = 0x6D757374
const PACK_PRED: u64 = 0x70726564
const PACK_ELSE: u64 = 0x656C7365
const PACK_BOOL: u64 = 0x626F6F6C
const PACK_WORD: u64 = 0x576F7264
const PACK_TYPE: u64 = 0x54797065
const PACK_TRUE: u64 = 0x74727565
const PACK_CONST: u64 = 0x636F6E7374
const PACK_WHERE: u64 = 0x7768657265
const PACK_WHILE: u64 = 0x7768696C65
const PACK_FALSE: u64 = 0x66616C7365
const PACK_RETURN: u64 = 0x72657475726E
const PACK_STRUCT: u64 = 0x737472756374
const PACK_U8: u64 = 0x7538
const PACK_BYTES: u64 = 0x6279746573
const PACK_MUT_BYTE_PREFIX: u64 = 0xED75745F62797465
const PACK_IMPORT: u64 = 0x696D706F7274
// `invariant` is 9 bytes: first 8 bytes "invarian" (0x696E76617269616E) | LONG_IDENT_BIT, len == 9, last == 't' (116)
const PACK_INVARIAN_PREFIX: u64 = 0xE96E76617269616E

mem lsp_src[65536]
mem lsp_data[40960]

pred ValidLspSrcLen(n: u64) {
    n <= LSP_SRC_CAP
}

pred ValidLspDataIdx(idx: u64) {
    idx < LSP_DATA_CAP
}

fn is_upper(ch: u64) -> (ok: bool) {
    return (ch >= 65) && (ch <= 90)
}

fn is_lower(ch: u64) -> (ok: bool) {
    return (ch >= 97) && (ch <= 122)
}

fn is_alpha_or_underscore(ch: u64) -> (ok: bool) {
    return is_upper(ch) || is_lower(ch) || (ch == 95)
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

fn is_bin_or_underscore(ch: u64) -> (ok: bool) {
    return (ch == 48) || (ch == 49) || (ch == 95)
}

fn is_two_char_op(c0: u64, c1: u64) -> (ok: bool) {
    if (c0 == 45) && (c1 == 62) {
        return true
    }
    if ((c0 == 61) || (c0 == 33) || (c0 == 60) || (c0 == 62)) && (c1 == 61) {
        return true
    }
    if (c0 == 60) && (c1 == 60) {
        return true
    }
    if (c0 == 62) && (c1 == 62) {
        return true
    }
    if (c0 == 38) && (c1 == 38) {
        return true
    }
    if (c0 == 124) && (c1 == 124) {
        return true
    }
    return false
}

fn is_punct_delimiter(ch: u64) -> (ok: bool) {
    // '(', ')', '[', ']', '{', '}', ',', ':', ';' -> structural punctuation (no operator semantic token)
    return (ch == 40) || (ch == 41) || (ch == 91) || (ch == 93) || (ch == 123) || (ch == 125) || (ch == 44) || (ch == 58) || (ch == 59)
}

fn read_lsp_data(idx: ValidLspDataIdx) -> (val: u64) {
    return lsp_data[idx]
}

fn emit_lsp_token(
    tok_count_ptr: u64#,
    prev_line_ptr: u64#,
    prev_col_ptr: u64#,
    line: u64,
    col: u64,
    length: u64,
    tok_type: u64,
    tok_mods: u64
) {
    let t_idx = @tok_count_ptr
    if (t_idx < LSP_MAX_TOKENS) && (length > 0) {
        let base = t_idx * 5
        must((base + 4) < LSP_DATA_CAP)

        let p_line = @prev_line_ptr
        let p_col = @prev_col_ptr
        if line >= p_line {
            let d_line = line - p_line
            let d_col: u64 = col
            if d_line == 0 {
                if col >= p_col {
                    d_col = col - p_col
                } else {
                    d_col = 0
                }
            }
            lsp_data[base] = d_line
            lsp_data[base + 1] = d_col
            lsp_data[base + 2] = length
            lsp_data[base + 3] = tok_type
            lsp_data[base + 4] = tok_mods

            @prev_line_ptr = line
            @prev_col_ptr = col
            @tok_count_ptr = t_idx + 1
        }
    }
}

// The server supplies UTF-16 code units. Guard every load, including
// lookahead and repeated loop tests, independently of the caller's cursor.
fn lsp_unit(pos: u64) -> u64 {
    if pos < LSP_SRC_CAP { return lsp_src[pos] }
    return 0
}

fn scan_semantic_tokens(src_len: ValidLspSrcLen) -> (data_words: u64) {
    let i: u64 = 0
    let line: u64 = 0
    let col: u64 = 0
    let tok_count: u64 = 0
    let prev_line: u64 = 0
    let prev_col: u64 = 0
    // Tracks whether the previous keyword introduces a declaration name (`fn`, `pred`, `const`, `mem`, `let`)
    let expect_decl_name: u64 = 0

    let ticks1 = 65536
    while (ticks1 > 0) && (i < src_len) invariant (i <= src_len, src_len <= LSP_SRC_CAP) {
        ticks1 = ticks1 - 1
        if i >= LSP_SRC_CAP { return tok_count * 5 }
        let ch = lsp_src[i & 65535]

        if ch == 10 {
            line = line + 1
            col = 0
            i = i + 1
        } else if ch == 13 {
            i = i + 1
        } else if (ch == 32) || (ch == 9) || (ch >= 128) {
            col = col + 1
            i = i + 1
        } else if (ch == 47) && ((i + 1) < src_len) && (lsp_src[(i + 1) & 65535] == 47) {
            // Single-line comment `// ...`
            let start_col = col
            let start_i = i
            let after_slashes = i + 2
            must(after_slashes <= src_len)
            i = after_slashes
            col = col + 2
            let ticks2 = 65536
            while (ticks2 > 0) && ((i < src_len) && (lsp_src[i & 65535] != 10) && (lsp_src[i & 65535] != 13)) invariant (i <= src_len, src_len <= LSP_SRC_CAP) {
                ticks2 = ticks2 - 1
                i = i + 1
                col = col + 1
            }
            if i >= start_i {
                emit_lsp_token(#tok_count, #prev_line, #prev_col, line, start_col, i - start_i, ST_COMMENT, MOD_NONE)
            }
        } else if (ch == 47) && ((i + 1) < src_len) && (lsp_src[(i + 1) & 65535] == 42) {
            // Nestable block comment `/* ... */` (emitted as per-line ST_COMMENT spans!)
            let depth: u64 = 1
            let seg_col = col
            let seg_len: u64 = 2
            let after_open = i + 2
            must(after_open <= src_len)
            i = after_open
            col = col + 2
            let ticks3 = 65536
            while (ticks3 > 0) && ((i < src_len) && (depth > 0)) invariant (i <= src_len, src_len <= LSP_SRC_CAP) {
                ticks3 = ticks3 - 1
                let bc = lsp_src[i & 65535]
                if bc == 10 {
                    if seg_len > 0 {
                        emit_lsp_token(#tok_count, #prev_line, #prev_col, line, seg_col, seg_len, ST_COMMENT, MOD_NONE)
                    }
                    line = line + 1
                    col = 0
                    seg_col = 0
                    seg_len = 0
                    i = i + 1
                } else if bc == 13 {
                    i = i + 1
                } else if (bc == 47) && ((i + 1) < src_len) && (lsp_src[(i + 1) & 65535] == 42) {
                    depth = depth + 1
                    let next_open = i + 2
                    must(next_open <= src_len)
                    i = next_open
                    col = col + 2
                    seg_len = seg_len + 2
                } else if (bc == 42) && ((i + 1) < src_len) && (lsp_src[(i + 1) & 65535] == 47) {
                    depth = depth - 1
                    let next_close = i + 2
                    must(next_close <= src_len)
                    i = next_close
                    col = col + 2
                    seg_len = seg_len + 2
                } else {
                    i = i + 1
                    col = col + 1
                    seg_len = seg_len + 1
                }
            }
            if seg_len > 0 {
                emit_lsp_token(#tok_count, #prev_line, #prev_col, line, seg_col, seg_len, ST_COMMENT, MOD_NONE)
            }
        } else if is_digit(ch) {
            // Numeric literal (`0x...`, `0b...`, or decimal)
            let start_col = col
            let start_i = i
            if (ch == 48) && ((i + 1) < src_len) && ((lsp_src[(i + 1) & 65535] == 120) || (lsp_src[(i + 1) & 65535] == 88)) {
                let hex_i = i + 2
                must(hex_i <= src_len)
                i = hex_i
                col = col + 2
                let ticks4 = 65536
                while (ticks4 > 0) && ((i < src_len) && is_hex_or_underscore(lsp_src[i & 65535])) invariant (i <= src_len, src_len <= LSP_SRC_CAP) {
                    ticks4 = ticks4 - 1
                    i = i + 1
                    col = col + 1
                }
            } else if (ch == 48) && ((i + 1) < src_len) && ((lsp_src[(i + 1) & 65535] == 98) || (lsp_src[(i + 1) & 65535] == 66)) {
                let bin_i = i + 2
                must(bin_i <= src_len)
                i = bin_i
                col = col + 2
                let ticks5 = 65536
                while (ticks5 > 0) && ((i < src_len) && is_bin_or_underscore(lsp_src[i & 65535])) invariant (i <= src_len, src_len <= LSP_SRC_CAP) {
                    ticks5 = ticks5 - 1
                    i = i + 1
                    col = col + 1
                }
            } else {
                let ticks6 = 65536
                while (ticks6 > 0) && ((i < src_len) && (is_digit(lsp_src[i & 65535]) || (lsp_src[i & 65535] == 95))) invariant (i <= src_len, src_len <= LSP_SRC_CAP) {
                    ticks6 = ticks6 - 1
                    i = i + 1
                    col = col + 1
                }
            }
            if i >= start_i {
                emit_lsp_token(#tok_count, #prev_line, #prev_col, line, start_col, i - start_i, ST_NUMBER, MOD_NONE)
            }
            expect_decl_name = 0
        } else if is_alpha_or_underscore(ch) {
            // Identifier, keyword, contract gate, external modifier, or refinement type
            let start_col = col
            let packed: u64 = 0
            let char_len: u64 = 0
            let starts_upper: bool = is_upper(ch)
            let has_lower: bool = false
            let last_ch: u64 = ch

            let ticks7 = 65536
            while (ticks7 > 0) && ((i < src_len) && is_alnum_or_underscore(lsp_src[i & 65535])) invariant (i <= src_len, src_len <= LSP_SRC_CAP) {
                ticks7 = ticks7 - 1
                let ic = lsp_src[i & 65535]
                if is_lower(ic) {
                    has_lower = true
                }
                if char_len < 8 {
                    packed = (packed << 8) | ic
                } else {
                    packed = packed | LONG_IDENT_BIT
                }
                last_ch = ic
                char_len = char_len + 1
                i = i + 1
                col = col + 1
            }

            let tok_type: u64 = ST_VARIABLE
            let tok_mods: u64 = MOD_NONE
            let next_decl: u64 = 0

            if (packed == PACK_MUST) || (packed == PACK_WHERE) || (packed == PACK_PRED) || ((char_len == 9) && (packed == PACK_INVARIAN_PREFIX) && (last_ch == 116)) {
                tok_type = ST_MACRO
                tok_mods = MOD_CONTRACT_GATE
                if packed == PACK_PRED {
                    next_decl = 1
                }
            } else if (packed == PACK_EXT) || (packed == PACK_MEM) {
                tok_type = ST_MODIFIER
                tok_mods = MOD_EXT_BOUNDARY
                if packed == PACK_MEM {
                    next_decl = 1
                }
            } else if (packed == PACK_STRUCT) || (packed == PACK_FN) || (packed == PACK_LET) || (packed == PACK_CONST) || (packed == PACK_IMPORT) || (packed == PACK_IF) || (packed == PACK_ELSE) || (packed == PACK_WHILE) || (packed == PACK_RETURN) {
                tok_type = ST_KEYWORD
                if (packed == PACK_STRUCT) || (packed == PACK_FN) || (packed == PACK_LET) || (packed == PACK_CONST) {
                    next_decl = 1
                }
            } else if (packed == PACK_U8) || (packed == PACK_BYTES) || ((char_len == 9) && (packed == PACK_MUT_BYTE_PREFIX) && (last_ch == 115)) || (packed == PACK_U64) || (packed == PACK_BOOL) || (packed == PACK_WORD) || (packed == PACK_TYPE) {
                tok_type = ST_TYPE
            } else if (packed == PACK_TRUE) || (packed == PACK_FALSE) {
                tok_type = ST_KEYWORD
            } else {
                // Non-keyword identifier: classify declaration, refinement type, constant, or call
                if expect_decl_name == 1 {
                    tok_mods = MOD_DECLARATION
                }
                if starts_upper && has_lower {
                    // `UpperCamelCase` predicate / refinement type (e.g. `PageAligned`, `ValidSlot`)
                    tok_type = ST_TYPE
                } else if starts_upper && (!has_lower) {
                    // `ALL_CAPS` constant (e.g. `RAM_BASE`, `CAP_MAGIC`)
                    tok_type = ST_VARIABLE
                    tok_mods = tok_mods | MOD_READONLY
                } else if (i < src_len) && (lsp_src[i & 65535] == 40) {
                    // Followed immediately by '(' -> function declaration or direct call!
                    tok_type = ST_FUNCTION
                }
            }

            emit_lsp_token(#tok_count, #prev_line, #prev_col, line, start_col, char_len, tok_type, tok_mods)
            expect_decl_name = next_decl
        } else {
            // Operators, `#`/`@` reference sigils, or structural delimiters
            expect_decl_name = 0
            if (i + 1) < src_len {
                if is_two_char_op(ch, lsp_src[(i + 1) & 65535]) {
                    emit_lsp_token(#tok_count, #prev_line, #prev_col, line, col, 2, ST_OPERATOR, MOD_NONE)
                    i = i + 2
                    col = col + 2
                } else {
                    if (ch == 35) || (ch == 64) {
                        // '#' == 35, '@' == 64 -> Indirection & Reference Sigil!
                        emit_lsp_token(#tok_count, #prev_line, #prev_col, line, col, 1, ST_OPERATOR, MOD_REFERENCE_SIGIL)
                    } else if !is_punct_delimiter(ch) {
                        emit_lsp_token(#tok_count, #prev_line, #prev_col, line, col, 1, ST_OPERATOR, MOD_NONE)
                    }
                    i = i + 1
                    col = col + 1
                }
            } else {
                if (ch == 35) || (ch == 64) {
                    emit_lsp_token(#tok_count, #prev_line, #prev_col, line, col, 1, ST_OPERATOR, MOD_REFERENCE_SIGIL)
                } else if !is_punct_delimiter(ch) {
                    emit_lsp_token(#tok_count, #prev_line, #prev_col, line, col, 1, ST_OPERATOR, MOD_NONE)
                }
                i = i + 1
                col = col + 1
            }
        }
    }

    return tok_count * 5
}
