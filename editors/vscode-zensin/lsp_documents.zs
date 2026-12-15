// Full-text sync (LSP TextDocumentSyncKind.Full). Keep URIs as decoded
// strings. A document is changed only after its complete update validates.
import lsp_json
import lsp_tokens

struct Document { uri_len, text_len, revision }
mem docs[8]: Document
mem paths[8192]
mem sources[524288]
mem row_starts[65537]
mem selected_name[65536]
mem brackets[65536]
struct Mark { row, col, pos }
mem marks[8192]: Mark

fn doc_size(doc: u64) -> u64 {
    if doc < 8 { return docs[doc].text_len }
    return 0
}

fn path_len(doc: u64) -> u64 {
    if doc < 8 { return docs[doc].uri_len }
    return 0
}

fn path_ch(doc: u64, i: u64) -> u64 {
    let pos = doc * 1024 + i
    if pos < 8192 { return paths[pos] }
    return 0
}

fn doc_ch(doc: u64, i: u64) -> u64 {
    let pos = doc * 65536 + i
    if pos < 524288 { return sources[pos] }
    return 0
}

fn same_path(doc: u64, uri: u64) -> bool {
    let len = path_len(doc)
    if (len == 0) || (len != jsize(uri)) { return false }
    let i = 0
    let ticks = 1024
    while (ticks > 0) && (i < len) {
        ticks = ticks - 1
        if path_ch(doc, i) != jchar(uri, i) { return false }
        i = i + 1
    }
    return true
}

fn find_doc(uri: u64, create: bool) -> u64 {
    let free_slot = BAD
    let doc = 0
    let ticks = 8
    while ticks > 0 {
        ticks = ticks - 1
        if same_path(doc, uri) { return doc }
        if create && (path_len(doc) == 0) { free_slot = doc }
        doc = doc + 1
    }
    return free_slot
}

fn emit_path(doc: u64) {
    put(34)
    let n = path_len(doc)
    let i = 0
    let ticks = 1024
    while (ticks > 0) && (i < n) {
        ticks = ticks - 1
        quoted_unit(path_ch(doc, i))
        i = i + 1
    }
    put(34)
}

fn close_doc(doc: u64) {
    if doc < 8 {
        docs[doc].uri_len = 0
        docs[doc].text_len = 0
        docs[doc].revision = 0
    }
}

fn stale_doc(doc: u64, ver: u64) -> bool {
    if doc < 8 {
        if (ver != BAD) && (ver <= docs[doc].revision) { return true }
    }
    return false
}

fn copy_path(doc: u64, uri: u64) {
    let n = jsize(uri)
    let i = 0
    let ticks = 1024
    while (ticks > 0) && (i < n) {
        ticks = ticks - 1
        let pos = doc * 1024 + i
        let c = jchar(uri, i)
        if pos < 8192 { paths[pos] = c }
        i = i + 1
    }
}

fn update_doc(doc: u64, uri: u64, text: u64, ver: u64) -> bool {
    let n = jsize(text)
    let len = jsize(uri)
    if (doc >= 8) || (n > LSP_SRC_CAP) || (len == 0) || (len > 1024) { return false }
    if jtag(text) != 34 { return false }
    copy_path(doc, uri)
    let i = 0
    let ticks = 65536
    while (ticks > 0) && (i < n) {
        ticks = ticks - 1
        let pos = doc * 65536 + i
        let c = jchar(text, i)
        if pos < 524288 { sources[pos] = c }
        i = i + 1
    }
    if doc < 8 {
        docs[doc].uri_len = len
        docs[doc].text_len = n
        if ver != BAD { docs[doc].revision = ver }
    }
    return true
}

fn row_begin(row: u64) -> u64 {
    if row <= 65536 { return row_starts[row] }
    return 0
}

fn load_source(doc: u64) -> u64 {
    let n = doc_size(doc)
    let i = 0
    let row = 0
    row_starts[0] = 0
    let ticks = 65536
    while (ticks > 0) && (i < n) {
        ticks = ticks - 1
        let c = doc_ch(doc, i)
        if i < 65536 { lsp_src[i] = c }
        i = i + 1
        if c == 10 {
            row = row + 1
            if row <= 65536 { row_starts[row] = i }
        }
    }
    return n
}

fn delta(i: u64) -> u64 {
    if i < LSP_DATA_CAP { return lsp_data[i] }
    return 0
}

fn token_row(idx: u64) -> u64 {
    if idx < 8192 { return marks[idx].row }
    return 0
}

fn token_col(idx: u64) -> u64 {
    if idx < 8192 { return marks[idx].col }
    return 0
}

fn token_pos(idx: u64) -> u64 {
    if idx < 8192 { return marks[idx].pos }
    return 0
}

fn mark(idx: u64, row: u64, col: u64) {
    let pos = row_begin(row) + col
    if idx < 8192 {
        marks[idx].row = row
        marks[idx].col = col
        marks[idx].pos = pos
    }
}

fn index_source(doc: u64) -> u64 {
    let n = load_source(doc)
    if n > LSP_SRC_CAP { return 0 }
    let words = scan_semantic_tokens(n)
    let i = 0
    let row = 0
    let col = 0
    let ticks = 8192
    while (ticks > 0) && ((i * 5) < words) {
        ticks = ticks - 1
        let dr = delta(i * 5)
        if dr > 0 { col = 0 }
        row = row + dr
        col = col + delta(i * 5 + 1)
        mark(i, row, col)
        i = i + 1
    }
    return i
}

fn tok_len(idx: u64) -> u64 { return delta(idx * 5 + 2) }
fn tok_kind(idx: u64) -> u64 { return delta(idx * 5 + 3) }
fn declared(idx: u64) -> bool { return (delta(idx * 5 + 4) & MOD_DECLARATION) != 0 }

fn token_is(idx: u64, desc: u64) -> bool {
    let len = desc & 1023
    if tok_len(idx) != len { return false }
    let pos = token_pos(idx)
    let i = 0
    let ticks = 1023
    while (ticks > 0) && (i < len) {
        ticks = ticks - 1
        if lsp_unit(pos + i) != literal_ch(desc, i) { return false }
        i = i + 1
    }
    return true
}

fn emit_position(row: u64, col: u64) {
    say(S_POS)
    decimal(row)
    say(S_COL)
    decimal(col)
    put(125)
}

fn emit_range(row: u64, col: u64, len: u64) {
    say(S_START)
    emit_position(row, col)
    say(S_END)
    emit_position(row, col + len)
    put(125)
}

fn emit_token_range(idx: u64) {
    emit_range(token_row(idx), token_col(idx), tok_len(idx))
}

fn write_units(pos: u64, len: u64) {
    let i = 0
    let ticks = 65536
    while (ticks > 0) && (i < len) {
        ticks = ticks - 1
        quoted_unit(lsp_unit(pos + i))
        i = i + 1
    }
}

fn emit_source(pos: u64, len: u64) {
    put(34)
    write_units(pos, len)
    put(34)
}

fn diagnostic(row: u64, col: u64, msg: u64) {
    say(S_EDIT)
    emit_range(row, col, 1)
    say(S_MSG)
    say(msg)
    put(125)
}

fn bracket_at(i: u64) -> u64 {
    if i < 65536 { return brackets[i] }
    return BAD
}

fn push_bracket(i: u64, ch: u64) {
    if i < 65536 { brackets[i] = ch }
}

// Lexical recovery for incomplete edits. Ignore punctuation in nested
// comments, and stop after the first actionable error per revision.
fn diagnose(n: u64) {
    let row = 0
    let col = 0
    let depth = 0
    let block = 0
    let line_comment = false
    let i = 0
    let ticks = 65536
    while (ticks > 0) && (i < n) {
        ticks = ticks - 1
        let c = lsp_unit(i)
        let nxt = 0
        if (i + 1) < n { nxt = lsp_unit(i + 1) }
        if c == 10 {
            row = row + 1
            col = 0
            line_comment = false
        } else {
            if !line_comment {
                if (c == 47) && (nxt == 42) {
                    block = block + 1
                    i = i + 1
                    col = col + 1
                } else if block > 0 {
                    if (c == 42) && (nxt == 47) {
                        block = block - 1
                        i = i + 1
                        col = col + 1
                    }
                } else if (c == 47) && (nxt == 47) {
                    line_comment = true
                } else if (c == 40) || (c == 91) || (c == 123) {
                    push_bracket(depth, c)
                    depth = depth + 1
                } else if (c == 41) || (c == 93) || (c == 125) {
                    let wanted = c - 2
                    if c == 41 { wanted = 40 }
                    if (depth == 0) || (bracket_at(depth - 1) != wanted) {
                        diagnostic(row, col, S_DELIM)
                        return
                    }
                    depth = depth - 1
                } else if (c == 0) || (c == 34) || (c == 36) || (c == 96) {
                    diagnostic(row, col, S_BADCHAR)
                    return
                }
            }
            if c != 13 { col = col + 1 }
        }
        i = i + 1
    }
    if block != 0 { diagnostic(row, col, S_BADCOMMENT) }
    else if depth != 0 { diagnostic(row, col, S_DELIM) }
}

fn select_token(idx: u64) -> u64 {
    let n = tok_len(idx)
    let pos = token_pos(idx)
    let i = 0
    let ticks = 65536
    while (ticks > 0) && (i < n) {
        ticks = ticks - 1
        let c = lsp_unit(pos + i)
        if i < 65536 { selected_name[i] = c }
        i = i + 1
    }
    return n
}

fn same_token(idx: u64, n: u64) -> bool {
    if (tok_len(idx) != n) || (tok_kind(idx) == ST_COMMENT) { return false }
    let pos = token_pos(idx)
    let i = 0
    let ticks = 65536
    while (ticks > 0) && (i < n) {
        ticks = ticks - 1
        if i >= 65536 { return false }
        if lsp_unit(pos + i) != selected_name[i] { return false }
        i = i + 1
    }
    return true
}

// A function reference type starts with (fn(...), with no declaration name.
fn in_fn_type(idx: u64) -> bool {
    let pos = token_pos(idx)
    let ticks = 65536
    while (ticks > 0) && (pos > 0) {
        ticks = ticks - 1
        pos = pos - 1
        let c = lsp_unit(pos)
        if !space(c) && (c != 10) && (c != 13) { return c == 40 }
    }
    return false
}

// Straight-line check for a typed local returned before initialization.
// Stop tracking on a new declaration, assignment, or control-flow boundary.
fn check_declarations(total: u64) {
    let i = 0
    let expecting = false
    let uninit = BAD
    let ticks = 8192
    while (ticks > 0) && (i < total) {
        ticks = ticks - 1
        let kind = tok_kind(i)
        if kind != ST_COMMENT {
            let decl = declared(i)
            if expecting && !decl {
                diagnostic(token_row(i), token_col(i), S_NAME)
                return
            }
            expecting = false
            if (kind == ST_KEYWORD) || (kind == ST_MODIFIER) || (kind == ST_MACRO) {
                let introducer = token_is(i, S_LET)
                let fn_decl = token_is(i, S_FN)
                if fn_decl && in_fn_type(i) { fn_decl = false }
                let predicate = token_is(i, S_PRED)
                let layout = token_is(i, S_STRUCT)
                let constant_name = token_is(i, S_CONST)
                let region = token_is(i, S_MEM)
                expecting = introducer || fn_decl || predicate || layout || constant_name || region
                if (uninit != BAD) && ((i + 1) < total) {
                    if token_is(i, S_RETURN) {
                        let len = select_token(uninit)
                        if same_token(i + 1, len) {
                            diagnostic(token_row(i + 1), token_col(i + 1), S_UNINIT)
                            return
                        }
                    }
                }
                uninit = BAD
                if introducer && ((i + 1) < total) { uninit = i + 1 }
            } else if kind == ST_OPERATOR {
                let c = lsp_unit(token_pos(i))
                if (c == 61) && (tok_len(i) == 1) {
                    uninit = BAD
                    if (i + 1) >= total {
                        diagnostic(token_row(i), token_col(i), S_MISSING)
                        return
                    }
                    let next_pos = token_pos(i) + 1
                    let next_stop = token_pos(i + 1)
                    let ticks2 = 65536
                    while (ticks2 > 0) && (next_pos < next_stop) {
                        ticks2 = ticks2 - 1
                        if lsp_unit(next_pos) == 125 {
                            diagnostic(token_row(i), token_col(i), S_MISSING)
                            return
                        }
                        next_pos = next_pos + 1
                    }
                }
            }
        }
        i = i + 1
    }
    if expecting && (total > 0) {
        diagnostic(token_row(total - 1), token_col(total - 1), S_NAME)
    }
}

fn publish_doc(uri: u64, doc: u64, error_code: u64) {
    begin_frame()
    say(S_DIAG)
    emit_node(uri)
    say(S_DIAGS)
    if error_code != 0 { diagnostic(0, 0, error_code) }
    else if doc < 8 {
        let before = out_pos[0]
        diagnose(load_source(doc))
        if out_pos[0] == before { check_declarations(index_source(doc)) }
    }
    put(93)
    put(125)
    put(125)
    flush_frame()
}
