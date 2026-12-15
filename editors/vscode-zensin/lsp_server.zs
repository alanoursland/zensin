// Standalone Zensin stdio language server. All protocol state belongs to
// this module. One invocation of lsp_step handles at most one input chunk.
import lsp_documents

mem protocol[1]
mem want[1]
mem used[1]
mem tail[1]
mem dropping[1]

fn semantic(count: u64) {
    say(S_DATA)
    let i = 0
    let ticks = 40960
    while (ticks > 0) && (i < (count * 5)) {
        ticks = ticks - 1
        if i != 0 { put(44) }
        decimal(delta(i))
        i = i + 1
    }
    put(93)
    put(125)
}

fn symbol_kind(i: u64) -> u64 {
    if i == 0 { return 13 }
    let prev = i - 1
    if token_is(prev, S_FN) { return 12 }
    if token_is(prev, S_PRED) { return 12 }
    if token_is(prev, S_CONST) { return 14 }
    if token_is(prev, S_STRUCT) { return 23 }
    return 13
}

fn emit_label(desc: u64) {
    say(S_LABEL)
    put(34)
    say(desc)
    put(34)
    put(125)
    put(44)
}

fn symbols(count: u64, complete: bool) {
    put(91)
    if complete {
        emit_label(S_FN)
        emit_label(S_PRED)
        emit_label(S_CONST)
        emit_label(S_IMPORT)
        emit_label(S_MEM)
        emit_label(S_EXT)
        emit_label(S_STRUCT)
        emit_label(S_WHERE)
        emit_label(S_MUST)
        emit_label(S_LET)
        emit_label(S_WHILE)
        emit_label(S_INVARIANT)
        emit_label(S_IF)
        emit_label(S_ELSE)
        say(S_LABEL)
        put(34)
        say(S_RETURN)
        put(34)
        put(125)
    }
    let comma = complete
    let i = 0
    let ticks = 8192
    while (ticks > 0) && (i < count) {
        ticks = ticks - 1
        if declared(i) {
            if comma { put(44) }
            comma = true
            if complete { say(S_LABEL) } else { say(S_SYMBOL) }
            emit_source(token_pos(i), tok_len(i))
            if !complete {
                say(S_KIND)
                decimal(symbol_kind(i))
                say(S_SPAN)
                emit_token_range(i)
                say(S_SELECT)
                emit_token_range(i)
            }
            put(125)
        }
        i = i + 1
    }
    put(93)
}

fn token_under(count: u64, row: u64, col: u64) -> u64 {
    let i = 0
    let ticks = 8192
    while (ticks > 0) && (i < count) {
        ticks = ticks - 1
        if (token_row(i) == row) && (token_col(i) <= col) && (col < (token_col(i) + tok_len(i))) {
            if tok_kind(i) != ST_COMMENT { return i }
        }
        i = i + 1
    }
    return BAD
}

fn location(doc: u64, i: u64) {
    say(S_LOC)
    emit_path(doc)
    say(S_SPAN)
    emit_token_range(i)
    put(125)
}

fn needs_space(prev: u64, c: u64, was_space: bool) -> bool {
    if (prev == 0) || (prev == 40) || (prev == 91) || (prev == 46) { return false }
    if (c == 41) || (c == 93) || (c == 44) || (c == 58) || (c == 59) || (c == 46) { return false }
    if (prev == 35) || (prev == 64) || (prev == 33) || (prev == 126) { return false }
    if (c == 40) || (c == 91) || (c == 35) { return was_space || (prev == 61) }
    return true
}

fn indent_line(depth: u64) {
    let n = depth * 4
    let ticks = 128
    while (ticks > 0) && (n > 0) {
        ticks = ticks - 1
        put(32)
        n = n - 1
    }
}

// Structural punctuation is not in the semantic-token stream. Walk the
// gaps as well as the spans, treating comments and two-byte ops atomically.
fn formatted(n: u64, total: u64) {
    let pos = 0
    let idx = 0
    let depth = 0
    let prev = 0
    let gap = false
    let ticks = 65536
    while (ticks > 0) && (pos < n) {
        ticks = ticks - 1
        let c = lsp_unit(pos)
        let width = 1
        if (idx < total) && (token_pos(idx) == pos) {
            width = tok_len(idx)
            idx = idx + 1
        } else if (c >= 0xD800) && (c <= 0xDBFF) && ((pos + 1) < n) {
            // Never insert a space between the two UTF-16 halves.
            width = 2
        }
        if (c == 10) || (c == 13) {
            quoted_unit(c)
            prev = 0
            gap = false
        } else if space(c) {
            gap = true
        } else {
            if (c == 125) && (depth > 0) { depth = depth - 1 }
            if prev == 0 { indent_line(depth) }
            else if needs_space(prev, c, gap) { put(32) }
            write_units(pos, width)
            if c == 123 { depth = depth + 1 }
            prev = c
            if width > 1 { prev = 256 }
            gap = false
        }
        pos = pos + width
    }
}

fn hover(doc: u64, i: u64) {
    let row = token_row(i)
    let first = row_begin(row)
    let stop = doc_size(doc)
    let pos = first
    let ticks = 65536
    while (ticks > 0) && (pos < stop) {
        ticks = ticks - 1
        let c = lsp_unit(pos)
        if (c == 10) || (c == 13) { stop = pos } else { pos = pos + 1 }
    }
    say(S_CONTENTS)
    put(34)
    if tok_kind(i) == ST_MACRO { say(S_PROOF) }
    write_units(first, pos - first)
    put(34)
    put(125)
    put(125)
}

// Search the current document first, then the other open buffers.
// A lookup never reads a client-supplied path from disk.
fn navigate(doc: u64, count: u64, params: u64, method: u64) {
    let cursor = member(params, S_POSITION)
    let row = natural(member(cursor, S_LINE))
    let col = natural(member(cursor, S_CHAR))
    let idx = token_under(count, row, col)
    let refs = equals(method, S_REFS)
    let show_decl = jtag(member(member(params, S_CONTEXT), S_INCLUDE)) != 102
    let want_hover = equals(method, S_HOVER)
    if refs { put(91) }
    if idx == BAD {
        if refs { put(93) } else { say(S_NULL) }
        return
    }
    let len = select_token(idx)
    let comma = false
    let d = doc
    let ticks = 8
    while ticks > 0 {
        ticks = ticks - 1
        if path_len(d) > 0 {
            let total = index_source(d)
            let i = 0
            let ticks2 = 8192
            while (ticks2 > 0) && (i < total) {
                ticks2 = ticks2 - 1
                if same_token(i, len) {
                    if refs {
                        if show_decl || !declared(i) {
                            if comma { put(44) }
                            comma = true
                            location(d, i)
                            if out_pos[0] == BAD { return }
                        }
                    } else if declared(i) {
                        if want_hover { hover(d, i) } else { location(d, i) }
                        return
                    }
                }
                i = i + 1
            }
        }
        d = (d + 1) & 7
    }
    if refs { put(93) }
    else if want_hover {
        let ignored = index_source(doc)
        hover(doc, idx)
    } else { say(S_NULL) }
}

fn format_doc(doc: u64, total: u64) {
    if total == 8192 { put(91); put(93); return }
    let n = doc_size(doc)
    let i = 0
    let row = 0
    let col = 0
    let ticks = 65536
    while (ticks > 0) && (i < n) {
        ticks = ticks - 1
        let c = lsp_unit(i)
        if c == 10 { row = row + 1; col = 0 }
        else if c != 13 { col = col + 1 }
        i = i + 1
    }
    put(91)
    say(S_EDIT)
    say(S_START)
    emit_position(0, 0)
    say(S_END)
    emit_position(row, col)
    put(125)
    say(S_NEWTEXT)
    put(34)
    formatted(n, total)
    put(34)
    put(125)
    put(93)
}

fn response(id: u64) {
    begin_frame()
    say(S_RESPONSE)
    emit_node(id)
}

fn reply_error(id: u64, desc: u64) {
    response(id)
    say(desc)
    put(125)
    flush_frame()
}

fn last_change(params: u64) -> u64 {
    let changes = member(params, S_CHANGES)
    if jtag(changes) != 91 { return 0 }
    let i = changes + 1
    let stop = jnext(changes)
    let text = 0
    let ticks = 8192
    while (ticks > 0) && (i < stop) {
        ticks = ticks - 1
        if member(i, S_RANGE) != 0 { return 0 }
        text = member(i, S_TEXT)
        i = jnext(i)
    }
    return text
}

fn edit_doc(method: u64, params: u64, td: u64, uri: u64) {
    if (jtag(uri) != 34) || (jsize(uri) == 0) || (jsize(uri) > 1024) { return }
    let opening = equals(method, S_OPEN)
    let doc = find_doc(uri, opening)
    if equals(method, S_CLOSE) {
        close_doc(doc)
        publish_doc(uri, BAD, 0)
        return
    }
    let text = member(td, S_TEXT)
    let ver = natural(member(td, S_VERSION))
    if equals(method, S_CHANGE) {
        if stale_doc(doc, ver) { return }
        text = last_change(params)
    } else if equals(method, S_SAVE) {
        text = member(params, S_TEXT)
        if text == 0 {
            if doc < 8 { publish_doc(uri, doc, 0) }
            return
        }
    }
    if jtag(text) != 34 { return }
    if !update_doc(doc, uri, text, ver) {
        close_doc(doc)
        publish_doc(uri, BAD, S_SIZE)
        return
    }
    publish_doc(uri, doc, 0)
}

fn feature(id: u64, method: u64, params: u64, uri: u64) {
    let nav = equals(method, S_HOVER) || equals(method, S_GOTO) || equals(method, S_REFS)
    let tokens = equals(method, S_TOKENS)
    let syms = equals(method, S_SYMBOLS)
    let completion = equals(method, S_COMPLETE)
    let formatting = equals(method, S_FORMAT)
    if !nav && !tokens && !syms && !completion && !formatting {
        reply_error(id, S_UNKNOWN)
        return
    }
    let doc = find_doc(uri, false)
    if (jtag(uri) != 34) || (doc >= 8) {
        reply_error(id, S_BADPARAM)
        return
    }
    let count = index_source(doc)
    response(id)
    say(S_RESULT)
    if tokens { semantic(count) }
    else if syms || completion { symbols(count, completion) }
    else if formatting { format_doc(doc, count) }
    else { navigate(doc, count, params, method) }
    put(125)
    if out_pos[0] == BAD { reply_error(id, S_LIMIT) }
    else { flush_frame() }
}

// protocol: 0 waiting for initialize, 1 serving, 2 shutdown,
// 3 normal exit, 4 exit without shutdown.
fn dispatch() {
    let id = member(1, S_ID)
    let method = member(1, S_METHOD)
    let obj = jtag(1)
    let valid_rpc = equals(member(1, S_JSONRPC), S_V2)
    let method_tag = jtag(method)
    let id_tag = jtag(id)
    if (obj != 123) || !valid_rpc || (method_tag != 34) {
        reply_error(0, S_INVALID)
        return
    }
    if (id != 0) && (id_tag != 34) && (id_tag != 35) && (id_tag != 110) {
        reply_error(0, S_INVALID)
        return
    }
    if jsize(id) > 1024 { reply_error(0, S_INVALID); return }
    let state = protocol[0]
    let exiting = equals(method, S_EXIT)
    let starting = equals(method, S_INIT)
    let shutting = equals(method, S_SHUT)
    if (id == 0) && exiting {
        if state == 2 { protocol[0] = 3 } else { protocol[0] = 4 }
        return
    }
    if (id != 0) && starting {
        if state != 0 { reply_error(id, S_INVALID); return }
        protocol[0] = 1
        response(id)
        say(S_RESULT)
        say(S_CAPS)
        put(125)
        flush_frame()
        return
    }
    if state == 0 {
        if id != 0 { reply_error(id, S_NOTREADY) }
        return
    }
    if state != 1 {
        if id != 0 { reply_error(id, S_INVALID) }
        return
    }
    if (id != 0) && shutting {
        protocol[0] = 2
        response(id)
        say(S_RESULT)
        say(S_NULL)
        put(125)
        flush_frame()
        return
    }
    let params = member(1, S_PARAMS)
    let td = member(params, S_DOC)
    let uri = member(td, S_URI)
    if id == 0 {
        let opened = equals(method, S_OPEN)
        let changed = equals(method, S_CHANGE)
        let closed = equals(method, S_CLOSE)
        let saved = equals(method, S_SAVE)
        if opened || changed || closed || saved {
            edit_doc(method, params, td, uri)
        }
    } else { feature(id, method, params, uri) }
}

fn accept_byte(ch: u64) {
    let n = used[0]
    let len = want[0]
    if len == 0 {
        let suffix = ((tail[0] << 8) | ch) & 0xFFFFFFFF
        tail[0] = suffix
        if n < 1024 {
            packet[n] = ch & 255
            used[0] = n + 1
        } else { dropping[0] = 1 }
        if suffix == 0x0D0A0D0A {
            used[0] = 0
            tail[0] = 0
            let count = parse_header(n + 1)
            if (count == BAD) || (dropping[0] != 0) {
                dropping[0] = 0
                reply_error(0, S_PARSE)
            } else { want[0] = count }
        }
        return
    }
    if n < BODY_MAX { packet[n] = ch & 255 }
    used[0] = n + 1
    if (n + 1) >= len {
        used[0] = 0
        want[0] = 0
        if parse_json(len) { dispatch() } else { reply_error(0, S_PARSE) }
    }
}

fn input_byte(i: u64) -> u64 {
    if i < 4096 { return chunk[i] }
    return 0
}

// Host pump result: 0 EOF or normal exit, 1 protocol/I/O failure, 2 read again.
fn lsp_step() -> u64 {
    let n = lsp_read(#chunk[0], 4096)
    if n > 4096 { return 1 }
    if n == 0 {
        if (used[0] != 0) || (want[0] != 0) {
            reply_error(0, S_PARSE)
            return 1
        }
        return 0
    }
    let i = 0
    let ticks = 4096
    while (ticks > 0) && (i < n) {
        ticks = ticks - 1
        accept_byte(input_byte(i))
        if (io_error[0] != 0) || (protocol[0] == 4) { return 1 }
        if protocol[0] == 3 { return 0 }
        i = i + 1
    }
    return 2
}
