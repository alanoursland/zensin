// Iterative JSON parser. Nodes are in preorder, with an exclusive successor
// for skipping entire nested values. Zero is the missing-node sentinel.
import lsp_wire

struct JsonCell { tag, first, size, after }
mem nodes[8192]: JsonCell
mem parents[64]
mem units[524288]

fn jtag(node: u64) -> u64 {
    if node < 8192 { return nodes[node].tag }
    return 0
}

fn jsize(node: u64) -> u64 {
    if node < 8192 { return nodes[node].size }
    return 0
}

fn jnext(node: u64) -> u64 {
    if node < 8192 { return nodes[node].after }
    return 0
}

fn cell(node: u64, tag: u64, pos: u64, size: u64) {
    if node < 8192 {
        nodes[node].tag = tag
        nodes[node].first = pos
        nodes[node].size = size
        nodes[node].after = node + 1
    }
}

fn jchar(node: u64, idx: u64) -> u64 {
    if node < 8192 {
        let pos = nodes[node].first + idx
        if pos < BODY_MAX { return units[pos] }
    }
    return 0
}

fn store_unit(pos: u64, ch: u64) {
    if pos < BODY_MAX { units[pos] = ch }
}

fn skip_ws(pos: u64, stop: u64) -> u64 {
    let i = pos
    let ticks = 524288
    while (ticks > 0) && (i < stop) {
        ticks = ticks - 1
        let c = packet_at(i)
        if !space(c) && (c != 10) && (c != 13) { return i }
        i = i + 1
    }
    return i
}

fn hex4(pos: u64) -> u64 {
    let n = 0
    let i = 0
    let ticks = 4
    while ticks > 0 {
        ticks = ticks - 1
        let c = packet_at(pos + i)
        if ascii_digit(c) { n = n * 16 + (c - 48) }
        else if (c >= 65) && (c <= 70) { n = n * 16 + (c - 55) }
        else if (c >= 97) && (c <= 102) { n = n * 16 + (c - 87) }
        else { return BAD }
        i = i + 1
    }
    return n
}

// A scalar occupies the low 32 bits, its encoded byte width the high 32.
fn escaped(pos: u64) -> u64 {
    let c = packet_at(pos + 1)
    let pair = 2 << 32
    if (c == 34) || (c == 92) || (c == 47) { return pair | c }
    if c == 98 { return pair | 8 }
    if c == 102 { return pair | 12 }
    if c == 110 { return pair | 10 }
    if c == 114 { return pair | 13 }
    if c == 116 { return pair | 9 }
    if c != 117 { return BAD }
    let high = hex4(pos + 2)
    if high == BAD { return BAD }
    if (high < 0xD800) || (high > 0xDFFF) { return (6 << 32) | high }
    if high > 0xDBFF { return BAD }
    if (packet_at(pos + 6) != 92) || (packet_at(pos + 7) != 117) { return BAD }
    let low = hex4(pos + 8)
    if (low < 0xDC00) || (low > 0xDFFF) { return BAD }
    return (12 << 32) | (65536 + ((high - 0xD800) << 10) + low - 0xDC00)
}

fn scalar(pos: u64) -> u64 {
    let c = packet_at(pos)
    if c == 92 { return escaped(pos) }
    if c < 32 { return BAD }
    if c < 128 { return (1 << 32) | c }
    if (c < 194) || (c > 244) { return BAD }
    let width = 2
    let cp = c & 31
    if c >= 240 { width = 4; cp = c & 7 }
    else if c >= 224 { width = 3; cp = c & 15 }
    let i = 1
    let ticks = 3
    while (ticks > 0) && (i < width) {
        ticks = ticks - 1
        let b = packet_at(pos + i)
        if (b & 192) != 128 { return BAD }
        cp = (cp << 6) | (b & 63)
        i = i + 1
    }
    if ((width == 3) && (cp < 2048)) || ((width == 4) && (cp < 65536)) { return BAD }
    if ((cp >= 0xD800) && (cp <= 0xDFFF)) || (cp > 0x10FFFF) { return BAD }
    return (width << 32) | cp
}

fn json_string(node: u64, pos: u64, stop: u64) -> u64 {
    let i = pos + 1
    let dst = i
    let ticks = 524288
    while (ticks > 0) && (i < stop) {
        ticks = ticks - 1
        if packet_at(i) == 34 {
            cell(node, 34, pos + 1, dst - (pos + 1))
            return i + 1
        }
        let info = scalar(i)
        if info == BAD { return BAD }
        i = i + (info >> 32)
        let cp = info & 0xFFFFFFFF
        if cp >= 65536 {
            store_unit(dst, 0xD800 + ((cp - 65536) >> 10))
            dst = dst + 1
            cp = 0xDC00 + (cp & 1023)
        }
        store_unit(dst, cp)
        dst = dst + 1
    }
    return BAD
}

fn digits(pos: u64, stop: u64) -> u64 {
    let i = pos
    let ticks = 524288
    while (ticks > 0) && (i < stop) {
        ticks = ticks - 1
        if !ascii_digit(packet_at(i)) { return i }
        i = i + 1
    }
    return i
}

fn json_number(pos: u64, stop: u64) -> u64 {
    let i = pos
    if packet_at(i) == 45 { i = i + 1 }
    if (i >= stop) || !ascii_digit(packet_at(i)) { return BAD }
    if packet_at(i) == 48 { i = i + 1 } else { i = digits(i, stop) }
    if (i < stop) && (packet_at(i) == 46) {
        i = i + 1
        if (i >= stop) || !ascii_digit(packet_at(i)) { return BAD }
        i = digits(i, stop)
    }
    if (i < stop) && ((packet_at(i) | 32) == 101) {
        i = i + 1
        if (packet_at(i) == 43) || (packet_at(i) == 45) { i = i + 1 }
        if (i >= stop) || !ascii_digit(packet_at(i)) { return BAD }
        i = digits(i, stop)
    }
    return i
}

fn json_atom(node: u64, pos: u64, stop: u64) -> u64 {
    let c = packet_at(pos)
    if c == 34 { return json_string(node, pos, stop) }
    if ascii_digit(c) || (c == 45) {
        let nxt = json_number(pos, stop)
        if nxt == BAD { return BAD }
        cell(node, 35, pos, nxt - pos)
        return nxt
    }
    let desc = S_NULL
    if c == 116 { desc = S_TRUE }
    if c == 102 { desc = S_FALSE }
    let len = desc & 1023
    let i = 0
    let ticks = 5
    while (ticks > 0) && (i < len) {
        ticks = ticks - 1
        if packet_at(pos + i) != literal_ch(desc, i) { return BAD }
        i = i + 1
    }
    cell(node, c, pos, len)
    return pos + len
}

fn parent_node(depth: u64) -> u64 {
    if depth < 64 { return parents[depth] }
    return 0
}

fn close_node(node: u64, nxt: u64) {
    if node < 8192 { nodes[node].after = nxt }
}

// States: 0 value, 1 first key, 2 first array element, 3 comma/end, 4 key.
fn parse_json(stop: u64) -> bool {
    let i = 0
    let depth = 0
    let mode = 0
    let node = 1
    let ticks = 524289
    while ticks > 0 {
        ticks = ticks - 1
        i = skip_ws(i, stop)
        if (depth == 0) && (mode == 3) { return i == stop }
        if i >= stop { return false }
        let c = packet_at(i)
        if (c == 125) || (c == 93) {
            if (depth == 0) || (mode == 0) || (mode == 4) { return false }
            depth = depth - 1
            let container = parent_node(depth)
            if (jtag(container) + 2) != c { return false }
            close_node(container, node)
            mode = 3
            i = i + 1
        } else if mode == 3 {
            if c != 44 { return false }
            mode = 0
            if jtag(parent_node(depth - 1)) == 123 { mode = 4 }
            i = i + 1
        } else {
            if node >= 8192 { return false }
            if (mode == 1) || (mode == 4) {
                if c != 34 { return false }
                i = json_string(node, i, stop)
                if i >= stop { return false }
                i = skip_ws(i, stop)
                if (i >= stop) || (packet_at(i) != 58) { return false }
                i = i + 1
                mode = 0
            } else if (c == 123) || (c == 91) {
                if depth >= 64 { return false }
                parents[depth] = node
                depth = depth + 1
                cell(node, c, i, 0)
                i = i + 1
                if c == 123 { mode = 1 } else { mode = 2 }
            } else {
                i = json_atom(node, i, stop)
                if i > stop { return false }
                mode = 3
            }
            node = node + 1
        }
    }
    return false
}

fn equals(node: u64, desc: u64) -> bool {
    let n = desc & 1023
    if (jtag(node) != 34) || (jsize(node) != n) { return false }
    let i = 0
    let ticks = 1023
    while (ticks > 0) && (i < n) {
        ticks = ticks - 1
        if jchar(node, i) != literal_ch(desc, i) { return false }
        i = i + 1
    }
    return true
}

fn member(obj: u64, desc: u64) -> u64 {
    if jtag(obj) != 123 { return 0 }
    let i = obj + 1
    let stop = jnext(obj)
    let ticks = 8192
    while (ticks > 0) && (i < stop) {
        ticks = ticks - 1
        if equals(i, desc) { return i + 1 }
        i = jnext(i + 1)
    }
    return 0
}

fn raw_char(node: u64, i: u64) -> u64 {
    if node < 8192 { return packet_at(nodes[node].first + i) }
    return 0
}

fn natural(node: u64) -> u64 {
    let n = jsize(node)
    if (jtag(node) != 35) || (n > 10) { return BAD }
    let num = 0
    let i = 0
    let ticks = 10
    while (ticks > 0) && (i < n) {
        ticks = ticks - 1
        let c = raw_char(node, i)
        if !ascii_digit(c) { return BAD }
        num = num * 10 + c - 48
        i = i + 1
    }
    return num
}

fn emit_node(node: u64) {
    let tag = jtag(node)
    if (tag != 34) && (tag != 35) { say(S_NULL); return }
    if tag == 34 { put(34) }
    let i = 0
    let n = jsize(node)
    let ticks = 524288
    while (ticks > 0) && (i < n) {
        ticks = ticks - 1
        if tag == 34 { quoted_unit(jchar(node, i)) } else { put(raw_char(node, i)) }
        i = i + 1
    }
    if tag == 34 { put(34) }
}
