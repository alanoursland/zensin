// Byte transport. The only host services are one read and one write.
// A header occupies at most 1024 bytes, a JSON body at most 512 KiB.
import lsp_literals

ext fn lsp_read(dst: mut_bytes(n), n: u64) -> (got: u64) where (got <= n)
ext fn lsp_write(src: bytes(n), n: u64) -> (sent: u64) where (sent <= n)

const BODY_MAX = 524288
const OUTPUT_MAX = 2097152
const BAD = 0xFFFFFFFFFFFFFFFF
mem chunk[4096]: u8
mem packet[524288]: u8
mem output[2097152]: u8
mem out_pos[1]
mem io_error[1]

fn packet_at(pos: u64) -> u64 {
    if pos < BODY_MAX { return packet[pos] }
    return 0
}

fn ascii_digit(ch: u64) -> bool {
    return (48 <= ch) && (ch <= 57)
}

fn space(ch: u64) -> bool {
    return (ch == 32) || (ch == 9)
}

fn header_name(pos: u64) -> bool {
    let i = 0
    let ticks = 15
    while (ticks > 0) && (i < 15) {
        ticks = ticks - 1
        let ch = packet_at(pos + i)
        if (ch >= 65) && (ch <= 90) { ch = ch + 32 }
        if ch != literal_ch(S_LEN, i) { return false }
        i = i + 1
    }
    return true
}

fn header_count(pos: u64, stop: u64) -> u64 {
    let num = 0
    let state = 0
    let i = pos
    let ticks = 1024
    while (ticks > 0) && (i < stop) {
        ticks = ticks - 1
        let ch = packet_at(i)
        if ascii_digit(ch) {
            if state == 2 { return BAD }
            num = num * 10 + (ch - 48)
            // Reject before the next multiply, including oversized declarations.
            if num > BODY_MAX { return BAD }
            state = 1
        } else if space(ch) {
            if state == 1 { state = 2 }
        } else { return BAD }
        i = i + 1
    }
    if (state == 0) || (num == 0) { return BAD }
    return num
}

fn parse_header(n: u64) -> u64 {
    let result = BAD
    let i = 0
    let first = 0
    let ticks = 1024
    while (ticks > 0) && (i < n) {
        ticks = ticks - 1
        if packet_at(i) == 10 {
            if (i == first) || (packet_at(i - 1) != 13) { return BAD }
            if (first + 1) == i { return result }
            if ((first + 15) < i) && header_name(first) {
                if result != BAD { return BAD }
                result = header_count(first + 15, i - 1)
                if result == BAD { return BAD }
            }
            first = i + 1
        }
        i = i + 1
    }
    return BAD
}

// Reserve a fixed prefix for the decimal Content-Length line. Saturation
// discards the entire reply, so a partial JSON value never reaches stdout.
fn begin_frame() { out_pos[0] = 32 }
fn put(ch: u64) {
    let pos = out_pos[0]
    if pos < OUTPUT_MAX {
        output[pos] = ch & 255
        out_pos[0] = pos + 1
    } else { out_pos[0] = BAD }
}

fn say(desc: u64) {
    let i = 0
    let ticks = 1023
    while (ticks > 0) && (i < (desc & 1023)) {
        ticks = ticks - 1
        put(literal_ch(desc, i))
        i = i + 1
    }
}

fn decimal(num: u64) {
    let div = 10000000000000000000
    let started = false
    let ticks = 20
    while (ticks > 0) && (div > 0) {
        ticks = ticks - 1
        if div > 0 {
            let digit = (num / div) % 10
            if (digit != 0) || started || (div == 1) {
                put(48 + digit)
                started = true
            }
        }
        div = div / 10
    }
}

// The text arena uses UTF-16 units, including the two halves of astral
// characters. Escape non-ASCII units so output length always counts bytes.
fn quoted_unit(ch: u64) {
    if (ch >= 32) && (ch < 127) && (ch != 34) && (ch != 92) {
        put(ch)
        return
    }
    put(92)
    put(117)
    let shift = 12
    let ticks = 4
    while ticks > 0 {
        ticks = ticks - 1
        let nibble = (ch >> (shift & 15)) & 15
        if nibble < 10 { put(48 + nibble) } else { put(87 + nibble) }
        shift = shift - 4
    }
}

fn write_span(first: u64, stop: u64) -> bool {
    let pos = first
    let ticks = 2097152
    while (ticks > 0) && (pos < stop) {
        ticks = ticks - 1
        if (pos >= OUTPUT_MAX) || (pos >= stop) || (stop > OUTPUT_MAX) { return false }
        let n = stop - pos
        let sent = lsp_write(#output[pos], n)
        if (sent == 0) || (sent > n) { return false }
        pos = pos + sent
    }
    return pos == stop
}

fn flush_frame() {
    let stop = out_pos[0]
    if (stop <= 32) || (stop > OUTPUT_MAX) {
        io_error[0] = 1
        return
    }
    out_pos[0] = 0
    say(S_HEADER)
    decimal(stop - 32)
    say(S_CRLF)
    let count = out_pos[0]
    if count > 32 { io_error[0] = 1; return }
    if !write_span(0, count) { io_error[0] = 1; return }
    if !write_span(32, stop) { io_error[0] = 1 }
}
