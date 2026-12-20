// zlib (RFC 1950) and DEFLATE (RFC 1951) decompression, written from the RFCs
// and from specs/Deflate. No implementation source was read; see
// specs/Deflate/README.md for the clean-room policy.
//
// Copyright (c) 2026 Alan Oursland. MIT License, see LICENSE.
//
// The host puts the compressed bytes in `input` and, for a zlib stream with a
// preset dictionary, the dictionary at the start of `window`. The output is
// window[out_start[0] .. out_len[0]]. Each entry point returns OK, BAD (the
// specification rejects the stream) or FULL (a buffer is too small; this says
// nothing about the stream).
//
// Internal functions return ERR for any failure. FULL is told apart from BAD
// by the `full` cell.

const IN_CAP = 1048576
const OUT_CAP = 8388608
const OK = 0
const BAD = 1
const FULL = 2
const ERR = 0xFFFFFFFFFFFFFFFF

mem input[1048576]: u8
mem window[8388608]: u8
mem in_len[1]
mem bitpos[1]
mem out_len[1]
mem out_start[1]
mem consumed[1]
mem full[1]

// Code lengths of the alphabet being read: up to 286 + 30 for a dynamic
// block, 288 for the fixed literal/length code, 19 for the code-length code.
mem lens[320]
// Three canonical codes, 0 literal/length, 1 distance, 2 code length.
// hcount[16 * c + l] is the number of symbols of length l, and hsym[288 * c ..]
// lists the symbols ordered by length, then by value (RFC 1951 §3.2.2).
mem hcount[48]
mem hsym[864]
mem next[16]

const KIND_CL = 0
const KIND_LIT = 1
const KIND_DIST = 2

// --- Bits (§3.1.1) ----------------------------------------------------------

fn in_byte(p: u64) -> (b: u64) where (b < 256) {
    if p < IN_CAP { return input[p] }
    return 0
}

// The next n bits, least significant first, or ERR if the input ends.
fn read_bits(n: u64) -> (v: u64) where (n <= 16, (v < (1 << n)) || (v == ERR)) {
    let pos = bitpos[0]
    if (pos + n) > (in_len[0] * 8) { return ERR }
    let v = 0
    let i = 0
    while i < n invariant (i <= n, v < (1 << i)) {
        let p = pos + i
        let bit = (in_byte(p >> 3) >> (p & 7)) & 1
        v = v | (bit << i)
        i = i + 1
    }
    bitpos[0] = pos + n
    return v
}

// --- Canonical Huffman codes (§3.2.2) ---------------------------------------

// Builds code c from lens[base .. base + n], or returns ERR if the lengths are
// oversubscribed, or incomplete beyond what `kind` allows (Deflate.allowedLengths).
fn build(c: u64, base: u64, n: u64, kind: u64) -> u64
    where (c < 3, n <= 288, base <= 320, n <= (320 - base)) {
    let row = c * 16
    let l = 0
    while l < 16 invariant (row <= 32) {
        hcount[row + l] = 0
        l = l + 1
    }
    let s = 0
    while s < n invariant (row <= 32) {
        let len = lens[base + s] & 15
        hcount[row + len] = hcount[row + len] + 1
        s = s + 1
    }
    hcount[row] = 0
    let kraft = 0
    let used = 0
    l = 1
    while l < 16 invariant (row <= 32) {
        kraft = kraft + (hcount[row + l] << (15 - l))
        used = used + hcount[row + l]
        l = l + 1
    }
    if kraft > 32768 { return ERR }
    if kraft < 32768 {
        let single = (used == 1) && (hcount[row + 1] == 1)
        if kind == KIND_CL { return ERR }
        if (kind == KIND_LIT) && !single { return ERR }
        if (kind == KIND_DIST) && !single && (used != 0) { return ERR }
    }
    next[0] = 0
    next[1] = 0
    l = 1
    while l < 15 invariant (row <= 32) {
        next[l + 1] = next[l] + hcount[row + l]
        l = l + 1
    }
    s = 0
    while s < n invariant (row <= 32) {
        let len = lens[base + s] & 15
        if len != 0 {
            let k = next[len]
            if k >= 288 { return ERR }
            hsym[(c * 288) + k] = s
            next[len] = k + 1
        }
        s = s + 1
    }
    return 0
}

// Reads one symbol of code c, a bit at a time from the most significant bit
// of the code, or returns ERR.
fn decode(c: u64) -> u64 where (c < 3) {
    let code = 0
    let first = 0
    let index = 0
    let len = 1
    while len < 16 {
        let b = read_bits(1)
        if b == ERR { return ERR }
        code = code | b
        let count = hcount[(c * 16) + len]
        // Codes of length len are first .. first + count - 1. When code is
        // below first, the subtraction wraps and the test fails.
        if (code - first) < count {
            let j = index + (code - first)
            if j >= 288 { return ERR }
            return hsym[(c * 288) + j]
        }
        index = index + count
        first = (first + count) << 1
        code = code << 1
        len = len + 1
    }
    return ERR
}

// --- Output ------------------------------------------------------------------

fn put(v: u64) -> u64 where (v < 256) {
    let p = out_len[0]
    if p >= OUT_CAP {
        full[0] = 1
        return ERR
    }
    window[p] = v
    out_len[0] = p + 1
    return 0
}

// §3.2.3: copies length bytes from dist bytes back. The copy may overlap
// the bytes it writes.
fn copy(dist: u64, length: u64) -> u64 {
    let p = out_len[0]
    if (dist == 0) || (dist > p) { return ERR }
    if (p > OUT_CAP) || (length > (OUT_CAP - p)) {
        full[0] = 1
        return ERR
    }
    let stop = p + length
    while p < stop invariant (stop <= OUT_CAP, 0 < dist, dist <= p) {
        window[p] = window[p - dist]
        p = p + 1
    }
    out_len[0] = stop
    return 0
}

// --- Blocks (§3.2.3 to §3.2.7) -----------------------------------------------

// §3.2.4. LEN and NLEN start at a byte boundary.
fn stored() -> u64 {
    bitpos[0] = (bitpos[0] + 7) & ~7
    let len = read_bits(16)
    if len == ERR { return ERR }
    let nlen = read_bits(16)
    if nlen == ERR { return ERR }
    if nlen != (65535 - len) { return ERR }
    let src = bitpos[0] >> 3
    let lim = in_len[0]
    if (src > lim) || (len > (lim - src)) { return ERR }
    let p = out_len[0]
    if (p > OUT_CAP) || (len > (OUT_CAP - p)) {
        full[0] = 1
        return ERR
    }
    let k = 0
    while k < len invariant (p <= OUT_CAP, len <= (OUT_CAP - p)) {
        let b = in_byte(src + k)
        window[p + k] = b
        k = k + 1
    }
    out_len[0] = p + len
    bitpos[0] = (src + len) * 8
    return 0
}

// §3.2.5: the length of length symbol 257 + i, i < 29, without its extra bits.
fn length_base(i: u64) -> u64 where (i < 29) {
    if i < 8 { return i + 3 }
    if i == 28 { return 258 }
    return ((4 + (i & 3)) << ((i >> 2) - 1)) + 3
}

fn length_extra(i: u64) -> (e: u64) where (i < 29, e <= 5) {
    if (i < 8) || (i == 28) { return 0 }
    return (i >> 2) - 1
}

// §3.2.5: the distance of distance symbol d, d < 30, without its extra bits.
fn dist_base(d: u64) -> u64 where (d < 30) {
    if d < 4 { return d + 1 }
    return ((2 + (d & 1)) << ((d >> 1) - 1)) + 1
}

fn dist_extra(d: u64) -> (e: u64) where (d < 30, e <= 13) {
    if d < 4 { return 0 }
    return (d >> 1) - 1
}

// §3.2.3: literals and <length, distance> pairs until end of block.
fn codes() -> u64 {
    while true {
        let sym = decode(0)
        if sym == ERR { return ERR }
        if sym < 256 {
            if put(sym) == ERR { return ERR }
        } else if sym == 256 {
            return 0
        } else {
            let i = sym - 257
            if i >= 29 { return ERR }
            let x = read_bits(length_extra(i))
            if x == ERR { return ERR }
            let length = length_base(i) + x
            let d = decode(1)
            if d == ERR { return ERR }
            if d >= 30 { return ERR }
            let y = read_bits(dist_extra(d))
            if y == ERR { return ERR }
            if copy(dist_base(d) + y, length) == ERR { return ERR }
        }
    }
    return ERR
}

// §3.2.6: the fixed codes.
fn fixed() -> u64 {
    let s = 0
    while s < 288 {
        let len = 8
        if (s >= 144) && (s < 256) { len = 9 }
        if (s >= 256) && (s < 280) { len = 7 }
        lens[s] = len
        s = s + 1
    }
    build(0, 0, 288, KIND_LIT)
    s = 0
    while s < 32 {
        lens[s] = 5
        s = s + 1
    }
    build(1, 0, 32, KIND_DIST)
    return 0
}

// §3.2.7: the order of the code-length code lengths, five bits each:
// 16 17 18 0 8 7 9 6 10 5 11 4 | 12 3 13 2 14 1 15.
const CL_ORDER_LO = 0x22CAA324E804A30
const CL_ORDER_HI = 0x3C2E1346C

fn cl_order(i: u64) -> (s: u64) where (i < 19, s < 32) {
    if i < 12 { return (CL_ORDER_LO >> (5 * i)) & 31 }
    return (CL_ORDER_HI >> (5 * (i - 12))) & 31
}

// §3.2.7: a dynamic block's header, which defines its two codes.
fn dynamic() -> u64 {
    let lit5 = read_bits(5)
    if lit5 == ERR { return ERR }
    let dist5 = read_bits(5)
    if dist5 == ERR { return ERR }
    let cl4 = read_bits(4)
    if cl4 == ERR { return ERR }
    let hlit = lit5 + 257
    let hdist = dist5 + 1
    let hclen = cl4 + 4
    if hlit > 286 { return ERR }
    if hdist > 30 { return ERR }
    let i = 0
    while i < 19 {
        lens[i] = 0
        i = i + 1
    }
    i = 0
    while i < hclen invariant (hclen <= 19) {
        let v = read_bits(3)
        if v == ERR { return ERR }
        lens[cl_order(i)] = v
        i = i + 1
    }
    if build(2, 0, 19, KIND_CL) == ERR { return ERR }
    let total = hlit + hdist
    i = 0
    while i < total invariant (total <= 316, i <= total) {
        let sym = decode(2)
        if sym == ERR { return ERR }
        if sym < 16 {
            lens[i] = sym
            i = i + 1
        } else {
            let val = 0
            let rep = 0
            if sym == 16 {
                if i == 0 { return ERR }
                val = lens[i - 1]
                let x = read_bits(2)
                if x == ERR { return ERR }
                rep = 3 + x
            } else if sym == 17 {
                let x = read_bits(3)
                if x == ERR { return ERR }
                rep = 3 + x
            } else {
                let x = read_bits(7)
                if x == ERR { return ERR }
                rep = 11 + x
            }
            if rep > (total - i) { return ERR }
            let stop = i + rep
            while i < stop invariant (stop <= total, total <= 316) {
                lens[i] = val
                i = i + 1
            }
        }
    }
    if build(0, 0, hlit, KIND_LIT) == ERR { return ERR }
    if build(1, hlit, hdist, KIND_DIST) == ERR { return ERR }
    return 0
}

// §3.2.3: the blocks, from bit `start`, until the one with BFINAL set.
fn blocks(start: u64) -> u64 {
    bitpos[0] = start
    while true {
        let final = read_bits(1)
        if final == ERR { return ERR }
        let btype = read_bits(2)
        if btype == ERR { return ERR }
        let r = ERR
        if btype == 0 {
            r = stored()
        } else if btype == 1 {
            fixed()
            r = codes()
        } else if btype == 2 {
            r = dynamic()
            if r != ERR { r = codes() }
        }
        if r == ERR { return ERR }
        if final == 1 { return 0 }
    }
    return ERR
}

fn failure() -> u64 {
    if full[0] != 0 { return FULL }
    return BAD
}

// A raw DEFLATE stream (Deflate.inflate).
fn inflate_raw(n: u64) -> (status: u64) where (n <= IN_CAP) {
    in_len[0] = n
    full[0] = 0
    out_len[0] = 0
    out_start[0] = 0
    if blocks(0) == ERR { return failure() }
    consumed[0] = (bitpos[0] + 7) >> 3
    return OK
}

// --- zlib (RFC 1950) ---------------------------------------------------------

// §2.2: Adler-32 of window[lo .. hi].
fn adler(lo: u64, hi: u64) -> u64 where (hi <= OUT_CAP) {
    let a = 1
    let b = 0
    let i = lo
    while i < hi invariant (hi <= OUT_CAP) {
        a = (a + window[i]) % 65521
        b = (b + a) % 65521
        i = i + 1
    }
    return (b << 16) | a
}

// §2.1: four bytes, most significant first.
fn be32(p: u64) -> u64 {
    return (in_byte(p) << 24) | (in_byte(p + 1) << 16) | (in_byte(p + 2) << 8) | in_byte(p + 3)
}

// A zlib stream (Deflate.Zlib.decompress). When have_dict is 1, the preset
// dictionary is window[0 .. dict_n].
fn zlib_decompress(n: u64, dict_n: u64, have_dict: u64) -> (status: u64)
    where (n <= IN_CAP, dict_n <= OUT_CAP) {
    in_len[0] = n
    full[0] = 0
    out_len[0] = 0
    out_start[0] = 0
    if n < 2 { return BAD }
    let cmf = input[0]
    let flg = input[1]
    if (((cmf << 8) | flg) % 31) != 0 { return BAD }
    if (cmf & 15) != 8 { return BAD }
    if (cmf >> 4) > 7 { return BAD }
    let start = 2
    if ((flg >> 5) & 1) == 1 {
        if n < 6 { return BAD }
        if have_dict != 1 { return BAD }
        if be32(2) != adler(0, dict_n) { return BAD }
        out_len[0] = dict_n
        out_start[0] = dict_n
        start = 6
    }
    if blocks(start * 8) == ERR { return failure() }
    let last = (bitpos[0] + 7) >> 3
    if (last > n) || (4 > (n - last)) { return BAD }
    let total = out_len[0]
    if total > OUT_CAP { return BAD }
    if be32(last) != adler(out_start[0], total) { return BAD }
    consumed[0] = last + 4
    return OK
}
