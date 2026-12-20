// Translated from Rattle (https://github.com/anthropics/rattle)
// Source: rattle/examples/chunks/src/lib.rt, at commit 3237c1496bb7566637d2bacf51c67d8c984d4e56
// Source: rattle/examples/chunks/tests/src/main.rt, at commit 3237c1496bb7566637d2bacf51c67d8c984d4e56
// Copyright 2026 Anthropic PBC
// Licensed under the Apache License, Version 2.0. See LICENSE-APACHE in this folder.
// Modified: translated from Rattle to Zensin. Zensin has no generics, closures or threads:
// the slice is a range of the word array `items`; the closure `work` is a function reference
// that takes the chunk's number and range; and `thread::join` of two closures is the host's
// `join_halves`, which takes what the two closures capture and calls `between` for each half,
// one of them on a thread of its own. The test's atomic counter of calls is a count of calls
// per chunk, which each chunk's own call writes. Rattle's contracts name its AnTT
// specifications, which are not ported, so only the ones Zensin needs are kept.

// Works on the chunks of a slice in parallel.

const CAP = 1048576

mem items[1048576]

// The host's `thread::join`: runs between(first, middle, base, split, size, work) and
// between(middle, stop, base + split, len - split, size, work), each on a thread of its own
// if it can, and returns when both have. It stops the program if it can't start a thread.
ext fn join_halves(first: u64, middle: u64, stop: u64, base: u64, len: u64, split: u64,
                   size: u64, work: (fn(u64, u64, u64) -> u64)#)

// The chunks have the numbers from `first` up to `stop`, and are items[base .. base + len].
// Half of them go to a new thread, so the calls nest only as deep as the logarithm of their
// number.
fn between(first: u64, stop: u64, base: u64, len: u64, size: u64,
           work: (fn(u64, u64, u64) -> u64)#) where (first < stop) {
    let half = (stop - first) / 2
    if half == 0 {
        let r = (@work)(first, base, len)
        return
    }
    let middle = first + half
    join_halves(first, middle, stop, base, len, half * size, size, work)
}

// Calls `work` with the number and the elements of each chunk of `size`, each on a thread of
// its own. As many threads as chunks may be alive at once.
fn each_chunk(base: u64, len: u64, size: u64, work: (fn(u64, u64, u64) -> u64)#)
    where (0 < size) {
    if len != 0 {
        between(0, ((len - 1) / size) + 1, base, len, size, work)
    }
}

// The closure of `number_rows`: fills a row with its number.
fn fill_row(y: u64, base: u64, len: u64) -> u64 {
    let i = 0
    while (i < len) && ((base + i) < CAP) {
        items[base + i] = y
        i = i + 1
    }
    return 0
}

// Sets each pixel of items[base .. base + len] to the number of its row.
fn number_rows(base: u64, len: u64, width: u64) where (0 < width) {
    each_chunk(base, len, width, #fill_row)
}

// ---- The test (tests/src/main.rt): each chunk gets one call, with its own number and
// elements.

mem test_size[1]
mem calls[1048576]

// The test's closure: counts its call, and takes number * size from each element.
fn test_work(number: u64, base: u64, len: u64) -> u64 {
    if number < CAP { calls[number] = calls[number] + 1 }
    let size = test_size[0]
    let i = 0
    while (i < len) && ((base + i) < CAP) {
        items[base + i] = items[base + i] - (number * size)
        i = i + 1
    }
    return 0
}

fn is_right(len: u64, size: u64) -> bool where (len < 1024, 0 < size) {
    test_size[0] = size
    let i = 0
    while i < len invariant (len < 1024) {
        items[i] = i
        calls[i] = 0
        i = i + 1
    }
    each_chunk(0, len, size, #test_work)
    let chunk_count = (len + (size - 1)) / size
    let fine = true
    let c = 0
    while c < len invariant (len < 1024) {
        let want = 0
        if c < chunk_count { want = 1 }
        if calls[c] != want { fine = false }
        if items[c] != (c % size) { fine = false }
        c = c + 1
    }
    // number_rows on rows that start out as `len`
    i = 0
    while i < len invariant (len < 1024) {
        items[1024 + i] = len
        i = i + 1
    }
    number_rows(1024, len, size)
    i = 0
    while i < len invariant (len < 1024) {
        if items[1024 + i] != (i / size) { fine = false }
        i = i + 1
    }
    return fine
}

fn chunks_test() -> u64 {
    let len = 0
    while len < 20 {
        let size = 1
        while size < (len + 3) invariant (len < 20, 1 <= size, size <= (len + 3)) {
            if !is_right(len, size) { return 1 }
            size = size + 1
        }
        len = len + 1
    }
    return 0
}
