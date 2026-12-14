// Counterexample Fuzzing Demo: Classic 64-Bit Kernel Bounds-Check Wraparound CVE
// Run: `py -m zsc fuzz examples/cve_wraparound_demo.zs`
// Notice how `check_slice_buggy` fails in milliseconds on `offset = 0xFFFFFFFFFFFFF000, len = 0x2000`
// because `(offset + len)` wraps modulo 2^64 to `0x1000 <= limit`, violating the invariant!

pred TrueSubrange(offset: u64, len: u64, limit: u64) {
    (offset <= limit) && (len <= (limit - offset))
}

fn check_slice_buggy(offset: u64, len: u64, limit: u64) -> (accepted: bool) {
    // BUG: Naive C-style bounds check `(offset + len) <= limit` overflows 64-bit word!
    if (offset + len) <= limit {
        must(TrueSubrange(offset, len, limit))
        return true
    }
    return false
}

fn check_slice_safe(offset: u64, len: u64, limit: u64) -> (accepted: bool) {
    // FIXED: Subtraction after `offset <= limit` cannot underflow or wrap!
    if offset <= limit {
        if len <= (limit - offset) {
            must(TrueSubrange(offset, len, limit))
            return true
        }
    }
    return false
}
