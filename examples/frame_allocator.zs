// Physical 4KB Page-Frame Bitmap Allocator (256 frames = 4 x 64-bit bitmap words)
// Exercises contiguous `mem` arrays, `#` slot references, `@` in-place mutation,
// definite assignment, and `PageAligned` postconditions.

const RAM_BASE: u64 = 0x80000000
const BITMAP_WORDS: u64 = 4
const TOTAL_FRAMES: u64 = 256
const ALLOC_OOM: u64 = 0

mem frame_bitmap[4]

pred ValidFrameIndex(idx: u64) {
    idx < TOTAL_FRAMES
}

pred PageAlignedOrNull(addr: u64) {
    (addr == 0) || ((addr >= RAM_BASE) && ((addr & 0xFFF) == 0))
}

fn set_bit_via_ref(slot: u64#, bit_pos: u64)
where (bit_pos < 64) {
    let mask = 1 << bit_pos
    @slot = @slot | mask
    must((@slot & mask) != 0)
}

fn clear_bit_via_ref(slot: u64#, bit_pos: u64)
where (bit_pos < 64) {
    let mask = 1 << bit_pos
    @slot = @slot & (~mask)
    must((@slot & mask) == 0)
}

fn is_frame_allocated(frame_idx: ValidFrameIndex) -> (used: bool) {
    let word_idx = frame_idx >> 6
    let bit_pos = frame_idx & 63
    must(word_idx < BITMAP_WORDS)
    must(bit_pos < 64)
    let word = frame_bitmap[word_idx]
    return ((word >> bit_pos) & 1) != 0
}

fn alloc_specific_frame(frame_idx: ValidFrameIndex) -> (phys_addr: PageAlignedOrNull) {
    let word_idx = frame_idx >> 6
    let bit_pos = frame_idx & 63
    must(word_idx < BITMAP_WORDS)
    must(bit_pos < 64)

    let word = frame_bitmap[word_idx]
    if ((word >> bit_pos) & 1) != 0 {
        return ALLOC_OOM
    }

    let slot_ref: u64# = #frame_bitmap[word_idx]
    set_bit_via_ref(slot_ref, bit_pos)

    let addr = RAM_BASE + (frame_idx << 12)
    must(addr >= RAM_BASE)
    must((addr & 0xFFF) == 0)
    return addr
}

fn alloc_first_free() -> (phys_addr: PageAlignedOrNull) {
    let w = 0
    while w < BITMAP_WORDS invariant (w <= BITMAP_WORDS) {
        let bits = frame_bitmap[w]
        if bits != 0xFFFFFFFFFFFFFFFF {
            let b = 0
            while b < 64 invariant (b <= 64, w < BITMAP_WORDS) {
                if ((bits >> b) & 1) == 0 {
                    let slot_ref = #frame_bitmap[w]
                    set_bit_via_ref(slot_ref, b)
                    let frame_idx = (w << 6) + b
                    must(frame_idx < TOTAL_FRAMES)
                    let addr = RAM_BASE + (frame_idx << 12)
                    return addr
                }
                b = b + 1
            }
        }
        w = w + 1
    }
    return ALLOC_OOM
}

fn free_frame(phys_addr: u64) -> (ok: bool)
where (
    phys_addr >= RAM_BASE,
    (phys_addr & 0xFFF) == 0
) {
    let offset = phys_addr - RAM_BASE
    let frame_idx = offset >> 12
    if frame_idx >= TOTAL_FRAMES {
        return false
    }
    let word_idx = frame_idx >> 6
    let bit_pos = frame_idx & 63
    must(word_idx < BITMAP_WORDS)
    must(bit_pos < 64)

    let word = frame_bitmap[word_idx]
    // Double-free check
    if ((word >> bit_pos) & 1) == 0 {
        return false
    }

    let slot_ref = #frame_bitmap[word_idx]
    clear_bit_via_ref(slot_ref, bit_pos)
    return true
}
