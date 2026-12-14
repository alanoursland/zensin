// Microkernel 4KB Page Alignment & Page-Table Entry (PTE) Bitfield Primitives
// Exercises user-grown `pred` refinements, `where` preconditions/postconditions,
// flow-sensitive `must(x: Pred)`, and `must(false)` dead-branch elimination.

const PAGE_SIZE: u64 = 0x1000
const PAGE_MASK: u64 = 0xFFF
const MAX_ALIGNABLE_ADDR: u64 = 0xFFFFFFFFFFFFF000

const PTE_VALID: u64 = 1
const PTE_READ: u64 = 2
const PTE_WRITE: u64 = 4
const PTE_EXEC: u64 = 8

pred NonZero(x: u64) {
    x != 0
}

pred PowerOfTwo(x: u64) {
    (x != 0) && ((x & (x - 1)) == 0)
}

pred PageAligned(addr: u64) {
    (addr != 0) && ((addr & PAGE_MASK) == 0)
}

pred ValidRwxFlags(flags: u64) {
    // W^X microkernel policy: a page cannot be simultaneously writable and executable!
    (flags <= 15) && (!(((flags & PTE_WRITE) != 0) && ((flags & PTE_EXEC) != 0)))
}

fn align_down_4k(addr: u64) -> (aligned: u64)
where (
    addr >= PAGE_SIZE,
    aligned: PageAligned,
    aligned <= addr
) {
    let res = addr & (~PAGE_MASK)
    must(res: PageAligned)
    return res
}

fn align_up_4k(addr: u64) -> (aligned: u64)
where (
    addr != 0,
    addr <= MAX_ALIGNABLE_ADDR,
    aligned: PageAligned,
    aligned >= addr
) {
    let bumped = addr + PAGE_MASK
    let res = bumped & (~PAGE_MASK)
    must(res: PageAligned)
    return res
}

fn encode_sv39_pte(phys_frame: PageAligned, flags: ValidRwxFlags) -> (pte: u64)
where (
    (phys_frame >> 56) == 0
) {
    // RISC-V Sv39 style: physical frame >> 12 placed at bit 10, flags in low 4 bits
    let ppn = phys_frame >> 12
    let entry = (ppn << 10) | flags | PTE_VALID
    must((entry & PTE_VALID) != 0)
    // Verify W^X invariant preserved in encoded PTE
    must(!(((entry & PTE_WRITE) != 0) && ((entry & PTE_EXEC) != 0)))
    return entry
}

fn decode_sv39_phys(pte: u64) -> (phys: u64)
where (
    (pte & PTE_VALID) != 0,
    (pte >> 10) != 0,
    ((pte >> 10) >> 44) == 0,
    phys: PageAligned
) {
    let ppn = (pte >> 10) & 0xFFFFFFFFFFF
    let addr = ppn << 12
    must(addr: PageAligned)
    return addr
}

fn classify_access_tier(level: u64) -> (mask: u64)
where (
    level < 3,
    mask <= 7
) {
    let out: u64
    if level == 0 {
        out = 1
    } else if level == 1 {
        out = 3
    } else if level == 2 {
        out = 7
    } else {
        // Unreachable because caller owes `level < 3`!
        // Compiles to `__builtin_unreachable()` / zero panic instructions in C.
        must(false)
    }
    return out
}
