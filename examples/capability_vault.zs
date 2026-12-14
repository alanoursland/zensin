// Fault-Resilient Capability Table & Attenuation Engine
// Each capability occupies 4 contiguous 64-bit words in `cap_table`:
//   [slot*4 + 0] = base
//   [slot*4 + 1] = size
//   [slot*4 + 2] = perms (bits 0..2: R=1, W=2, X=4; bit 3: active=8)
//   [slot*4 + 3] = integrity tag (detects 100% of single-bit SEU / Rowhammer flips!)

const MAX_CAPS: u64 = 16
const CAP_STRIDE: u64 = 4
const CAP_ACTIVE_BIT: u64 = 8
const CAP_PERM_MASK: u64 = 7
const CAP_MAGIC: u64 = 0x9E3779B97F4A7C15

const STATUS_OK: u64 = 1
const STATUS_DENIED: u64 = 0
const STATUS_CORRUPT_FAULT: u64 = 0xDEAD

mem cap_table[64]

pred ValidSlot(slot: u64) {
    slot < MAX_CAPS
}

pred ValidPerms(perms: u64) {
    perms <= 7
}

pred SafeRange(base: u64, size: u64) {
    size <= (0xFFFFFFFFFFFFFFFF - base)
}

fn compute_cap_tag(base: u64, size: u64, raw_perms: u64) -> (tag: u64) {
    let mix_b = base ^ (base >> 17)
    let mix_s = (size << 13) ^ (size >> 7)
    let mix_p = (raw_perms << 29) ^ raw_perms
    return CAP_MAGIC ^ mix_b ^ mix_s ^ mix_p
}

fn mint_root_cap(slot: ValidSlot, base: u64, size: u64, perms: ValidPerms)
where (SafeRange(base, size)) {
    let idx = slot * CAP_STRIDE
    must((idx + 3) < 64)
    let raw_perms = perms | CAP_ACTIVE_BIT
    let tag = compute_cap_tag(base, size, raw_perms)

    cap_table[idx] = base
    cap_table[idx + 1] = size
    cap_table[idx + 2] = raw_perms
    cap_table[idx + 3] = tag
}

fn revoke_cap(slot: ValidSlot) {
    let idx = slot * CAP_STRIDE
    must((idx + 3) < 64)
    let tag = compute_cap_tag(0, 0, 0)
    cap_table[idx] = 0
    cap_table[idx + 1] = 0
    cap_table[idx + 2] = 0
    cap_table[idx + 3] = tag
}

fn attenuate_cap(
    parent_slot: ValidSlot,
    child_slot: ValidSlot,
    offset: u64,
    sub_size: u64,
    perm_mask: ValidPerms
) -> (status: u64)
where (parent_slot != child_slot) {
    let p_idx = parent_slot * CAP_STRIDE
    let c_idx = child_slot * CAP_STRIDE
    must((p_idx + 3) < 64)
    must((c_idx + 3) < 64)

    let p_base = cap_table[p_idx]
    let p_size = cap_table[p_idx + 1]
    let p_raw_perms = cap_table[p_idx + 2]
    let p_tag = cap_table[p_idx + 3]

    // 1. Hardware Fault / Corruption Check BEFORE trusting parent fields!
    if p_tag != compute_cap_tag(p_base, p_size, p_raw_perms) {
        return STATUS_CORRUPT_FAULT
    }

    // 2. Active check
    if (p_raw_perms & CAP_ACTIVE_BIT) == 0 {
        return STATUS_DENIED
    }

    // 3. Overflow-free bounds containment check:
    //    NEVER write `offset + sub_size <= p_size` (wraps on 64-bit overflow!).
    if offset > p_size {
        return STATUS_DENIED
    }
    if sub_size > (p_size - offset) {
        return STATUS_DENIED
    }
    if p_base > (0xFFFFFFFFFFFFFFFF - offset) {
        return STATUS_DENIED
    }

    let p_perms = p_raw_perms & CAP_PERM_MASK
    let c_perms = p_perms & perm_mask

    // Authority Monotonicity Proof Stakes:
    // Child permissions are a strict bitmask subset of parent permissions,
    // and child range sits strictly inside parent range.
    must((c_perms & (~p_perms)) == 0)
    let c_base = p_base + offset
    must(c_base >= p_base)
    must(sub_size <= (p_size - offset))

    let c_raw_perms = c_perms | CAP_ACTIVE_BIT
    let c_tag = compute_cap_tag(c_base, sub_size, c_raw_perms)

    cap_table[c_idx] = c_base
    cap_table[c_idx + 1] = sub_size
    cap_table[c_idx + 2] = c_raw_perms
    cap_table[c_idx + 3] = c_tag
    return STATUS_OK
}

fn check_cap_access(
    slot: ValidSlot,
    req_addr: u64,
    req_len: u64,
    req_perms: ValidPerms
) -> (status: u64)
where (req_perms != 0) {
    let idx = slot * CAP_STRIDE
    must((idx + 3) < 64)

    let base = cap_table[idx]
    let size = cap_table[idx + 1]
    let raw_perms = cap_table[idx + 2]
    let tag = cap_table[idx + 3]

    // Detect single-event upset / Rowhammer bit-flip before authorizing memory access
    if tag != compute_cap_tag(base, size, raw_perms) {
        return STATUS_CORRUPT_FAULT
    }
    if (raw_perms & CAP_ACTIVE_BIT) == 0 {
        return STATUS_DENIED
    }

    let perms = raw_perms & CAP_PERM_MASK
    if (perms & req_perms) != req_perms {
        return STATUS_DENIED
    }

    if req_addr < base {
        return STATUS_DENIED
    }
    let rel_off = req_addr - base
    if rel_off > size {
        return STATUS_DENIED
    }
    if req_len > (size - rel_off) {
        return STATUS_DENIED
    }

    return STATUS_OK
}
