// Branchless Extended Hamming(64, 57) SECDED Self-Healing Capability Word
// Packs a 57-bit capability payload (e.g. 44-bit physical frame + 13-bit perms/ASID)
// together with 6 Hamming syndrome parity bits (positions 1, 2, 4, 8, 16, 32) and
// 1 overall even-parity bit (position 0) into a SINGLE 64-bit machine word:
//   - 0 bit flips : `ECC_OK` (0) — exact payload returned
//   - 1 bit flip  : `ECC_HEALED_1BIT` (1) — automatically self-heals in `ecc_vault` & logs scrub!
//   - 2 bit flips : `ECC_FAULT_2BIT` (0xDEAD) — 100% of all C(64,2) = 2,016 pairs trapped!

const MAX_DATA57: u64 = 0x01FFFFFFFFFFFFFF

const SYN_MASK_0: u64 = 0xAAAAAAAAAAAAAAAA
const SYN_MASK_1: u64 = 0xCCCCCCCCCCCCCCCC
const SYN_MASK_2: u64 = 0xF0F0F0F0F0F0F0F0
const SYN_MASK_3: u64 = 0xFF00FF00FF00FF00
const SYN_MASK_4: u64 = 0xFFFF0000FFFF0000
const SYN_MASK_5: u64 = 0xFFFFFFFF00000000

const ECC_OK: u64 = 0
const ECC_HEALED_1BIT: u64 = 1
const ECC_FAULT_2BIT: u64 = 0xDEAD

const VAULT_SLOTS: u64 = 16
mem ecc_vault[16]
// [0] = clean_reads, [1] = healed_1bit_scrubs, [2] = uncorrectable_2bit_traps
mem ecc_stats[3]

pred ValidData57(d: u64) {
    d <= MAX_DATA57
}

pred ValidVaultSlot(s: u64) {
    s < VAULT_SLOTS
}

fn parity64(x: u64) -> (p: u64)
where (p <= 1) {
    let t0 = x ^ (x >> 32)
    let t1 = t0 ^ (t0 >> 16)
    let t2 = t1 ^ (t1 >> 8)
    let t3 = t2 ^ (t2 >> 4)
    let t4 = t3 ^ (t3 >> 2)
    let t5 = t4 ^ (t4 >> 1)
    return t5 & 1
}

fn secded_syndrome(cw: u64) -> (syn: u64)
where (syn < 64) {
    let b0 = parity64(cw & SYN_MASK_0)
    let b1 = parity64(cw & SYN_MASK_1) << 1
    let b2 = parity64(cw & SYN_MASK_2) << 2
    let b3 = parity64(cw & SYN_MASK_3) << 3
    let b4 = parity64(cw & SYN_MASK_4) << 4
    let b5 = parity64(cw & SYN_MASK_5) << 5
    let s = (b0 | b1 | b2 | b3 | b4 | b5) & 63
    return s
}

fn scatter_57_to_64(d: ValidData57) -> (raw_cw: u64) {
    let c0 = (d & 0x1) << 3
    let c1 = (d & 0xE) << 4
    let c2 = (d & 0x7F0) << 5
    let c3 = (d & 0x3FFF800) << 6
    let c4 = (d & 0x01FFFFFFFC000000) << 7
    return c0 | c1 | c2 | c3 | c4
}

fn gather_64_to_57(cw: u64) -> (d: ValidData57) {
    let d0 = (cw >> 3) & 0x1
    let d1 = (cw >> 4) & 0xE
    let d2 = (cw >> 5) & 0x7F0
    let d3 = (cw >> 6) & 0x3FFF800
    let d4 = (cw >> 7) & 0x01FFFFFFFC000000
    let out = (d0 | d1 | d2 | d3 | d4) & MAX_DATA57
    return out
}

fn secded_encode(payload: ValidData57) -> (codeword: u64) {
    let base = scatter_57_to_64(payload)
    let p1 = parity64(base & SYN_MASK_0) << 1
    let p2 = parity64(base & SYN_MASK_1) << 2
    let p4 = parity64(base & SYN_MASK_2) << 4
    let p8 = parity64(base & SYN_MASK_3) << 8
    let p16 = parity64(base & SYN_MASK_4) << 16
    let p32 = parity64(base & SYN_MASK_5) << 32

    let with_hamming = base | p1 | p2 | p4 | p8 | p16 | p32
    let p0 = parity64(with_hamming)
    return with_hamming | p0
}

fn vault_store_cap(slot: ValidVaultSlot, payload: ValidData57) {
    ecc_vault[slot] = secded_encode(payload)
}

fn vault_read_and_heal(slot: ValidVaultSlot, out_payload: u64#) -> (status: u64) {
    let cw = ecc_vault[slot]
    let syn = secded_syndrome(cw)
    let ov_p = parity64(cw)

    if (ov_p == 0) && (syn == 0) {
        @out_payload = gather_64_to_57(cw)
        ecc_stats[0] = ecc_stats[0] + 1
        return ECC_OK
    }

    if ov_p == 1 {
        // Single-bit flip at exact bit index `syn` (`0..63`)!
        // Self-heal memory in place (memory scrubbing) so a second SEU won't accumulate!
        must(syn < 64)
        let healed_cw = cw ^ (1 << syn)
        ecc_vault[slot] = healed_cw
        @out_payload = gather_64_to_57(healed_cw)
        ecc_stats[1] = ecc_stats[1] + 1
        return ECC_HEALED_1BIT
    }

    // `ov_p == 0 && syn != 0`: uncorrectable double-bit (even-weight) corruption!
    @out_payload = 0
    ecc_stats[2] = ecc_stats[2] + 1
    return ECC_FAULT_2BIT
}
