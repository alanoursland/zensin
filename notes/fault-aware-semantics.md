# Fault-Aware Operational Semantics & Corruption Detection

> **Status:** Design exploration bridging the top-level `README.md` vision (*"Beyond Idealized Machines: Surviving Faults & Corruption"*) with the minimal `Zs-0` language, Python fault-injection simulator, and Lean 4 proof model.

---

## 1. The Gap in Traditional Formal Verification

Even flagship verified systems (seL4, CompCert) verify software under an **idealized RAM assumption**:
$$\text{read}(\text{write}(M, a, v), a) = v$$

On real hardware—aerospace, automotive, defense, edge servers, or hostile physical environments—that axiom can be violated mid-execution by:
- **Single-Event Upsets (SEUs) / Cosmic Rays:** 1-bit or multi-bit flips in SRAM/DRAM or registers.
- **Rowhammer & Microarchitectural Disturbance:** Targeted bit-flips across adjacent physical DRAM rows (`parent.perms` flipping from read-only `0b001` to read-write-exec `0b111`!).
- **Voltage / Clock Glitching:** Skipping a single branch instruction or corrupting an ALU result.
- **Rogue DMA:** An unisolated peripheral overwriting physical frames outside expected OS paths.

---

## 2. How Zensin Models Fault Resilience Without Bloating the Seed Language

Rather than baking magical fault-tolerance keywords into the seed compiler first, Zensin can express **provable corruption detection** directly using `Zs-0` primitives (`u64` bitwise ops, `pred`, `must`, and Lean 4 bit-vector theorems)!

### Pattern A: Redundant / Checksummed Capability Words (Hamming / Parity / Folded-XOR)

Suppose a capability entry stores `(base, size, perms, tag)` across 4 contiguous `u64` words in a kernel capability table, where `tag` binds the fields with a secret/domain constant and bit-permuted integrity check (or SECDED Hamming code):

```zs
const CAP_MAGIC = 0x9E3779B97F4A7C15

fn compute_cap_tag(base: u64, size: u64, perms: u64) -> (tag: u64) {
    // Mix all three words with distinct rotations/shifts so single-bit flips
    // in any field (or in `tag` itself) break equality.
    let mix_b = base ^ (base >> 17)
    let mix_s = (size << 13) ^ (size >> 7)
    let mix_p = (perms << 29) ^ perms
    return CAP_MAGIC ^ mix_b ^ mix_s ^ mix_p
}

pred ValidCapEncoding(base: u64, size: u64, perms: u64, tag: u64) {
    (perms <= 7) && (tag == (CAP_MAGIC ^ (base ^ (base >> 17)) ^ ((size << 13) ^ (size >> 7)) ^ ((perms << 29) ^ perms)))
}
```

### What Lean 4 Can Prove (`BitVec 64` Fault-Detection Theorem!)

Because `compute_cap_tag` and `ValidCapEncoding` lower directly to Lean 4 `BitVec 64` definitions, a companion `.lean` proof file can state and prove a **hardware fault-detection theorem** automatically via `bv_decide`:

1. **1-Bit Fault Detection Across All 256 Bits (`4 × 64`):**
   For *any* valid capability `(base, size, perms, tag)` satisfying `ValidCapEncoding`, and *any* single-bit error mask `err = (1 <<< k)` ($0 \le k < 64$) injected into `base`, `size`, `perms`, or `tag`:
   $$\neg \text{ValidCapEncoding}(\text{corrupted\_state})$$
   —meaning **100% of single-bit flips (e.g., flipping the write-permission bit in `perms`) are deterministically caught** before authority is exercised!
2. **Blast-Radius Containment:**
   Every kernel syscall entry (`validate_and_use_cap`) checks the runtime integrity guard `if tag != compute_cap_tag(...) { return ERR_CORRUPT_CAP }` *before* reaching `must(ValidCapEncoding(...))`, turning physical memory corruption into a clean, deterministic error return or trap rather than silent privilege escalation.

---

## 3. Two-Tier Fault Verification Loop in `zsc`

1. **Python Fault-Injection Harness (`zsc fault-sim`):**
   - Runs a `.zs` workload while systematically or randomly injecting $k$-bit flips into `mem[...]` arrays between steps.
   - Measures empirical **Fault Detection Coverage** (percentage of injected faults caught cleanly by integrity checks vs. triggering a `must` violation or silent wrong output).
   - Immediately surfaces concrete bit-flip counterexamples if an integrity hash has a blind spot (e.g., if shifting `perms << 60` truncated high bits!).
2. **Lean 4 Universal Bit-Vector Proof:**
   - Once `zsc fault-sim` shows 100% detection across random/exhaustive single-bit probes, `bv_decide` in Lean 4 seals the proof universally across all $2^{192}$ `(base, size, perms)` states!
