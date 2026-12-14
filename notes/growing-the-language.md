# Growing Zensin From Its Seed (Guy Steele + Local-Disambiguation Capture)

> **Status:** Experimental demonstration of `origin.pdf` Pages 1–3 (*"There is only Zs"* + Guy Steele's *Growing a Language* + regex/capture IDL codegen made safe by 1-token local disambiguation).

---

## 1. Why Local Disambiguation Enables Fearless Syntax Growth

On Page 2 of `origin.pdf`, a key motivation for Zensin's syntax was noted:

> *"I once did a codegen from idl that used regex search and replace with capture. What I really care about is local disambiguation for zensin."*

In C or C++, transforming source code with regexes or lightweight pattern expanders fails catastrophically because declarations aren't keyword-anchored, `{ ... }` mixes data with code, and `< ... >` collides with comparisons.

In `Zs-0`, because:
1. Every top-level construct begins with a dedicated keyword (`fn`, `pred`, `const`, `mem`, `bitfield`, `table`),
2. `{ ... }` exclusively wraps newline-delimited body entries, and
3. Type/layout specifications always follow a postfix `:`,

a syntax grower can match top-level higher-level declarations with trivial, deterministic capture patterns—**zero symbol-table lookup required**—and expand them directly into **human-readable, canonically formatted `Zs-0`**.

---

## 2. Zero Hidden IR: Expanded Output *Is* Ordinary Zensin

Unlike traditional macros that expand invisibly inside compiler memory (creating mangled proof goals when a theorem fails), a Zensin grower translates `.zsg` $\to$ `.zs` transparently:

```text
  sv39_mmu.zsg  ──(zsc grow)──►  sv39_mmu.zs (100% pure, readable Zs-0)
                                      │
           ┌──────────────────────────┼──────────────────────────┐
           ▼                          ▼                          ▼
     Lean 4 + verify-lite      Python Simulator &       Freestanding C11 &
     (Proves lens & bounds     Property Fuzzer          #![no_std] Rust
      obligations!)                                     (Zero runtime checks!)
```

Every generated helper function and predicate in `.zs` is verified by the **exact same proof pipeline** (`verify-lite`, `zsc audit`, Lean 4) as hand-written `.zs` code! If a grower itself had a bug (e.g., generating an out-of-bounds array index or a `>= 64` shift), the proving compiler rejects the expanded `.zs` output automatically.

---

## 3. Two High-Leverage Systems Abstractions Grown Into Pure `Zs-0`

### A. Hardware Bitfields (`bitfield Name { field: lo..hi }`)

Bit-manipulation bugs in page-table entries (PTEs), interrupt descriptors, and MMIO registers are notorious in C kernels.

Writing:
```zs
bitfield Sv39Pte {
    valid: 0..1
    read:  1..2
    write: 2..3
    exec:  3..4
    user:  4..5
    ppn:   10..54
}
```
1. **Compile-time disjointness check:** Verifies $0 \le \text{lo} < \text{hi} \le 64$ and that no two fields overlap in bit positions.
2. **Grows pure `Zs-0` domain predicates & verified getters/setters:**
   - `pred Sv39Pte_ppn_Fits(val: u64) { val <= 0xFFFFFFFFFFF }`
   - `fn Sv39Pte_get_ppn(word: u64) -> (val: Sv39Pte_ppn_Fits)`
   - `fn Sv39Pte_set_ppn(word: u64, val: Sv39Pte_ppn_Fits) -> (out: u64)`

### B. Strided Kernel Object Tables (`table Name[Cap] { field: Type }`)

While tuple + `#`/`@` syntax remains intentionally punted, kernel subsystems frequently store fixed tables of multi-word records (process tables, ASID tables, page descriptors).

Writing:
```zs
table AsidTable[16] {
    active: u64
    root_pt_pa: PageAligned
    asid_gen: u64
    fault_count: u64
}
```
Grows directly into contiguous `mem AsidTable_mem[64]`, row-index predicate `pred AsidTable_Row(row: u64) { row < 16 }`, typed getters/setters that enforce field predicates like `PageAligned` on write, and `#` slot-reference accessors (`fn AsidTable_ref_fault_count(row: AsidTable_Row) -> (ptr: u64#)` returning `#AsidTable_mem[(row * 4) + 3]`)—where **100% of array bounds obligations `(row * 4 + col) < 64` are discharged automatically by `zsc verify-lite`**!
