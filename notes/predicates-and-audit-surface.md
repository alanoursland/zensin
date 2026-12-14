# User-Grown Predicates & The Audit Surface

> **Status:** Exploratory design notes resolving Open Question #3 (*how predicates like `Bar` in `must(x: Bar)` are defined in `.zs`*) and detailing the **Audit Surface** safeguard against AI specification gaming.

---

## 1. How Predicates (`x: Bar`) Are Defined in `.zs`

In `origin.pdf`, writing `let x: PageAligned = alloc_page(4096)` desugars directly to:

```zs
let x = alloc_page(4096)
must(x: PageAligned)
```

That raises a practical question: **Where does `PageAligned` come from so Python fuzzers, Lean 4 proofs, and human readers all share one definition?**

### The "Only Zs" Answer: Predicates Are Pure Boolean Zs Definitions

Aside from primitive machine representation shapes (`u64`, `bool`, `u64#`), every refinement type or domain invariant in `Zs-0` can be defined right inside `.zs` using `pred`:

```zs
pred NonZero(x: u64) {
    x != 0
}

pred PowerOfTwo(x: u64) {
    (x != 0) && ((x & (x - 1)) == 0)
}

pred PageAligned(addr: u64) {
    (addr != 0) && ((addr & 0xFFF) == 0)
}
```

### Multi-Parameter Relational Predicates

Sometimes a property relates a value to contextual bounds (e.g., capability attenuation or valid slot indices). Allowing extra arguments on a predicate makes `x: InRange(lo, hi)` effortless:

```zs
pred InBounds(offset: u64, size: u64, limit: u64) {
    (offset <= limit) && (size <= (limit - offset))
}

// Inside code or `where`:
// `must(offset: InBounds(size, parent_size))` -> `must(InBounds(offset, size, parent_size))`
```

### Why Defining `pred` in `.zs` Works Across All Three Backends

| Backend | Lowering of `pred PageAligned(addr: u64)` | Lowering of `must(p: PageAligned)` |
| :--- | :--- | :--- |
| **Python** | `def PageAligned(addr: int) -> bool:` | `if not PageAligned(p): raise ZsMustFailure(...)` (runs live during unit tests & fuzzing!) |
| **Lean 4** | `def PageAligned (addr : BitVec 64) : Bool := ...` | Proof obligation `PageAligned p = true` (discharged automatically by `bv_decide` or user lemmas!) |
| **Freestanding C** | **Erased completely** (pure specification construct) | **0 instructions** (unlocked only after Lean proves the obligation) |

Notice what this achieves:
- **Zero drift** between runtime fuzzing contracts and formal Lean definitions.
- **Zero runtime bloat** in freestanding C—even if a module defines 50 rich predicates, not a single byte of predicate code appears in the final kernel `.text` section.
- **Pure Guy Steele growth:** users grow their own type system (`PageAligned`, `ValidPTE`, `CanonicalVirtAddr`, `ValidCapPerms`) as ordinary `.zs` definitions.

---

## 2. The "Audit Surface" Report (Defeating AI Specification Gaming)

When an AI agent writes or edits both `.zs` implementation files and `.lean` proof files, a classic failure mode is **specification gaming**:
- Adding an impossible entry precondition (`where (x < 0)` on unsigned `u64`, or `must(false)` at the top of a function) so every internal theorem holds vacuously (`False → anything`).
- Weakening a postcondition predicate (`pred PageAligned(a) { true }`) so a broken allocator passes verification.
- Introducing an unverified `ext` call or leaving `sorry` / custom `axiom` declarations in `proofs/`.

### What `zsc audit` Extracts and Flags

An **Audit Surface** pass over a `.zs` codebase prints a compact, human-scannable digest (designed to be reviewed in under 30 seconds):

1. **Predicate Definitions (`pred`):**
   Prints every `pred` body verbatim so a human reviewer can verify `PageAligned` actually checks `(addr != 0) && ((addr & 0xFFF) == 0)` rather than `true`.
2. **External / Hardware Trust Boundaries (`ext` & `mem`):**
   Lists every `ext fn` signature (privileged CSRs, MMIO, assembly stubs) and shared global `mem` array.
3. **Indirect Control-Flow Sites (`@fn_ref(...)`):**
   Lists every dynamic dispatch call site (`file:line`) in the module.
4. **Function Contract Summary (Preconditions → Postconditions):**
   For each `fn`, prints:
   - **Assumed from Caller (Preconditions)**
   - **Guaranteed to Caller (Postconditions)**
   - **Internal & UB-Safety Proof Obligations Count** (division-by-zero, shift `< 64`, array bounds, mid-function `must`, dead-branch `must(false)`)
5. **Automated Vacuity & Smell Warnings:**
   - Flags any function whose entry precondition is syntactic `false` or trivially contradictory (via quick random/boundary satisfiability probing in Python!).
   - Flags any `pred` that evaluates to constant `true` or constant `false` across all probe inputs!
   - Flags any `sorry`, `admit`, or custom `axiom` in companion `.lean` proof files.
