# `must`, Types as Predicates & Compositional Contracts

> **Status:** Working notes distilled from `origin.pdf`. Ideas and directions under active exploration—nothing is written in stone.

## Dissolving the Boundary Between Type Checking and Verification

Traditional languages enforce `let x: Bar` via a hardcoded static type-checker pass before a program is allowed to compile, while relegating value invariants to runtime `assert(...)` checks or `unsafe` escape hatches.

Zensin collapses static types, memory layouts, preconditions, postconditions, and reachability invariants into **ordinary predicates inside a single compile-time gate: `must(...)`**.

```zs
let x
x = foo()
must(x: Bar)
```

---

## Why `must` Was Chosen Over `assert`, `require`, or `prove`

`assert` carries conflicting baggage on both sides of Zensin's audience:
- **In C / Rust / Python:** `assert(x)` means *"emit a runtime branch that crashes/panics if false—unless `-DNDEBUG` silently deletes it."*
- **In SMT / Proof tools:** `assert` often means **axiom / assume** (*"declare this true without proof"*—the exact opposite of a proof obligation!).

Alternatives evaluated during the conversation:
- `require` / `prove` two-word pairing (`require(...)` for caller obligations on entry, `prove(...)` for local obligations). Clean, though introduces two keywords.
- **`must(...)` (Preferred Single-Keyword Anchor):**
  - Zero legacy baggage across C, Python, Rust, and Lean 4.
  - Carries **RFC-2119** specification gravity (`MUST`) matching Zensin's ethos of trust and authority.
  - Visual 4-letter, 1-syllable rhythm alongside `let` and `fn`, 100% locally disambiguated on token 1.

---

## `must(...)` as the Hard Compilation Gate

Refusing to produce a release/C binary unless every `must(...)` has a machine-checked Lean 4 proof enforces two properties across the entire ecosystem:

1. **Zero Runtime Overhead, Forever:**
   No `must(...)` ever emits a machine instruction in freestanding C. Either Lean 4 proves the obligation holds across every reachable state (and C erases it completely), or **no binary is produced**.
2. **No `unsafe` Decay:**
   - A `.zs` program with **zero `must` statements** compiles with zero proof burden—ideal for sketching raw algorithms or running quick Python experiments.
   - The moment `must(x: ValidCap)` appears in `src/cap.zs`, readers know with 100% mathematical certainty (without even opening `proofs/`) that if the binary compiled, `x: ValidCap` holds at that exact program point—no `sorry`, no `@trusted`, no `unsafe`.

### Compiler Verification Pipeline for `must`

1. **Obligation Extraction:** Every `must(...)` gets a deterministic identifier (or optional label).
2. **Theorem Generation:** The compiler emits expected theorem signatures into `build/lean/Foo.lean`.
3. **Lean 4 Kernel Check:** The compiler invokes Lean 4's kernel on `proofs/FooProofs.lean`, verifying that every obligation is inhabited and depends on **no `sorry` and no unauthorized axioms** (`#print axioms`).
4. **Backend Unlocking:** Only after the Lean kernel returns green does the compiler emit freestanding C / native code, using proven `must(x: Bar)` facts to drive unboxed layouts and omit runtime checks.

---

## Untyped Variables (`let x`) & Progressive Hardening

Declarations scale smoothly from zero ceremony to full mathematical contracts using the same `let` keyword:

- `let x` — declares an untyped variable `x`.
- `let x = 0` — declares and initializes `x`.
- `let m = (alphabet, states, deltas, accept)` — declares a structured tuple.
- `let x: Bar = foo()` — pure syntactic sugar for:
  ```zs
  let x = foo()
  must(x: Bar)
  ```

### Physical Representation of Untyped `let x`

- **Freestanding C (BCPL / B / Forth spirit):** An untyped scalar defaults to **one machine word** (e.g., 64-bit `uint64_t`), and `let m = (a, b, c, d)` defaults to a flat 4-word unboxed C struct—zero heap boxing or dynamic type tags.
- **Python & Lean 4:** Masked fixed-width integers/tuples in Python; `BitVec 64` (or nested product types) in Lean 4.

### Open Detail on Bare `let x`: Definite Assignment vs. Zero-Initialization

To prevent C's uninitialized stack-garbage UB and align Python/Lean/C semantics, bare `let x` needs one of two deterministic rules:
1. **Definite-Assignment Rule:** Every control-flow path must assign `x` before its first read (e.g., initializing `x` in both `if` and `else` branches). Translates cleanly to `let x := if cond then a else b` in Lean without dummy values and catches forgotten-branch bugs early.
2. **Deterministic Zero-Initialization:** `let x` starts as `0` until assigned. Simpler rule, though can mask a forgotten branch initialization.

---

## Inline Signatures & `where` Clauses as Pure `must` Shorthand

Rich function headers add **zero new semantic concepts**—they map 1-to-1 onto `must(...)` obligations while keeping the full contract visible on the 1-line header ("Caller Audit Surface"):

```zs
fn alloc_page(align: u64) -> (addr: u64)
where (
    align > 0,
    (align & (align - 1)) == 0,   // Mentions only inputs -> Caller precondition!
    (addr & (align - 1)) == 0     // Mentions `addr`      -> Callee postcondition!
) {
    ...
}
```

### Automatic Ownership Rule (Preconditions vs. Postconditions)

A single keyword (`must` / `where`) cleanly separates modular function boundaries by tracking **variable ownership**:
- **Preconditions (Caller Owes Proof):** Any `must` on unmodified input parameters at entry (or `where` clauses mentioning only parameters) shifts upward as a mandatory `must` obligation at every call site, while becoming a hypothesis `(h : ...)` inside the callee's Lean proof.
- **Postconditions (Callee Owes Proof):** Any `must` depending on local computation or mentioning named return bindings (`addr`) must be proven by the function's own Lean proof suite—and once proven, becomes a reusable lemma (`@[zensin_spec]`) that automatically discharges callers' `let p: PageAligned = alloc_page(4096)` obligations!

---

## Special Superpowers That Fall Out for Free

1. **Flow-Sensitive "Type State" Without Newtypes or Borrow-Checker Fights:**
   Properties accrue naturally along control-flow paths:
   ```zs
   let addr = alloc_frame()
   must(addr: Word)

   if (addr != 0) & ((addr & 0xFFF) == 0) {
       must(addr: ValidPageFrame)   // Provable right here from the `if` guard!
       map_page(addr)
   }
   ```
2. **Retroactive / Duck-Typed Proof Satisfaction:**
   If `align_up(raw)` wasn't annotated `-> PageAligned`, `let x: PageAligned = align_up(raw)` still compiles as soon as the Lean proof suite proves `PageAligned (align_up raw)`—no need to rewrite `align_up` or wrap/unwrap newtypes.
3. **Zero-Cost Dead-Branch Proofs (`must(false)`):**
   Writing `must(false)` inside an impossible `else` or default branch forces Lean 4 to prove no state can ever reach that branch—allowing the C backend to omit the branch completely with zero panic strings and zero `unsafe { unreachable_unchecked() }`.

---

## Subtle Compiler Detail: Physical Layout vs. Logical Refinement

In `must(x: Bar)`, `Bar` can carry two layers of information for the C backend:
1. **Physical Representation:** How many words/bits to allocate on the C stack (e.g., 1 machine word vs. a 3-word `(base, size, perms)` struct).
2. **Logical Invariant:** What mathematical property holds over those bits (e.g., non-null, 4KB-aligned, valid capability bitmask).

Because `let x` can appear lines before `must(x: Bar)`, the C backend determines `x`'s physical C declaration from either the initializer's shape or proven `must(x: Bar)` facts in scope (using SSA renaming `x_0`, `x_1` if `x` is ever rebound to different shapes across its lifetime).
