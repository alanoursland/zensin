# Philosophy & The Minimal Seed ("Only Zs")

> **Status:** Working notes distilled from `origin.pdf`. Ideas and directions under active exploration—nothing is written in stone.

## "There Is No ZsCore. There Is Only Zs."

A central pivot in the conversation is eliminating the split between a surface language (`.zs`) and a hidden compiler intermediate representation (`ZsCore`). Instead of building a large surface language that desugars into a hidden core IR, **Zensin starts as the minimal kernel language itself**.

### Why Dropping a Hidden Core IR Matters

1. **Zero Desugaring Mismatch in Proofs:**
   When a compiler desugars high-level syntax or macros into mangled lower-level IR, interactive proofs end up fighting compiler-generated names and synthetic control flow. If there is only Zs, **what you write in `.zs` maps 1-to-1 to what appears in Lean 4, C, and Python**. Every definition in `.zs` is a first-class, named definition across all targets.
2. **Guy Steele's *Growing a Language* (Forth / Lisp Discipline):**
   Rather than shipping a massive compiler front-end that "lowers" abstractions down to a secret core, you ship the minimal seed *as the language*. Higher-level abstractions—domain types, bitfield helpers, capability wrappers, and eventually compile-time syntax/metaprogramming—are grown by composing real functions, composite shapes, and meta-definitions *inside* Zs.
3. **Self-Hosted Verified Growth:**
   Once minimal Zs exists, executes via Python/C, and maps to Lean 4, future syntax growers or compile-time expanders can be **written in Zs itself** and verified in Lean using the exact same proof suite mechanism as any other Zs program.
4. **Tiny Parser Trusted Computing Base (TCB):**
   Even verified compilers like CompCert often carry tens of thousands of lines of unverified or delicate front-end parsing/elaboration logic. With a tiny minimal seed (roughly 6–8 AST node kinds), an `LL(1)` recursive-descent parser can be ~250 lines of Lean 4—small enough to prove invertibly paired with a pretty-printer (`parse (print ast) = ok ast`), removing parser ambiguity bugs from the TCB early on.

---

## The Irreducible Atoms of Minimal Zs

To be small enough to verify end-to-end quickly, yet expressive enough to implement a real capability microkernel, minimal Zs needs roughly eight foundational concepts:

1. **Values:** Fixed-width machine words (e.g., 64-bit word on RISC-V / x86-64 / ARM64) and flat composite records/tuples.
2. **Memory:** Explicit word/element-addressed load and store over contiguous memory regions or arrays (`mem[addr]`, `ptr[0]`).
3. **Bindings:** `let` bindings for introducing names and composite values.
4. **Functions & Calls:** `fn` definitions and deterministic parameter-frame calls.
5. **Control Flow:** Structured `if` / `else` and `while` (or tail recursion).
6. **Primitives:** Deterministic fixed-width word arithmetic and bitwise operations (`+`, `-`, `*`, `/`, `%`, `&`, `|`, `^`, shifts, comparisons).
7. **Hardware Boundary:** An explicit external/trap hook (`ext` / inline assembly boundary) for privileged CSRs, MMIO, and architectural traps.
8. **The Proof Gate:** `must(expr)` — the single compile-time verification anchor governing types, layouts, preconditions, postconditions, and invariants.

### What Minimal Zs Explicitly Leaves Out at the Seed Stage

- No built-in heap or garbage collector
- No built-in string type or standard-library bloat
- No classes, inheritance, trait solvers, or hidden borrow-checker passes
- No hidden `ZsCore` IR

---

## Multi-Target Roles

Every `.zs` program lowers across three primary targets with aligned semantics:

| Target | Primary Role | How `must(...)` Behaves |
| :--- | :--- | :--- |
| **Python** | Rapid prototyping, high-speed simulation, fault injection, and AI property fuzzing | Executes as a fast runtime check / trap to catch false claims and produce concrete counterexamples |
| **Lean 4** | Formal source-of-truth proof suite (`.lean` companion files) | Generates exact proof obligations; compilation refuses `sorry` or unauthorized axioms |
| **Freestanding C** | Bare-metal / QEMU microkernel execution (UB-free subset; later native ISA / Rust) | **Unlocked only after Lean verification succeeds**; `must(...)` erases to **zero CPU instructions** and justifies unboxed stack/struct layouts |
