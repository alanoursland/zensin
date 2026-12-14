# Zensin Design Notes (`origin.pdf` Distillation)

> **Nothing here is written in stone.** These documents capture the ideas, breakthroughs, design tradeoffs, and open threads from the initial `origin.pdf` design conversation so they are easy to browse, critique, and evolve.

---

## Index of Notes

1. **[Philosophy & The Minimal Seed ("Only Zs")](philosophy-and-minimal-seed.md)**
   - Why dropping a hidden `ZsCore` IR in favor of starting with the smallest possible language eliminates proof desugaring mismatches, shrinks the parser TCB, and enables Guy Steele-style *Growing a Language* in Zs itself.
   - The ~8 irreducible atoms of minimal Zs and how Python, Lean 4, and Freestanding C work together.

2. **[Syntax & Local Disambiguation](syntax-and-local-disambiguation.md)**
   - Designing a context-free, 1-token locally disambiguated grammar (avoiding C's `A * B` lexer hack, C++/Rust `< >` bracket traps, Rust struct-vs-block collisions, and Python indentation fragility).
   - Keyword-anchored declarations, newline-terminated statements, single-purpose brackets/operators, and how the `[ ... ]` vs. `( ... )` tuple discussion evolved.

3. **[Keywords, Operators & Reserved Tokens](keywords-operators-tokens.md)**
   - Consolidated lexical reference covering core minimal-seed keywords, candidate/open keywords, single-purpose delimiters, structural sigils (`#`, `@`, `:`, `->`), arithmetic/bitwise/comparison operators, reserved tokens for future growth, and explicitly avoided "anti-tokens."

4. **[Hash (`#`) and At (`@`) — References & Indirection](hash-and-at.md)**
   - The `#` ("hash" / reference) and `@` ("at" / dereference) model (`@#x == x`), prefix `#expr` (`#x`, `#foo`, `#Foo`) vs. postfix `Foo#` reference types, explicit pass-by-value vs. pass-by-reference (no silent C function decay: `curry(#foo, x)` vs. malformed `curry(foo, x)`), multi-target lowering, and **punted tuple-interaction problems**.

5. **[Tuples, Function Calls, `@` Unwrapping & Memory](tuples-calls-and-memory.md)**
   - Earlier `origin.pdf` notes on Tuple Definitions vs. Tuple Instances with `( ... )`, physical 1-tuple/scalar isomorphism, parameter frames, and `[ ... ]` contiguous memory indexing *(note: tuple interaction with `#` / `@` is currently punted—see [hash-and-at.md](hash-and-at.md))*.

6. **[`must`, Types as Predicates & Compositional Contracts](must-types-and-contracts.md)**
   - Replacing static type bureaucracy and runtime `assert` baggage with `must(...)` as the hard compile-time proof gate (zero runtime instructions in C; zero `unsafe` decay).
   - Untyped `let x` as a machine word/tuple, inline annotations and `where (...)` clauses as pure `must` shorthand, automatic precondition/postcondition ownership, flow-sensitive narrowing, and `must(false)` dead-branch proofs.

7. **[AI-Native Verification Workflow](ai-native-verification-workflow.md)**
   - How Zensin pairs human spec/code auditing with AI proof search in Lean 4, deletes the Model-to-Code drift gap, uses the Python target as a millisecond counterexample/fuzzing engine, and prevents AI specification gaming via an **Audit Surface** report.

8. **[`Zs-0`: Scalar-First Minimal Seed Specification (Experimental)](zensin-0-seed-spec.md)**
   - Concrete `LL(1)` grammar, precedence table, and static semantics for the experimental tuple-free `Zs-0` prototype (`u64`, `bool`, `mem` arrays, `#`/`@` references, `pred`, `must`, `where`).

9. **[User-Grown Predicates & The Audit Surface](predicates-and-audit-surface.md)**
   - How `pred` definitions in `.zs` unify Python runtime fuzzing, Lean 4 `BitVec 64` proof obligations, and zero-cost C erasure, plus how `zsc audit` detects AI specification gaming and vacuous preconditions.

10. **[Reintroducing Tuples Alongside `#` and `@`: Three Candidate Designs](tuple-hash-at-options.md)**
    - Side-by-side comparison of candidate designs for bringing tuples back later (postfix `p@` + `..t`, prefix `@p` with auto-deref `.` + `..t`, or growing composite views over word arrays).

11. **[Fault-Aware Operational Semantics & Corruption Detection](fault-aware-semantics.md)**
    - Expressing checksummed/redundant state in `Zs-0` to detect mid-execution $k$-bit memory faults via Python fault injection and Lean 4 bit-vector proofs.

12. **[Growing Zensin From Its Seed (`bitfield` & `table` Expander)](growing-the-language.md)**
    - Demonstrating Guy Steele's *Growing a Language* + IDL regex-capture expansion enabled by 1-token local disambiguation, expanding `.zsg` into pure, readable `Zs-0`.

13. **[VS Code Language Support & Proving-IDE Extension Plan (`vscode-zensin`)](vscode-extension-plan.md)**
    - Four-milestone vertical plan for `editors/vscode-zensin/` (VS Code, Antigravity, Cursor) and `zsc lsp --stdio` (migrating cleanly to `lake exe zsc-lsp`): authority-aware `.zs` TextMate grammar, sub-30ms diagnostics/hover/canonical formatting, bidirectional `Alt+P` `.zs` $\leftrightarrow$ `*Proofs.lean` jumping with real Lean 4 kernel CodeLens status, and a native Audit Surface sidebar TreeView—plus strict anti-sprawl guardrails.

14. **[Build Directory, Authored `proofs/`, and Quarantine Architecture Plan (`zsc build`)](build-and-proofs-architecture.md)**
    - Four-milestone architecture replacing checked-in `lean/Zensin/Generated/` (`22` files / `401` boilerplate `zs_discharge` theorems) with top-level authored `proofs/*.lean` and a gitignored, content-addressed `build/` directory (`build/manifest.json`, auto-discharging `build/lean/Gate/*Gate.lean` with `zs_discharge_or` custom overrides, `#line`-mapped C11 outputs, and automatic deletion/quarantine of unproven `.c`/`.rs` artifacts).

---

## Open Questions & Unsettled Decisions

Several sharp design choices surfaced during the conversation and remain open for experimentation:

1. **Punted: Tuple Interactions With `#` ("Hash") and `@` ("At") (See [hash-and-at.md](hash-and-at.md)):**
   - **Dereference vs. Splatting:** With `#` / `@` handling reference and dereference (`@#x == x`), `@` can no longer cleanly double as tuple-splatting (`let t = (@p1, @p2)` is ambiguous between 2 dereferenced tuples and 6 flattened fields). Decide later how tuples pack/unpack (e.g., `..t` or a rethought tuple model).
   - **Field Projection Precedence:** How field access `.` composes with `@` (`@p.perms` vs. `@n.next`—comparing postfix `p@.perms`, auto-deref `p.perms`, or explicit `(@p).perms`).
   - **Sub-Hashes & In-Place Mutation:** Interior field references (`#c.perms`) and partial-aliasing rules in Lean 4 / Python.
   - **Pointer Indexing vs. `@`:** Reconciling how raw memory/array indexing `ptr[0]` / `mem[addr]` coexists with `#x` and `@p`.
2. **Introducing Named Tuple Definitions (`type Cap = ...` vs. `let Cap = ...`):**
   - Should named tuple shapes/layouts use a dedicated keyword (`type Cap = (base: u64, size: u64, perms: u64)`) for immediate token-1 distinction from value instances, or unify under `let Cap = ...`?
3. **How Predicates / Shapes (`Bar` in `must(x: Bar)`) Are Defined in `.zs`:**
   - What does defining a user-grown predicate/layout like `ValidCap` or `PageAligned` look like inside `.zs` so both Python runtime tests/fuzzers and Lean 4 proofs see the exact same definition?
4. **Bare `let x` Semantics (Definite Assignment vs. Default Zeroing):**
   - Should reading an unassigned `let x` be rejected by a tiny compile-time definite-assignment pass (catching forgotten-branch bugs and mapping cleanly to Lean `let x := if ...`), or deterministically default-zeroed to `0`?
5. **Returning Multiple Values (`return (q, r)` vs. Named Return Slots):**
   - When a function declares `fn div_mod(a, b) -> (q, r)`, should the body return a tuple (`let res = (a / b, a % b); return res` / `return (q, r)`), or assign directly to the named return bindings `q` and `r`?
6. **Layout Inference vs. Logical Refinement in C Codegen:**
   - Locking down the exact rule for how the C backend picks unboxed stack representations (`uint64_t` vs. `struct zs_Cap`) when `let x` appears before `must(x: Cap)` or when variable names are reused.
7. **Reconciling `README.md` with the "Only Zs" Pivot:**
   - Top-level `README.md` currently describes `Zensin Core IR` and `assert`, whereas `origin.pdf` explored dropping `ZsCore` ("There is only Zs") and replacing `assert` with `must`. Decide when/if to fold these shifts back into the main `README.md`.
