# Overnight Autonomous Engineering Log & Roadmap

> **Session Goal:** Self-directed overnight exploration, compiler prototyping, multi-target differential verification, microkernel crucible modules, and Lean 4 formalization while keeping everything modular and exploratory (*"nothing is written in stone"*).

---

## Completed Waves

### Wave 1 — `Zs-0` Design Specs, Proving Compiler Prototype, Lean 4 Package & GCC Differential Suite
- **Design Notes Added (`notes/`):**
  - `zensin-0-seed-spec.md` — Concrete `LL(1)` grammar, precedence table, and static semantics for a tuple-free scalar + memory + `#`/`@` + `must` seed (`Zs-0`), honoring the decision to punt tuples while testing the rest of Zensin end-to-end.
  - `predicates-and-audit-surface.md` — First-class `pred` boolean predicates in `.zs` (shared across Python fuzzing, Lean 4 `BitVec 64` obligations, and zero-overhead C erasure) plus the `zsc audit` anti-specification-gaming design.
  - `tuple-hash-at-options.md` — Structured comparison of 3 candidate ways to reintroduce tuples alongside `#` and `@` later (postfix `p@` + `..t`, prefix `@p` with auto-deref `.` + `..t`, or growing composite views over word arrays).
  - `fault-aware-semantics.md` — Modeling single-event-upset (SEU) / Rowhammer bit-flip detection in `.zs` and Lean 4.
  - Discovered and documented a subtle local-disambiguation point with prefix `@` on indirect calls: `@f(x)` is visually ambiguous without a symbol table between `@(f(x))` and `(@f)(x)`, so `Zs-0` enforces `(@f)(x)` with a tailored diagnostic (another concrete comparison point alongside postfix `f@(x)` vs `f(x)@`).
- **Working `zsc` Proving Compiler (`zsc/`):**
  - `lexer.py`, `parser.py`, `printer.py` — Zero-symbol-table `LL(1)` / Pratt parser and invertible pretty-printer (`parse(print(ast)) == ast`).
  - `sema.py` — Definite-assignment analysis, `#`/`@` safety (bans bare function decay `curry(foo, x)`, bans `#` on anonymous rvalues `#(a + b)`), path-sensitive `if`/`else` assumption tracking, and automatic Caller Precondition vs. Callee Postcondition + UB-safety (`UB_DIV`, `UB_SHIFT`, `UB_BOUNDS`) obligation extraction.
  - `codegen_py.py`, `codegen_c.py`, `codegen_lean.py` — Deterministic 64-bit Python simulator, UB-free Freestanding C11 emitter (zero instructions for `pred` and `must`; `__builtin_unreachable()` for `must(false)`), and Lean 4 `BitVec 64` model & proof-gate generator.
  - `fuzzer.py`, `audit.py`, `cli.py` — Predicate-guided property fuzzer, exhaustive 1-bit hardware fault-injection simulator, Audit Surface CLI (`check`, `print`, `audit`, `fuzz`, `emit-py`, `emit-c`, `emit-lean`), and proof-gate lock (`emit-c` refuses to emit C unless `--proofs` passes without `sorry`/`axiom`, or `--unverified` is explicitly requested).
- **Microkernel Crucible Examples (`examples/`) & Lean 4 Formalization (`lean/`):**
  - `page_align.zs`, `frame_allocator.zs`, `capability_vault.zs`, `trap_dispatch.zs`, `cve_wraparound_demo.zs`.
  - `lean/Zensin/CoreSemantics.lean`, `lean/Zensin/FaultResilience.lean`, and generated Lean 4 modules + companion proof suites.
- **Verification Status:** `21 / 21` automated unit & GCC (`-std=c11 -Wall -Wextra -Werror -pedantic -O2`) native differential tests passing (`100%` of 256 single-bit hardware corruptions detected cleanly in `capability_vault.zs`).

### Wave 2 — Verified-Style `#![no_std]` Zero-Panic Rust Backend & Three-Way Native Differential Suite
- **`zsc/codegen_rust.py` + `py -m zsc emit-rs [--ffi-c]`:**
  - Lowers `Zs-0` to `#![no_std]` Rust with bit-exact 64-bit modular arithmetic (`.wrapping_add` / `.wrapping_sub` / `.wrapping_mul` / `.wrapping_neg`), `&raw mut` / `&raw const` pointer projection (avoiding Rust 2024 `static_mut_refs` UB), and complete erasure of `pred` and `must(...)` (`must(false)` lowers to diverging `core::hint::unreachable_unchecked()`).
  - **Zero-Panic Bare-Metal Object Insight:** Linking `#![no_std]` `.o` files directly into freestanding C without `libcore` immediately exposed hidden `core::panicking::panic_bounds_check` symbols emitted by Rust slice indexing `&raw mut arr[idx]`. Replacing proven-in-bounds array indexing with pointer offset `.add(idx)` and guarded `zs_div64`/`zs_mod64` eliminated **100% of `core::panicking` references** from the emitted `.o` machine code!
  - Enforces the exact same Lean Proof Compilation Gate (`--proofs` required unless `--unverified`) as `emit-c`.
- **Three-Way Native Differential & C-FFI Interop Tests (`tests/test_rust_differential_rustc.py`):**
  - Verifies standalone `rustc --edition=2021 --crate-type=rlib -D warnings -O` `#![no_std]` compilation on all modules.
  - Compiles bare-metal `#![no_std]` COFF `.o` object files (`rustc --emit=obj -C panic=abort -D warnings -O`), links them across the C FFI boundary via `gcc -O2`, and verifies bit-for-bit execution equivalence against Python and Freestanding C (`23 / 23` tests passing).

### Wave 3 — Integrated Capability-Mediated Microkernel IPC & Scheduler Subsystem
- **`examples/microkernel_ipc.zs` + `lean/Zensin/Generated/MicrokernelIpc*.lean`:**
  - Models seL4-style badged synchronous rendezvous IPC endpoints (`endpoints[16]`), partitioned Thread Control Blocks (`tcb_table[32]`), badged endpoint capabilities (`ep_caps[64]`), monotonic capability derivation, unforgeable 32-bit sender badges (preventing re-derivation badge forgery), and a deterministic round-robin ready-thread scheduler (`schedule_next_ready`).
  - Extracts 83 machine-checkable proof obligations (`UB_BOUNDS`, `UB_SHIFT`, `UB_DIV`, `LOOP_INV_INIT`, `RETURN_POSTCOND`, `INTERNAL_MUST`).
- **`tests/test_microkernel_ipc.py`:**
  - Verifies cross-thread capability theft denial, missing-right denial, unforgeable badge preservation (`0xCAFE` preserved when client attempts to forge `0xBEEF`), scheduler skipping blocked threads, and synchronous payload+badge wake-up delivery across **Python**, **Freestanding C11 (`gcc -Werror -O2`)**, and **Bare-Metal `#![no_std]` Rust (`rustc --emit=obj -C panic=abort`)**.
  - Exhaustively injects **512 single-bit hardware faults** (256 bits across active endpoint capability words + 256 bits across active kernel endpoint words), verifying **512 / 512 (100.0%)** deterministic `IPC_ERR_CORRUPT` (`0xDEAD`) blast-radius containment with zero silent privilege or badge escalations (`25 / 25` tests passing).

### Wave 4 — 64-Bit Counterexample Shrinking & Built-In Algebraic / Finite-Domain Obligation Verifier (`verify-lite`)
- **Minimal Counterexample Shrinking (`zsc/fuzzer.py`):**
  - Added coordinate + wraparound-pair 64-bit shrinking so `zsc fuzz examples/cve_wraparound_demo.zs` automatically shrinks random 64-bit wraparound exploits down to the minimal Hamming-weight witness: `check_slice_buggy(0x8000000000000000, 0x8000000000000000, 0)` (`2^63 + 2^63 == 0 <= 0`).
- **Fast Obligation Verifier (`zsc/verify_lite.py` + `py -m zsc verify-lite`):**
  - Evaluates and proves extracted `ProofObligation`s directly via constant folding, hypothesis matching, non-wrapping 64-bit interval arithmetic `[lo, hi]`, bitwise algebraic laws (`(a & b) <= a`, `((x | m) & m) != 0`, `((x & ~m) & m) == 0`), propositional `Or.elim` branch case-splitting, and exhaustive finite-domain model checking ($\le 4,096$ states).
  - Automatically discharges **148 / 178 (83.1%)** of all microkernel proof obligations across `page_align.zs` (11/16), `frame_allocator.zs` (35/41), `capability_vault.zs` (30/32), `trap_dispatch.zs` (5/6), and `microkernel_ipc.zs` (67/83) locally in milliseconds, with **0 falsified obligations**—and catches missing loop invariants that would render a Lean 4 obligation unprovable (`29 / 29` tests passing).

### Wave 5 — Csmith-Style Random-AST Invertibility & Three-Way Differential Compiler Fuzzing
- **`zsc/ast_fuzzer.py` + `tests/test_random_ast_fuzzing.py`:**
  - **Invertibility Stress Test:** Generates **300 random programs (900 deeply nested functions)** across all unary/binary precedence levels, verifying `parse(print_program(ast)) == ast` with **0 precedence or associativity mismatches**.
  - **Three-Way Csmith Differential Fuzzing (`500` sequential stateful calls across `25` interconnected random functions):**
    Uncovered and fixed **three real compiler bugs**:
    1. *Erased-`must` Unused-Variable Traps:* Local variables only referenced inside erased `must(...)` gates triggered `gcc -Werror=unused-variable` and `rustc -D unused-variables`; fixed via `ZS_UNUSED` and Rust lint allowances.
    2. *Short-Circuit Path Assumptions:* Updated `sema.py` so `(b != 0) && ((a / b) > 5)` and `(b == 0) || ((a / b) > 5)` propagate short-circuit truth assumptions into RHS UB-safety obligations.
    3. *C11 Unspecified Subexpression Evaluation Order (CompCert `SimplExpr` Discovery!):* In `@p_acc = (@fp)(scratch_mem[11], @p_acc) ^ (@p_acc * scratch_mem[8])`, `gcc -O2` loaded `scratch_mem[8]` *before* invoking stateful `(*fp)(...)`, diverging from Python and Rust's left-to-right semantics! Added CompCert-style ANF call sequencing (`_emit_seq_expr`) to `zsc/codegen_c.py`—achieving **100% bit-for-bit agreement across all 500 calls and all 16 final memory words across Python, GCC `-O2`, and `rustc #![no_std] -O`** (`32 / 32` tests passing).

### Wave 6 — Guy Steele / IDL-Capture "Growing a Language" Source-to-Source Expander (`bitfield` & `table`)
- **`notes/growing-the-language.md` + `zsc/grow.py` (`py -m zsc grow`):**
  - Demonstrates the regex/capture IDL insight from `origin.pdf` Page 2: because Zensin declarations are keyword-anchored and 1-token locally disambiguated, higher-level systems constructs (`bitfield Name { ... }` and strided `table Name[Cap] { ... }`) expand deterministically without a symbol table into **100% pure, canonically formatted `Zs-0`** (zero hidden IR).
  - Enforces non-overlapping bit ranges ($0 \le \text{lo} < \text{hi} \le 64$) and preserves refinement encapsulation on `table` columns (exposing `#` mutable cell pointers only on unconstrained `u64` columns so refined columns like `PageAligned4K` cannot be bypassed via raw pointers).
- **`examples/sv39_mmu_grown.zsg` -> `examples/sv39_mmu_grown.zs` + `tests/test_language_grower.py`:**
  - Models RISC-V Sv39 `satp` CSR bitfields, Sv39 leaf PTE bitfields, and a 16-entry ASID process table, growing into 14 predicates and 37 pure `Zs-0` functions with **65 / 65 (100.0%)** proof obligations discharged algebraically by `zsc verify-lite` and verified bit-for-bit across Python, GCC C11, and `#![no_std]` Rust (`35 / 35` tests passing).

### Wave 7 — Self-Hosting Seed Milestone: Verified Zs-0 Tokenizer Written in Zs-0 Itself
- **`examples/self_lexer.zs` + `lean/Zensin/Generated/SelfLexer*.lean`:**
  - Implements a real Zs-0 lexical tokenizer in 100% pure `Zs-0` over `mem src_buf[256]`, `mem tok_kinds[256]`, and `mem tok_vals[256]`—recognizing all 12 core keywords via injective 64-bit packed-ASCII word matching (`<= 8` bytes, zero collision possibility), two-character operators (`->`, `==`, `!=`, `<=`, `>=`, `<<`, `>>`, `&&`, `||`), `#` and `@`, decimal and `0x` hex integer literals with `_` separators, `//` comments, and `(...)`/`[...]` paren-depth newline suppression.
  - `zsc verify-lite` immediately caught a subtle Hoare-logic SSA gap on `i = i + 2` before nested comment/hex `while` loops (providing concrete counterexample `{src_len=0, i=1, ch=0}`); refining to `let after_slashes = i + 2; must(after_slashes <= src_len); i = after_slashes` eliminated the gap cleanly (`30 / 36` obligations proven algebraically, `0` falsified).
- **`tests/test_self_hosted_lexer.py`:**
  - Verifies that `self_lexer.zs` produces the **exact 1-to-1 token stream** of the host Python compiler's `zsc.lexer.tokenize` across Python, Freestanding C11 (`gcc -O2 -Werror`), and Bare-Metal `#![no_std]` Rust (`rustc --emit=obj -O`) (`36 / 36` tests passing).

### Wave 8 — Freestanding RISC-V 64 Bare-Metal Integration, `ext fn` Contracts & Automatic Postcondition Reuse
- **Compositional Postcondition Reuse & `ext fn` Auditing (`zsc/sema.py`, `zsc/audit.py`, `zsc/parser.py`, `zsc/verify_lite.py`):**
  - Added automatic call-site postcondition propagation on `let x = callee(args)` so proven postconditions and `ext fn` hardware axioms flow directly into caller proof assumptions (`origin.pdf` p. 11 automatic proof reuse).
  - Fixed a parser newline-lookahead bug on `ext fn` declarations without `where` clauses.
  - Added modular power-of-two alignment preservation (`((a + b) & mask) == 0` when `(a & mask) == 0 && (b & mask) == 0`) to `zsc/verify_lite.py`.
  - Enhanced `zsc audit` to display `Requires from Zs` and `Hardware Axiom` lines on every `ext fn` trust boundary.
- **RISC-V 64 Supervisor Trap Kernel & Bare-Metal Package (`examples/riscv_trap_kernel.zs`, `baremetal/riscv64/`):**
  - Built `riscv_trap_kernel.zs` (16 / 16 proof obligations discharged 100% algebraically by `verify-lite`), `baremetal/riscv64/entry.S` (~90 lines of `rv64` assembly `_start`, `s_trap_entry`, and CSR/UART `hw_*` stubs), `baremetal/riscv64/kernel.ld`, and `baremetal/riscv64/README.md`.
- **`tests/test_riscv_ext_boundary.py`:**
  - Verifies 3-way hardware-in-the-loop CSR (`stvec`, `satp`, `scause`, `sepc`, `sfence.vma`) + NS16550A UART (`"ZS0\n.!"`) equivalence across Python (`register_ext`), GCC Freestanding C11, and `rustc` Bare-Metal `#![no_std]`, plus runtime hardware-axiom violation detection in Python (`39 / 39` tests passing).

---

## Upcoming Planned Waves (Next 30-Minute Wakeups)

- **Wave 9 — Multi-Bit Fault-Injection (`k=2, 3` Burst Faults) & SECDED Hamming-64 Error-Correcting Capability Study (`examples/hamming_ecc_cap.zs`):**
  - Push fault-aware semantics even further: implement a genuine **SECDED (Single-Error Correcting, Double-Error Detecting)** capability encoder/decoder in pure `Zs-0`, proving 100% single-bit **automatic self-healing recovery** AND 100% arbitrary double-bit corruption detection!
- **Wave 10+ — Interactive HTML Architecture & Audit Explorer (`docs/zensin_explorer.html`), Developer Quickstart Guide & Extended Multi-Seed Soak Fuzzing:**
  - Build a rich standalone visual explorer + top-level developer quickstart (`zsc/README.md`) and run multi-seed compiler soak campaigns.
