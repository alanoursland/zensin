# Zensin

**Provable Trust. Uncompromised Authority.**

Zensin is a systems programming language built around a **proving compiler**. It is designed from first principles to bridge the chasm between readable, low-ceremony systems code and mathematically verified software—starting with one of the hardest targets in computing: a **provably secure microkernel operating system**.

---

## The Core Philosophy

### 1. Proofs Belong in a Proof Suite, Not Tangled in Source Code
Historically, formal verification languages have forced developers to clutter operational code with inline proof annotations, ghost variables, loop invariants, and solver hints until 70% of a file is verification scaffolding. At the same time, automated SMT-backed compilers routinely suffer from brittle, non-deterministic solver timeouts.

Zensin separates **program logic** from **program verification** the exact same way modern engineering separates production code from a **test suite**:
- **Zensin Source (`.zs`):** Clean, direct, readable systems code using `must(...)` as the sole compile-time proof gate (zero runtime overhead once proven; zero inline ghost-variable clutter).
- **Lean 4 Proof Suite (`proofs/*.lean`):** Routine bit-vector and bounds obligations discharge automatically through Lean 4's kernel (`bv_decide`), while companion `proofs/*.lean` suites hold human- and AI-authored domain invariants and system-wide security theorems.

### 2. Type Systems Are Proof Systems
Mainstream languages rely on increasingly complex static type systems (borrow checkers, lifetime annotations, trait bounds, phantom types) because their compilers *lack* a real theorem prover. Those type systems act as rigid, weakened, mandatory inline proof engines—and still fail right when systems code gets hard (forcing `unsafe` blocks at the exact security boundaries of an OS kernel, allocator, or page-table walker).

Because Zensin is backed by the full expressive power of **Lean 4**, static types inside Zensin are **optional** predicate refinements (`pred`).
- Types serve as convenient syntactic sugar for `must(...)` proof obligations and physical data layout—never as a bureaucratic wall blocking valid low-level architectures.
- You can prototype rapidly with minimal annotations, then progressively harden modules with strong domain predicates and Lean theorems as the architecture stabilizes.

### 3. North-Star Compiler Architecture: Verified Multi-Target Lowering
Our target architecture eliminates unverified translation gaps by hosting Zensin's authoritative IR, VC generator, and backend lowering passes directly inside **Lean 4**:

```text
                      ┌───────────────────┐
                      │   Zensin Source   │
                      └─────────┬─────────┘
                                │
                                ▼
                 ┌─────────────────────────────┐
                 │  Zensin Core IR (in Lean 4) │◄─── Companion Lean 4 Proof Suite
                 └──────────────┬──────────────┘     (Proves `must` Gates & Security Invariants)
                                │
          ┌─────────────────────┼─────────────────────┬─────────────────────┐
          │ (Target: Verified)  │ (Target: Verified)  │ (Target: Verified)  │ (Future)
          ▼                     ▼                     ▼                     ▼
 ┌─────────────────┐   ┌─────────────────┐   ┌─────────────────┐   ┌─────────────────┐
 │     Python      │   │  Freestanding C │   │   #![no_std]    │   │   Native ISA    │
 │  (Simulation &  │   │  (Bare-Metal &  │   │      Rust       │   │ (RISC-V / ARM64 │
 │  Fault Fuzzing) │   │   Microkernel)  │   │ (Safe Interop)  │   │    / x86-64)    │
 └─────────────────┘   └─────────────────┘   └─────────────────┘   └─────────────────┘
```

- **Lean 4:** Exposes the complete deterministic state-transition semantics of the program so proof suites verify functional correctness, UB freedom, and authority confinement.
- **Python:** High-speed deterministic 64-bit simulator, counterexample shrinker, and hardware fault-injection harness before touching bare metal.
- **C (Freestanding, UB-Free Subset):** Strict, deterministic subset of freestanding C11 where every array index, shift, division, and `must(...)` contract is justified by proof before code emission is unlocked.
- **Rust (`#![no_std]`):** Zero-panic (`nm -u` verified) bare-metal interop preserving proven invariants across FFI boundaries.
- **Native Machine Code (Long-Term):** Direct verified lowering to bare-metal ISAs (starting with `rv64`), removing external C/Rust compilers from the Trusted Computing Base (TCB).

---

## Current Status & Trusted Computing Base (TCB) Transparency

> **Early Research Preview — Expert Critique & Design Feedback Welcome.**  
> To keep formal-methods guarantees 100% honest, the table below separates what is **already mechanized and checked inside the Lean 4 (`v4.36.0`) kernel today** from what still runs in the **unverified Python bootstrap prototype (`zsc/`)**.

| Layer | Current Status | Inside TCB Today? | Details |
| :--- | :--- | :---: | :--- |
| **Multi-Module Core IR, `MemRef` Lenses, WP VCGen & C11 Lowering** (`lean/Zensin/{AST,CLowering,CoreSemantics,VCGen,CompileC}.lean`) | **Mechanized in Lean 4 (`0` `sorry`)** | **Yes (Verified)** | Multi-module `ModuleIR` & `ModuleIR.link` (`const`, `mem`, `pred`, `ext fn`, direct & `#fn`/`@fp` indirect calls, `#local`/`#mem[i]` `MemRef` lenses, stack-frame lifetime & isolation laws, CompCert-style ANF left-to-right call sequencing), `vc_soundness`, `compositional_module_verified`, `extConforms_link`, `compileStmt_simulation`, `verified_c_compilation_sound`, and `compositional_c_compilation_sound` proven in core Lean 4. |
| **Lean-Hosted `.zs` Parser, `import` Graph Loader, Gate Driver & `lake exe zensin` CLI** (`lean/Zensin/{Parser,Sema,EmitLean,Main}.lean`) | **Hosted in Lean 4 (`lean_exe «zensin»`)** | **Yes (Lean 4 TCB)** | Lean 4 itself tokenizes & parses `.zs` (including multi-file `import` DAGs with cycle/collision checks), checks types, acyclic `pred` DAGs & definite assignment, extracts obligations, generates compositional `build/lean/Gen/*.lean` + `Gate/*Gate.lean`, runs the Lean 4 kernel + `Zensin.AxiomAudit`, and emits `build/c/*.c` (with per-file `#line` DWARF maps) via `Zensin.CompileC.emitVerifiedC11`. |
| **Proof-Gate Tactic & Transitive LRAT Axiom Auditor** (`lean/Zensin/{Tactics,AxiomAudit}.lean`) | **Mechanized in Lean 4** | **Yes (Kernel-Checked)** | `zs_abstract_mem` / `zs_discharge_or` produce kernel-checked proof terms; `AxiomAudit.lean` walks `Lean.collectAxioms` transitively across every loaded non-stdlib module and **independently re-executes `Std.Tactic.BVDecide.Reflect.verifyBVExpr`** to reject `sorryAx`, `unsafe`, or forged metaprogram axioms. |
| **19 Freestanding `.zs` Modules & 12 Authored Proof Suites** (`examples/`, `proofs/`, `editors/vscode-zensin/lsp_*.zs`) | **546 / 546 Obligations + 76 Authored Theorems Kernel-Verified** | **Yes (Lean 4 Kernel Gate)** | Includes [sealed IPC dispatch after a capability fault](proofs/Rv64Kernel.lean), byte-slice isolation and short transfers (`examples/byte_io.zs`, `proofs/ByteIo.lean`), composed 5-subsystem RISC-V microkernel integration with transactional OOM rollback, SEU containment & end-to-end badged syscall-IPC rendezvous (`examples/microkernel_boot.zs`, `proofs/MicrokernelBoot.lean`), SV39 MMU `satp`/PTE bitfield orthogonality & ASID spatial isolation (`proofs/Sv39MmuGrown.lean`), RISC-V S-mode hardware `ext fn` trap containment (`proofs/RiscvTrapKernel.lean`), frame-allocator non-interference & roundtrip restoration (`proofs/FrameAllocator.lean`), capability slot isolation & 1-bit SEU trapping (`proofs/CapabilityVault.lean`), indirect `#fn` syscall dispatch (`proofs/TrapDispatch.lean`), microkernel IPC badge non-forgery & rendezvous (`proofs/MicrokernelIpc.lean`), universal 64-bit Hamming(64,57) SECDED 1-bit healing & $\binom{64}{2}=2,016$-pair double-bit fault trapping (`proofs/SecdedEcc.lean`), triple-branch-skip CFI bijection (`proofs/CfiGlitchGuard.lean`), and the [compiled language server's buffer and termination proofs](proofs/LspServer.lean). |
| **Differential Fuzzing, Fault-Injection & Auxiliary Targets** (`zsc/*.py`) | **Retired From C11/Lean TCB** | **Outside TCB** | Demoted outside the C11/Lean compilation TCB to serve as the 4-way Csmith differential oracle (`Lean C11 == Python == Bootstrap C11 == rustc #![no_std]`), 64-bit counterexample shrinker, SEU/CFI hardware fault-injection harness, and `.zsg` macro expander. |
| **Two-Speed Proving IDE & LSP** (`zsc/lsp.py`, `editors/vscode-zensin/`) | **Working VS Code Extension** | **Outside TCB** | `< 30 ms` diagnostics, obligation hovers, `< 50 ms` 64-bit counterexample shrinking, `Alt+P` `.zs` $\leftrightarrow$ `proofs/*.lean` jumping, Audit Surface anti-spec-gaming sidebar, and `lake exe zensin` kernel verification gate. |

### Quickstart (Reproduce All Proofs & Differential Tests)
Requires Lean 4 (`elan` / `leanprover/lean4:v4.36.0`) for `lake exe zensin`, plus Python `3.9+` (zero `pip` dependencies; `gcc` and `rustc` optional for native `.o` & Csmith differential tests):

```powershell
lake exe zensin build examples/frame_allocator.zs
python -m zsc build
python -m unittest discover -s tests -v
```

### Run the self-hosted language server

Build both targets from the same Lean-emitted C11 with Python 3.9+, the pinned Lean toolchain and GCC or Clang. The [stdio integration tests](tests/test_compiled_lsp.py) also require Node.js with WASI Preview 1 support.

```powershell
python -X utf8 editors/vscode-zensin/scripts/build_lsp.py
python -X utf8 -m unittest discover -s tests -p test_compiled_lsp.py -v
```

Give an LSP client `build/lsp/zensin-lsp.exe --stdio` on Windows or `build/lsp/zensin-lsp --stdio` on Unix. To run the same server under WASI, use the following command.

```sh
node --no-warnings editors/vscode-zensin/scripts/wasm_stdio.cjs build/lsp/zensin-lsp.wasm
```

[Zensin source](editors/vscode-zensin/lsp_server.zs) handles the protocol and editor requests. The host provides byte I/O and repeats the bounded input step. The [editor guide](editors/vscode-zensin/README.md#standalone-server) explains the fixed limits, proof assumptions, and how to select the standalone server in VS Code.

### Boot the RV64 microkernel

With Clang, LLD and `qemu-system-riscv64` installed, run the [headless boot test](baremetal/riscv64/README.md).

```sh
python3 baremetal/riscv64/run.py --cc clang
```

The [CI workflow](.github/workflows/rv64.yml) checks the proof gate, capability ownership, a badged request and reply across two U-mode address spaces, and recovery from a flipped send right. QEMU's CPU trace must show five U-mode ecalls and two page faults at the peer pages.

### Fixed layouts and byte I/O

```zs
struct Entry { tag: u64, hits: u64 }
mem entries[16]: Entry

fn visit(i: u64) where (i < 16) {
    let p: u64# = #entries[i].hits
    @p = @p + 1
}
```

Each row occupies two contiguous words. The compiler checks the row bound before computing its slot. A predicate on a field adds a proof obligation on every store and prevents a mutable field reference from bypassing it. See the [Sv39 ASID table](examples/sv39_mmu_grown.zs).

For byte I/O, declare `mem packet[256]: u8`. The [echo example](examples/byte_io.zs) uses `mut_bytes(n)` for receive and `bytes(n)` for transmit. The caller proves that the byte count fits the remaining capacity. External implementations are trusted to respect the borrowed ranges and result contracts. The [layout and ABI decision](notes/tuple-hash-at-options.md) documents the grammar, lens laws and host obligations.

### Areas Where Early Expert Feedback Is Especially Welcome
1. **Closing the Front-End TCB in Lean 4:** Cleanest idiom in Lean 4 (`v4.36+`) for unifying fuel-bounded / functional-lens (`MemRef`) inter-procedural semantics with `Std.Tactic.BVDecide`-friendly VCs.
2. **Fixed layouts and byte I/O**. How well do [word views and bounded byte buffers](notes/tuple-hash-at-options.md) fit real device and kernel interfaces?
3. **Hardware Fault-Injection Semantics:** Best formal models for reasoning about mid-execution $k$-bit memory upsets and multi-branch-skip control-flow glitches without exploding proof obligations on non-critical code.

---

## Beyond Idealized Machines: Surviving Faults & Corruption

Most verification systems assume an idealized hardware model where memory always returns the exact bytes last written to it. Real-world critical systems face bit-flips (cosmic rays, Rowhammer), voltage glitching, rogue DMA devices, and physical attackers modifying memory mid-execution.

Zensin explores **fault-aware operational semantics**, allowing proof suites and compiler passes to reason about hostile or degraded execution environments:
- **Provable Corruption Detection:** Verifying that critical state encodings (checksummed capabilities, SECDED codewords, redundant control-flow signatures) detect mid-execution tampering or $k$-bit faults and trigger deterministic self-healing or traps within bounded steps.
- **Blast-Radius Containment:** Proving compartmentalization and non-interference boundaries so corrupted state in an untrusted zone cannot silently escalate authority or leak secrets across isolation boundaries.

---

## Flagship Crucible: A Provably Secure Microkernel OS

A programming language proves its worth by what it can build. Rather than designing a sprawling general-purpose standard library in a vacuum, Zensin is co-designed around a single, unforgiving north-star application: **a secure, capability-based microkernel operating system**.

A microkernel is the ideal forcing function for Zensin:
1. **Small Surface Area, Maximum Consequence:** A complete separation/capability microkernel (page tables, capability space, synchronous IPC, scheduler, trap handling) fits in a few thousand lines of freestanding code—requiring zero bloat (no GC, no heavy runtime, no complex string/network stdlib).
2. **Breaks Conventional Type Checkers:** Kernel primitives inherently involve aliasing physical frames, raw context switches, and hardware state transitions that force languages like Rust into `unsafe` blocks, yet demand airtight mathematical proof in Zensin's Lean suite.
3. **End-to-End Multi-Target Leverage:**
   - Run and fuzz the microkernel's capability tables, scheduler, and fault-injection models at high speed via the **Python simulator**.
   - Prove crash freedom, capability confinement (unforgeable authority), and partition isolation via the **Lean 4 proof suite**.
   - Boot the exact same proven logic on bare-metal hardware / QEMU via the **freestanding C backend** (and eventually native machine code).

---

## High-Level Strategy & Phased Roadmap

### Phase 0: Core Semantics & `Zs-0` Vertical Slice *(In Progress)*
- Define a minimal core language (`Zs-0`): fixed-width 64-bit deterministic arithmetic, contiguous `mem` arrays, explicit `#`/`@` reference/dereference primitives, structured control flow, `pred` contracts, functions, and `must(...)`.
- Embed `Zs-0` AST, total UB-detecting operational semantics, WP VC generation, and C11 lowering directly inside **Lean 4**.

### Phase 1: Dual Prototyping & Proving Loop (Lean + Python + IDE) *(In Progress)*
- Complete the Lean-hosted `.zs` front-end (`lake exe zensin`) so the verified Lean pipeline replaces the Python bootstrap translator (`zsc/`) in the Trusted Computing Base, retaining Python `zsc/` strictly outside the TCB as the high-speed Csmith differential fuzzer and fault simulator.
- Maintain the two-speed developer workflow (`vscode-zensin`): `< 30 ms` diagnostics & 64-bit counterexample shrinking on edit, backed by background Lean 4 kernel + LRAT proof gating on save.

### Phase 2: Composite Data Layouts & Multi-File Modules
- Implemented fixed `struct` views, explicit field lenses and byte-buffer `ext fn` contracts.
- Implemented explicit multi-file `import` and compositional cross-module contract verification.

### Phase 3: The Microkernel Crucible (`rv64` Bare-Metal Boot)
- [The unified RV64 image](examples/rv64_kernel.zs) boots on QEMU virt. Two partitions exchange authenticated IPC and exercise Sv39 isolation and SECDED recovery.
- The current proofs cover the Zensin subsystems and dispatch. General non-interference and machine-level proofs for the platform glue remain open.

### Phase 4: Native Verified Codegen & Compiler-Inserted Fault Hardening
- Lower Zensin Core IR directly to verified machine code (starting with `RV64I`/`RV64GC`), removing external C compilers (`gcc`/`clang`) from the TCB.
- Formalize hardware fault-injection semantics inside Lean 4 to verify automated compiler passes for mid-execution corruption detection.

