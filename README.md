# Zensin

**Provable Trust. Uncompromised Authority.**

Zensin is a systems programming language built around a **proving compiler**. It is designed from first principles to bridge the chasm between readable, low-ceremony systems code and mathematically verified software—starting with one of the hardest targets in computing: a **provably secure microkernel operating system**.

---

## The Core Philosophy

### 1. Proofs Belong in a Proof Suite, Not Tangled in Source Code
Historically, formal verification languages have forced developers to clutter operational code with inline proof annotations, ghost variables, loop invariants, and solver hints until 70% of a file is verification scaffolding. At the same time, automated SMT-backed compilers routinely suffer from brittle, non-deterministic solver timeouts.

Zensin separates **program logic** from **program verification** the exact same way modern engineering separates production code from a **test suite**:
- **Zensin Source (`.zs`):** Clean, direct, readable systems code without mandatory proof clutter.
- **Lean 4 Proof Suite (`.lean`):** The entire Zensin program converts faithfully into **Lean 4**, where engineers write explicit, deterministic, interactive proofs over assertions, invariants, and system-wide security properties.

### 2. Type Systems Are Proof Systems
Mainstream languages rely on increasingly complex static type systems (borrow checkers, lifetime annotations, trait bounds, phantom types) because their compilers *lack* a real theorem prover. Those type systems act as rigid, weakened, mandatory inline proof engines—and still fail right when systems code gets hard (forcing `unsafe` blocks at the exact security boundaries of an OS kernel, allocator, or page-table walker).

Because Zensin is backed by the full expressive power of **Lean 4**, static types inside Zensin are **optional**.
- Types serve as convenient syntactic sugar for Lean proof obligations and physical data layout—never as a bureaucratic wall blocking valid low-level architectures.
- You can prototype rapidly with minimal annotations, then progressively harden modules with strong domain types and Lean theorems as the architecture stabilizes.

### 3. Verified Multi-Target Compilation
Zensin does not rely on an unverified translator that emits Lean alongside separate, disconnected code generators. Instead, Zensin's compiler pipeline is itself formalized and verified inside **Lean 4**:

```text
                     ┌───────────────────┐
                     │   Zensin Source   │
                     └─────────┬─────────┘
                               │
                               ▼
                ┌─────────────────────────────┐
                │  Zensin Core IR (in Lean 4) │◄─── Companion Lean 4 Proof Suite
                └──────────────┬──────────────┘     (Proves Assertions & Security Invariants)
                               │
         ┌─────────────────────┼─────────────────────┬─────────────────────┐
         │ (Verified)          │ (Verified)          │ (Verified)          │ (Future)
         ▼                     ▼                     ▼                     ▼
┌─────────────────┐   ┌─────────────────┐   ┌─────────────────┐   ┌─────────────────┐
│     Python      │   │  Freestanding C │   │      Rust       │   │   Native ISA    │
│  (Simulation &  │   │  (Bare-Metal &  │   │  (Safe Systems  │   │ (RISC-V / ARM64 │
│  Fault Fuzzing) │   │   Microkernel)  │   │    Interop)     │   │    / x86-64)    │
└─────────────────┘   └─────────────────┘   └─────────────────┘   └─────────────────┘
```

Every backend shares the same verified lowering mechanism, backed by semantic preservation (simulation) theorems in Lean:
- **Lean 4:** Exposes the complete semantics of the program so the proof suite can verify functional correctness, safety assertions, and authority confinement.
- **Python:** Executes with provably equivalent semantics, serving as a rapid prototyping target and high-speed deterministic simulator/fuzzer before touching bare metal.
- **C (Freestanding, UB-Free Subset):** Targets a strict, deterministic subset of C where every pointer access, cast, and arithmetic bound is justified by proof—turning C into a portable, memory-safe macro-assembler without Undefined Behavior.
- **Rust:** Enables clean integration with modern systems ecosystems while preserving proven invariants across FFI boundaries.
- **Native Machine Code (Long-Term):** Direct verified lowering to bare-metal instruction sets (such as RISC-V, ARM64, and x86-64), removing external C/Rust compilers from the Trusted Computing Base (TCB).

---

## Beyond Idealized Machines: Surviving Faults & Corruption

Most verification systems assume an idealized hardware model where memory always returns the exact bytes last written to it. Real-world critical systems face bit-flips (cosmic rays, Rowhammer), voltage glitching, rogue DMA devices, and physical attackers modifying memory mid-execution.

Zensin aims to explore **fault-aware operational semantics**, allowing proof suites and compiler passes to reason about hostile or degraded execution environments:
- **Provable Corruption Detection:** Verifying that critical state encodings (checksummed capabilities, redundant control-flow state, shadow invariants) detect mid-execution tampering or $k$-bit faults and trigger deterministic traps within bounded steps.
- **Blast-Radius Containment:** Proving compartmentalization and non-interference boundaries so corrupted state in an untrusted zone cannot silently escalate authority or leak secrets across isolation boundaries.

---

## Flagship Crucible: A Provably Secure Microkernel OS

A programming language proves its worth by what it can build. Rather than designing a sprawling general-purpose standard library in a vacuum, Zensin is co-designed around a single, unforgiving north-star application: **a secure, capability-based microkernel operating system**.

A microkernel is the ideal forcing function for Zensin:
1. **Small Surface Area, Maximum Consequence:** A complete separation/capability microkernel (page tables, capability space, synchronous IPC, scheduler, trap handling) fits in a few thousand lines of freestanding code—requiring zero bloat (no GC, no heavy runtime, no complex string/network stdlib).
2. **Breaks Conventional Type Checkers:** Kernel primitives inherently involve aliasing physical frames, raw context switches, and hardware state transitions that force languages like Rust into `unsafe` blocks, yet demand airtight mathematical proof in Zensin's Lean suite.
3. **End-to-End Multi-Target Leverage:**
   - Run and fuzz the microkernel's capability tables, scheduler, and fault-injection models at high speed via the **Python backend**.
   - Prove crash freedom, capability confinement (unforgeable authority), and partition isolation via the **Lean 4 proof suite**.
   - Boot the exact same proven logic on bare-metal hardware / QEMU via the **freestanding C backend** (and eventually native machine code).

---

## High-Level Strategy & Phased Roadmap

### Phase 0: Core Semantics & `Zensin-0` Vertical Slice
- Define a minimal core language (`Zensin-0`): fixed-width deterministic arithmetic, structs/arrays, explicit memory/pointer primitives, structured control flow, functions, and `assert`.
- Embed `Zensin-0` AST and operational semantics directly inside **Lean 4**.
- Guarantee zero Undefined Behavior by definition every operation has an explicit, deterministic mathematical meaning.

### Phase 1: Dual Prototyping & Proving Loop (Lean + Python)
- Build the verified translation pass from `Zensin-0` to idiomatic Lean 4 representations so writing a companion `.lean` proof suite feels natural and ergonomic.
- Build the verified **Python backend** and prove semantic equivalence against the `Zensin-0` operational model.
- Establish the core developer workflow: write `.zs`, execute/fuzz in Python, prove invariants in Lean.

### Phase 2: Bare-Metal Systems Backend (Freestanding C & Rust)
- Formalize a strict, deterministic target subset of freestanding C (and Rust).
- Prove semantic preservation from `Zensin-0` down to emitted C/Rust code, eliminating Undefined Behavior by construction.
- Introduce optional type/layout annotations as ergonomic sugar that compiles straight into Lean proof obligations and unboxed machine representations.

### Phase 3: The Microkernel Crucible
- Implement core microkernel subsystems in Zensin: physical frame allocator, page-table management, capability derivation/revocation, IPC endpoints, and preemptive scheduling.
- Simulate hardware interrupts and mid-execution memory faults using the Python backend harness.
- Prove memory safety, authority confinement, and corruption-detection invariants in the kernel's Lean 4 proof suite.
- Boot the generated freestanding C microkernel + minimal ISA trap stubs on QEMU (targeting RISC-V / ARM64 first).

### Phase 4: Native Verified Codegen & Fault-Resilient Lowering
- Lower Zensin Core IR directly to verified machine code (starting with RISC-V), eliminating third-party C compilers from the Trusted Computing Base.
- Formalize fault-injection semantics in Lean to verify automated compiler mitigations against mid-execution memory corruption.

---

## Name & Ethos

**Zensin** was chosen for cross-cultural phonetic clarity while evoking timeless roots of **truth, verified trust, and grounded authority**. In a software world built on implicit assumptions, unverified layers, and fragile abstractions, Zensin stands on a simple rule:

> *Do not assume trust. Compile it, prove it, and enforce it down to the metal.*