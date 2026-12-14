# `zsc` — Untrusted Rapid-Prototyping Front-End & Differential Fuzz Oracle (`Zs-0`)

> **Trust Classification (README Principle #3):**
> - **Trusted / Authoritative Compiler Core (`lean/Zensin/`):** The `Zs-0` Core IR AST (`AST.lean`), deterministic UB-detecting operational semantics (`CoreSemantics.lean`), weakest-precondition VC generator and machine-checked **`vc_soundness`** theorem (`VCGen.lean`), verified Freestanding C11 lowering pass and simulation theorem **`verified_c_compilation_sound`** (`CompileC.lean`), and stateful `MemState` correctness / non-interference theorems (`StatefulProofs.lean`) live inside **Lean 4** (`leanprover/lean4:v4.36.0`) and are checked by `lake build` with zero `sorryAx`.
> - **Untrusted Rapid-Prototyping & Differential Fuzz Oracle (`zsc/`):** This Python package is **not** part of the Trusted Computing Base (TCB). It serves strictly as the untrusted rapid-prototyping parser/pretty-printer, bit-exact 64-bit Python simulator, predicate-guided property & fault-injection fuzzer, Csmith 3-way differential fuzz oracle (`Python == GCC -ffreestanding -O2 == rustc #![no_std] -O`), and CLI driver that invokes the **real Lean 4 kernel (`lake build` + `lake env lean` + `#print axioms`)** before unlocking code emission.

---

## Verification & Quickstart Commands

```powershell
# 1. Run the authoritative Lean 4 kernel build across Compiler Core + all specs + all proof suites
lake --dir lean build

# 2. Run the full verification, Lean 4 kernel `#print axioms` gate, and 3-way differential test suite
py -m unittest discover -s tests -v

# 3. Audit a `.zs` module & verify its companion proof suite through the real Lean 4 kernel + `#print axioms`
py -m zsc audit examples/frame_allocator.zs --proofs lean/Zensin/Generated/FrameAllocatorProofs.lean

# 4. Run predicate-guided 64-bit property fuzzing & counterexample shrinking on the Python oracle
py -m zsc fuzz examples/cve_wraparound_demo.zs

# 5. Emit Lean 4 formal model (`BitVec 64` + executable `Option (Ret × MemState)` transitions) & proof template
py -m zsc emit-lean examples/frame_allocator.zs --module FrameAllocator --out-dir lean/Zensin/Generated --import-prefix "Zensin.Generated."

# 6. Unlock Freestanding C11 emission ONLY after Lean 4 kernel exits 0 with zero `sorryAx` & clean `#print axioms`
py -m zsc emit-c examples/page_align.zs --proofs lean/Zensin/Generated/PageAlignProofs.lean -o build/page_align.c
```

---

## Authoritative Lean 4 Compiler Core (`lean/Zensin/`)

| Lean 4 Module | Key Definitions & Kernel-Checked Theorems (`0 sorry`) |
| :--- | :--- |
| `lean/Zensin/AST.lean` | `Zs-0` Core IR (`Word := BitVec 64`, `UnaryOp`, `BinOp`, `Val`, `Expr`, CompCert-style `Stmt`, `FnIR`) |
| `lean/Zensin/CoreSemantics.lean` | `State` (`vars`, `mem`, `memCap`), UB-detecting `evalExpr`, `ExecOutcome`, fuel-bounded `execStmt` |
| `lean/Zensin/VCGen.lean` | Weakest-precondition generator `wpStmt` and **`vc_soundness`** (`wpStmt` eliminates `.mustFail` and `.trap`) |
| `lean/Zensin/CompileC.lean` | Deterministic C11 target AST/semantics, `must`-erasing `compileStmt`, **`compileStmt_simulation`**, **`verified_c_compilation_sound`**, `emitVerifiedC11` |
| `lean/Zensin/StatefulProofs.lean` | Stateful `MemState` correctness, frame/slot non-interference, alloc-free memory restoration, revocation denial, and SEU fault-trapping theorems |
| `lean/Zensin/FaultResilience.lean` | Universal 64-bit 1-bit SEU corruption detection across all 4 capability words |
| `lean/Zensin/SecdedTheorems.lean` | Universal 64-bit Hamming(64, 57) SECDED 1-bit self-healing & 2-bit fault trapping |
| `lean/Zensin/CfiGlitchTheorems.lean` | Universal 64-bit triple-branch-skip CFI voltage-glitch containment |
| `lean/Zensin/Tactics.lean` | Proof-producing `zs_abstract_mem` / `zs_discharge` tactic macro (all proof terms kernel-checked) |

---

## Untrusted Prototyping & Fuzzing Oracle Modules (`zsc/`)

| File | Role (Outside TCB) |
| :--- | :--- |
| `ast_nodes.py`, `lexer.py`, `parser.py`, `printer.py` | Surface `.zs` `LL(1)` parser & invertible canonical pretty-printer |
| `sema.py`, `codegen_lean.py` | Surface-to-Lean 4 translator emitting `MemState` transitions (`Option (Ret × MemState)`) & `ProofSuite` obligations |
| `audit.py` | Spec-gaming / vacuity probe + **real Lean 4 kernel (`lake build` + `#print axioms`)** gatekeeper |
| `codegen_py.py`, `fuzzer.py`, `ast_fuzzer.py` | Deterministic 64-bit Python simulator, counterexample shrinker, 1-bit fault injector & Csmith differential fuzz generator |
| `codegen_c.py`, `codegen_rust.py`, `verify_lite.py`, `grow.py` | Prototyping front-end / differential codegen targets gated behind Lean 4 kernel verification |
