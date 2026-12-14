# Build Directory, Authored `proofs/`, and Quarantine Architecture Plan (`zsc build`)

**Status:** Design Plan (Pre-Implementation)  
**Repository Layout Target:** Keep `examples/` and core `lean/Zensin/`, add top-level `proofs/` + gitignored `build/`, and delete `lean/Zensin/Generated/`.

---

## 1. Why Separate `proofs/` and `build/` Now?

Checking machine-generated Lean specifications and repetitive tactic stubs into `lean/Zensin/Generated/` created three structural problems:

1. **Git Diff Noise:** Touching two lines of operational code in `examples/microkernel_ipc.zs` churns an `84 KB` checked-in `lean/Zensin/Generated/MicrokernelIpc.lean` file and renumbers doc-comment spans across `MicrokernelIpcProofs.lean`.
2. **Stale / Hand-Edited Spec Surface:** Any checked-in generated file is a potential vector for stale-spec mismatches or accidental hand-edits. Regenerating specs into a gitignored `build/` directory from `.zs` on every build makes hand-edited specs structurally impossible.
3. **100% Boilerplate Pollution in Checked-In Proof Suites:** Across all 11 existing `*Proofs.lean` files in `lean/Zensin/Generated/` (**401 total obligations**), **401 / 401 obligation proofs** are identical `by zs_discharge` blocks—while the actual human-authored security theorems live separately in `StatefulProofs.lean`, `FaultResilience.lean`, `SecdedTheorems.lean`, and `CfiGlitchTheorems.lean`.

Moving generated Lean models, kernel gates, `.lake/` caches, and compiled `.c`/`.rs`/`.py` outputs into a gitignored `build/` directory cleanly separates **checked-in human/AI intent** (`examples/` or `src/` + `proofs/`) from **deterministic compiler plumbing** (`build/`).

---

## 2. Target Directory Architecture

### 2.1 Zensin Repository Layout

```text
zensin/
├── examples/                        # CHECKED IN: clean `.zs` operational systems modules
│   ├── frame_allocator.zs
│   ├── capability_vault.zs
│   ├── secded_ecc.zs
│   └── ...
├── lean/                            # CHECKED IN: Lean 4 compiler core, tactics & axiom auditor ONLY
│   └── Zensin/                      #   (0 imports of example modules; 100% reusable TCB)
│       ├── AST.lean
│       ├── CoreSemantics.lean
│       ├── VCGen.lean
│       ├── CompileC.lean
│       ├── Tactics.lean             #   `zs_discharge`, `zs_abstract_mem`, `zs_discharge_or`
│       └── AxiomAudit.lean          #   `ConstantInfo` + LRAT `verifyBVExpr` kernel auditor
├── proofs/                          # CHECKED IN: authored domain theorems & custom obligation proofs
│   ├── FrameAllocator.lean          #   Non-interference & alloc/free roundtrip (from StatefulProofs)
│   ├── CapabilityVault.lean         #   Slot isolation & 1-bit SEU tag proofs (from FaultResilience)
│   ├── SecdedEcc.lean               #   Universal 64-bit Hamming(64,57) healing/trapping theorems
│   └── CfiGlitchGuard.lean          #   Triple-branch-skip CFI signature bijection theorem
├── lakefile.lean                    # CHECKED IN: root Lake config (`buildDir := "build/lean/.lake"`)
├── lean-toolchain                   # CHECKED IN: `leanprover/lean4:v4.36.0`
├── lake-manifest.json               # CHECKED IN: pinned Lake dependencies
└── build/                           # GITIGNORED: deterministic, content-addressed compiler outputs
    ├── manifest.json                # SHA-256 lock binding `.zs` + `proofs/` + Lean kernel axioms
    ├── lean/
    │   ├── .lake/                   # Lake build cache & `.olean` artifacts
    │   ├── Gen/                     # Auto-generated `MemState` transition models & `ob_k_Prop` defs
    │   │   ├── FrameAllocator.lean
    │   │   └── ...
    │   └── Gate/                    # Auto-generated kernel gates (`ProofSuite` + `AxiomAudit`)
    │       ├── FrameAllocatorGate.lean
    │       └── ...
    ├── c/                           # Emitted ONLY after `Gate/*Gate.olean` passes Lean 4 (`#line` mapped)
    │   └── frame_allocator.c
    ├── rs/                          # Emitted ONLY after `Gate/*Gate.olean` passes Lean 4 (`#![no_std]`)
    │   └── frame_allocator.rs
    ├── py/                          # Generated Python simulator / differential fuzzing target
    │   └── frame_allocator.py
    └── audit/                       # Human 30-second Audit Surface report & kernel axiom certificate
        └── frame_allocator.audit.md
```

**Deleted from Git (`26` tracked files retired / consolidated):**
- Delete all `22` files under `lean/Zensin/Generated/*.lean`.
- Migrate the `4` authored domain proof files out of `lean/Zensin/` (`StatefulProofs.lean`, `FaultResilience.lean`, `SecdedTheorems.lean`, `CfiGlitchTheorems.lean`) into `proofs/FrameAllocator.lean`, `proofs/CapabilityVault.lean`, `proofs/SecdedEcc.lean`, and `proofs/CfiGlitchGuard.lean`.
- Result: `lean/Zensin/` becomes **100% pure compiler and proof-automation infrastructure** with zero imports of user/example modules.

### 2.2 Standalone User Project Layout (`zsc build`)

When `zsc build` (or `zsc lsp`) runs inside an external project `my_kernel/`:
- Discovers `.zs` sources in `src/` (or an explicit file/directory passed to `zsc build <path>`).
- Looks for optional authored companion proofs in `<project>/proofs/<Module>.lean`.
- Emits all generated artifacts strictly inside `<project>/build/`—never falling back to or touching the compiler's own repository directory.

---

## 3. Lake & VS Code `leanprover.lean4` InfoView Integration

### 3.1 Why `lakefile.lean` Lives at the Workspace Root (Pointing `Zensin` to `lean/`)

The official `leanprover.lean4` VS Code extension locates a file's Lake workspace by walking **upward** from the opened `.lean` file toward filesystem root.
- If `lakefile.lean` remained nested inside `lean/lakefile.lean`, opening `proofs/FrameAllocator.lean` (a sibling of `lean/`) would fail upward discovery and fall back to standalone-file mode with broken `import` resolution.
- Placing a minimal `lakefile.lean` (alongside `lean-toolchain` and `lake-manifest.json`) at the workspace root keeps `lean/Zensin/*.lean` completely in place (`srcDir := "lean"`) while covering `lean/Zensin/*.lean`, `proofs/*.lean`, and `build/lean/{Gen,Gate}/*.lean` under one unified Lake workspace:

```lean
import Lake
open Lake DSL

package «zensin» where
  buildDir := "build/lean/.lake"
  leanOptions := #[⟨`autoImplicit, false⟩]

lean_lib «Zensin» where
  srcDir := "lean"

lean_lib «Gen» where
  srcDir := "build/lean"
  globs := #[.submodules `Gen]

lean_lib «Proofs» where
  srcDir := "."
  -- Cross-platform note (Section 3.2): maps `proofs/*.lean` cleanly on Windows, macOS, and Linux

lean_lib «Gate» where
  srcDir := "build/lean"
  globs := #[.submodules `Gate]
```

### 3.2 Cross-Platform Case-Sensitivity (`proofs/` on Linux & macOS)

In Lean 4, `import Proofs.FrameAllocator` looks for `<srcDir>/Proofs/FrameAllocator.lean` (capital `P`), which collides with a lowercase `proofs/` folder on case-sensitive Linux filesystems. To stay 100% portable across Windows, Linux, and macOS while keeping the directory named lowercase `proofs/`:
- Configure `lean_lib «Proofs»` with `srcDir := "proofs"` and dynamically enumerate root module names in `lakefile.lean` (via `run_io` directory scan of `proofs/*.lean`, or explicit `roots`), importing authored files as `import FrameAllocator` (or `import FrameAllocatorProofs`), **never** colliding with `import Gen.FrameAllocator` or `import Gate.FrameAllocatorGate`.

### 3.3 Acyclic Dependency DAG

```mermaid
flowchart TD
    Core["lean/Zensin/*<br/>(AST, CoreSemantics, VCGen, CompileC, Tactics, AxiomAudit)"]
    Zs["examples/*.zs or src/*.zs"]
    Gen["build/lean/Gen/&lt;Module&gt;.lean<br/>(Generated MemState defs &amp; ob_k_Prop)"]
    Proofs["proofs/&lt;Module&gt;.lean<br/>(Optional custom ob overrides &amp; security theorems)"]
    Gate["build/lean/Gate/&lt;Module&gt;Gate.lean<br/>(Auto ProofSuite assembly + compile-time AxiomAudit)"]
    Targets["build/c/&lt;stem&gt;.c &amp; build/rs/&lt;stem&gt;.rs<br/>(Unlocked ONLY when Gate .olean exits 0)"]

    Zs -->|"zsc build (deterministic)"| Gen
    Core --> Gen
    Core --> Proofs
    Gen --> Proofs
    Core --> Gate
    Gen --> Gate
    Proofs -.->|"imported if present"| Gate
    Gate -->|"lake build Gate.&lt;Module&gt;Gate == 0"| Targets
```

---

## 4. Three Core `build/` Mechanisms

### 4.1 Zero-Boilerplate Auto-Discharge + Custom Override (`zs_discharge_or`)

Instead of checking in 401 repetitive `theorem foo_ob_k_proof := by zs_discharge` declarations—or writing fragile Python regexes to guess which obligations a user proved manually in `proofs/<Module>.lean`—Lean 4's environment resolves overrides natively at elaboration time:

1. **In `lean/Zensin/Tactics.lean`:** Add a 15-line tactic combinator `zs_discharge_or <ident>`:
   - Checks `(← getEnv).find? customThmName` in the active Lean `Environment`.
   - If `proofs/<Module>.lean` defined `<fn>_ob_<k>_proof`, `zs_discharge_or` elaborates `exact <customThmName>`—so the Lean 4 kernel verifies that the authored theorem's type is **definitionally equal** to `Gen.<Module>.<fn>_ob_<k>_Prop`.
   - Otherwise, `zs_discharge_or` executes `zs_discharge` (`zs_abstract_mem` + `bv_decide` / `omega` / `decide`).
2. **In `proofs/<Module>.lean` (Optional & Minimal):**
   - Modules whose obligations all discharge automatically (currently 7 of our 11 `.zs` modules, including `page_align.zs`, `lsp_tokens.zs`, and `self_lexer.zs`) require **no `proofs/<Module>.lean` file at all** unless the author wants to prove higher-level domain theorems!
   - When an obligation *does* require custom mathematical reasoning (e.g., nonlinear modular arithmetic or an inductive loop lemma), `proofs/<Module>.lean` defines **only** that single theorem (`theorem foo_ob_3_proof : Gen.MyMod.foo_ob_3_Prop := by ...`) alongside any architectural security theorems.
3. **In `build/lean/Gate/<Module>Gate.lean` (Auto-Generated):**
   - Instantiates `theorem verified_module : Gen.<Module>.ProofSuite` using `by zs_discharge_or ...` for every obligation field.
   - Executes compile-time `#eval` calls into `Zensin.AxiomAudit`:
     - Audits `verified_module` (ensuring zero `sorryAx`, zero ` Classical.choice` / custom `axiom` smuggling, and valid `verifyBVExpr` LRAT certificates).
     - Audits **every declaration** inside `proofs/<Module>.lean` when present, so an authored architectural theorem containing `sorry` also fails `zsc build` immediately.

### 4.2 Source-Span Mapping (`#line` in C11 and `@zs-span` in Lean)

1. **Freestanding C11 (`build/c/<stem>.c`):**
   - Prepend a machine-verifiable header:
     ```c
     /* @generated by zsc build — DO NOT EDIT
      * source : examples/frame_allocator.zs
      * sha256 : <64-hex-digest>
      * gate   : Gate.FrameAllocatorGate (Lean 4 kernel verified)
      */
     ```
   - Emit `#line <zs_line> "<relative_zs_path>"` directives prior to function definitions and each lowered statement/branch (`codegen_c.py` already carries AST `Span(line, col)` on `Stmt` and `FnDecl`; ensure every `Stmt` node records exact source line).
   - GDB single-stepping, QEMU trap backtraces, `addr2line`, `objdump -S`, and `gcc` diagnostics map directly back to `.zs` line numbers.
   - Provide `--no-line-directives` (used by VS Code's *Preview Verified C11* buffer when clean visual reading of generated C11 is preferred).
2. **Generated Lean Models (`build/lean/Gen/<Module>.lean`):**
   - Annotate every generated function transition and obligation `Prop` with structured span metadata comments:
     ```lean
     -- @zs-span examples/frame_allocator.zs:64:14 [UB_BOUNDS] alloc_specific_frame_ob_2
     def alloc_specific_frame_ob_2_Prop : Prop := ...
     ```
   - `zsc build` and `zsc lsp` parse failing theorem identifiers from `lake build Gate.<Module>Gate` stderr and map them back to the exact `(line, col)` in `.zs` with zero heuristic guessing.

### 4.3 Hard Quarantine & Content-Addressed `build/manifest.json`

`build/manifest.json` acts as the single cryptographic source of truth for build freshness:

```json
{
  "schema_version": 1,
  "compiler_hash": "<sha256-of-zsc-codegen-and-lean-core>",
  "lean_toolchain": "leanprover/lean4:v4.36.0",
  "modules": {
    "FrameAllocator": {
      "source_path": "examples/frame_allocator.zs",
      "source_sha256": "<hex>",
      "proof_path": "proofs/FrameAllocator.lean",
      "proof_sha256": "<hex-or-null>",
      "gen_lean_sha256": "<hex>",
      "gate_module": "Gate.FrameAllocatorGate",
      "obligations_total": 41,
      "custom_overrides": [],
      "authored_theorems": [
        "alloc_specific_frame_correct",
        "alloc_specific_frame_non_interference",
        "alloc_then_free_roundtrip"
      ],
      "verified": true,
      "verified_axioms": ["propext", "Quot.sound", "...verified-LRAT..."],
      "emitted_targets": {
        "c": {"path": "build/c/frame_allocator.c", "sha256": "<hex>"},
        "rs": {"path": "build/rs/frame_allocator.rs", "sha256": "<hex>"},
        "py": {"path": "build/py/frame_allocator.py", "sha256": "<hex>"},
        "audit": {"path": "build/audit/frame_allocator.audit.md", "sha256": "<hex>"}
      }
    }
  }
}
```

**Strict Quarantine Invariant:**
1. **Pre-Build Invalidation:** Before running `lake build`, `zsc build` (and `zsc lsp` on save) compares the live SHA-256 of `<module>.zs`, `proofs/<Module>.lean`, and `compiler_hash` against `build/manifest.json`.
2. **Immediate Target Deletion on Mismatch or Failure:** If any input hash changed—or if `build/c/<stem>.c` on disk was tampered with (its SHA-256 does not match `emitted_targets.c.sha256`)—`zsc` **immediately unlinks** `build/c/<stem>.c` and `build/rs/<stem>.rs` and writes `"verified": false` to `build/manifest.json` *before* launching `lake build`.
3. **Fast Incremental Hit:** If all input hashes, compiler hash, and output hashes match `"verified": true` in `build/manifest.json` (and `Gate/<Module>Gate.olean` exists), `zsc build` skips re-invoking Lean and exits `0` in `< 20 ms`.
4. **Unlock Only on Kernel Pass:** `build/c/<stem>.c` and `build/rs/<stem>.rs` are written to disk **if and only if** `lake build Gate.<Module>Gate` exits `0`. Stale or unproven C/Rust code literally does not exist on disk.

---

## 5. CLI, LSP, and VS Code Extension Evolution

### 5.1 CLI (`zsc build` as the Primary Workflow)

- `zsc build [paths...] [--targets c,rs,py,audit] [--no-line-directives] [--force]`:
  - Default (no paths): builds all `.zs` modules in `src/` (or `examples/` + `editors/vscode-zensin/lsp_tokens.zs` inside the Zensin repo).
  - Regenerates `build/lean/Gen/<Module>.lean` and `build/lean/Gate/<Module>Gate.lean`, runs `lake build Gate.<Module>Gate` for dirty modules in a single batched Lake invocation, unlocks `build/c/`, `build/rs/`, `build/py/`, and `build/audit/`, and updates `build/manifest.json`.
- Backwards-compatible low-level plumbing commands (`zsc check`, `zsc audit`, `zsc emit-c`, `zsc emit-lean`) remain available for unit testing and piping, delegating through the `build/` engine by default.

### 5.2 Smarter `Alt+P` & Quick-Fix Override Extraction in VS Code

With `401 / 401` routine `zs_discharge` obligations handled automatically inside `build/lean/Gate/`, the VS Code workflow becomes dramatically cleaner:
- **`Alt+P` on a `.zs` expression / function:**
  - If an authored override `<fn>_ob_<k>_proof` or domain theorem referencing `<fn>` exists in `proofs/<Module>.lean`, jumps directly to it in `proofs/<Module>.lean`.
  - If all obligations of `<fn>` are auto-discharged and no `proofs/<Module>.lean` exists yet, offers a Quick Pick:
    1. *Open generated spec & obligation `Prop` (`build/lean/Gen/<Module>.lean` — read-only)*, or
    2. *Create / open authored proof file (`proofs/<Module>.lean`) to add a custom theorem or obligation override*.
- **Quick Fix (`Ctrl+.`) on an Obligation Where Auto-`zs_discharge` Fails:**
  - *"Extract `<fn>_ob_<k>_proof` override stub into `proofs/<Module>.lean`"* — inserts **only that single failing obligation** into `proofs/<Module>.lean` (never dumping 80 boilerplate `zs_discharge` theorems into Git) and jumps the cursor straight into its `by` block with Lean 4 InfoView active.

---

## 6. Ordered Vertical Implementation Milestones

### Milestone 1 — Root Lake Workspace, `zs_discharge_or`, and `proofs/` Cutover
1. Move `lakefile.lean`, `lean-toolchain`, and `lake-manifest.json` to repo root with `buildDir := "build/lean/.lake"` and `lean_lib «Zensin»` pointing at `srcDir := "lean"`.
2. Implement `zs_discharge_or` in `lean/Zensin/Tactics.lean` and module-wide `verifyModuleAxioms` in `lean/Zensin/AxiomAudit.lean`.
3. Migrate `StatefulProofs.lean`, `FaultResilience.lean`, `SecdedTheorems.lean`, and `CfiGlitchTheorems.lean` into `proofs/{FrameAllocator,CapabilityVault,SecdedEcc,CfiGlitchGuard}.lean` (importing `Gen.<Module>`).
4. Remove `lean/Zensin/Generated/` (`22` files) and `lean/Zensin.lean`'s `Generated.*` imports.
- **Verification Gate:** `lake build` compiles `Zensin`, all `11` generated `Gen.*` modules, all `4` `proofs/*.lean` suites, and all `11` `Gate.*Gate` targets cleanly into `build/lean/.lake/` with zero `sorryAx`.

### Milestone 2 — `zsc build`, `build/manifest.json`, and Hard C/Rust Quarantine
1. Implement `zsc/builder.py` (`zsc build`) managing `build/manifest.json`, SHA-256 dirty detection, pre-build deletion/quarantine of `build/c/*.c` and `build/rs/*.rs`, batched `lake build Gate.<Mod1>Gate ...`, and `build/audit/<stem>.audit.md` generation.
2. Add custom-override coverage test: verify a synthetic obligation that `zs_discharge` cannot solve fails `Gate`, then passes `Gate` once a single `theorem <fn>_ob_<k>_proof` override is added to `proofs/<Module>.lean`—and fails again if `sorry` is placed in *any* theorem inside `proofs/<Module>.lean`.
- **Verification Gate:** Quarantine unit & integration tests confirming breaking `.zs` immediately deletes `build/c/<stem>.c` from disk, and clean re-build restores it; second `zsc build` run hits `manifest.json` cache in `< 50 ms`.

### Milestone 3 — `#line` C11 Source Maps & `@zs-span` Lean Annotations
1. Ensure every AST `Stmt` carries a precise `Span(line, col)` from `parser.py`.
2. Emit `#line <line> "<source.zs>"` + `@generated` SHA-256 header in `codegen_c.py` (with `--no-line-directives` opt-out) and `-- @zs-span` markers in `codegen_lean.py`.
- **Verification Gate:** Compile `build/c/frame_allocator.c` with `gcc -g -c` and verify DWARF line table (`objdump --dwarf=decodedline` / compiler diagnostic test) maps instructions and injected C compile diagnostics back to `examples/frame_allocator.zs` line numbers.

### Milestone 4 — LSP, VS Code Extension & Full Test Suite Migration
1. Update `zsc/lsp.py` and `editors/vscode-zensin/` (`proofBridge.ts`, `auditTreeView.ts`) to use `build/` + `proofs/`, single-obligation override extraction (`zensin/extractObligationOverride`), and `build/manifest.json` verification state.
2. Update `tests/test_lean_and_binary_integrity.py`, `tests/test_fuzzer_faults_and_audit.py`, and `tests/test_lsp_and_proof_sync.py` to validate the `build/` + `proofs/` pipeline and assert zero files exist under `lean/Zensin/Generated/`.
3. Rebuild `editors/vscode-zensin/out/` (`tsc -p .`) and repackage `vscode-zensin-0.1.0.vsix`.
- **Verification Gate:** Full `py -m unittest discover -s tests -v` suite + `git status` verifying zero tracked generated artifacts remain in Git and `build/` stays 100% gitignored.
