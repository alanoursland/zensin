# VS Code Language Support & Proving-IDE Extension Plan (`vscode-zensin`)

**Target Directory:** `editors/vscode-zensin/` (Thin TypeScript LSP Client + TextMate Grammar)  
**Language Server Backend:** `zsc lsp --stdio` (migrating seamlessly to `lake exe zsc-lsp` once the Lean 4 front-end replaces Python `zsc`)  
**Compatible Editors:** VS Code, Antigravity, Cursor, Windsurf (`.vsix` local install & Marketplace)

---

## 1. Core UX Philosophy: A Two-Speed Proving Loop (Zero Editor Lag)

Traditional formal-verification IDE plugins (Dafny, F*, Verus) stall on keystrokes and drown developers in brittle inline SMT timeout squiggles because proofs and operational code share the same file.

Zensin separates **operational systems code (`.zs`)** from its **companion proof suite (`*Proofs.lean`)**. The VS Code extension mirrors that separation with a **two-speed feedback loop**:

1. **Speed 1 — Instant Structural & Counterexample Loop (`< 30 ms` on edit / `< 80 ms` on save):**
   - Runs lexical, `LL(1)` syntax, definite-assignment, `#`/`@` reference-type, and contract obligation extraction on every edit.
   - Runs fast boundary & property falsification on modified functions on save: if an assertion or array index is **actually false**, `.zs` underlines the exact expression in red with a **minimal 64-bit counterexample** (e.g., `Falsified for addr = 0xFFFFFFFFFFFFF001: addr + 0x1000 wraps to 0x1`) *before* wasting seconds invoking Lean 4.
2. **Speed 2 — Authoritative Lean 4 Kernel Gate (On Save / Background `lake` Check):**
   - Invokes the **real Lean 4 kernel** (`lake build` + `#print axioms`, never regex heuristics) on the companion `<Module>Proofs.lean` file.
   - Surfaces obligation verification status gently via **function CodeLens** and **gutter icons**, while delegating interactive tactic editing inside `.lean` files to the official **`leanprover.lean4`** VS Code extension (connected via 1-keystroke `Alt+P` bidirectional jumping).

---

## 2. Architecture & Decoupled LSP Boundary

To ensure zero wasted work as Zensin transitions its front-end from the Python prototype (`zsc/`) into native **Lean 4** (`lean/Zensin/`), the TypeScript extension must contain **zero duplicated compiler or parser logic**:

```text
┌──────────────────────────────────────────────────────────┐
│  editors/vscode-zensin/ (Thin TypeScript Client <400 LOC)│
│  - TextMate Grammar (`syntaxes/zensin.tmLanguage.json`)  │
│  - Bracket / Comment Config (`language-configuration`)   │
│  - `vscode-languageclient` (stdio JSON-RPC 2.0)          │
│  - Native TreeView: "Zensin Audit Surface"               │
│  - `Alt+P` Jump Between `.zs` <-> `*Proofs.lean`         │
└────────────────────────────┬─────────────────────────────┘
                             │ JSON-RPC 2.0 (`stdin`/`stdout`)
                             │ Configurable via `zensin.server.command`
                             ▼
┌──────────────────────────────────────────────────────────┐
│  Language Server (`python -m zsc lsp` -> `lake exe zsc`) │
│  - Fast AST + `sema` diagnostics & obligation hover map  │
│  - Canonical formatter (`printer.py`: parse(print)==ast) │
│  - Falsification counterexample shrinker (`verify-lite`) │
│  - Incremental spec sync (`emit-lean`) & `lake build`    │
│  - Audit Surface JSON provider (`audit.py`)              │
└──────────────────────────────────────────────────────────┘
```

Changing `"zensin.server.command"` from `["python", "-m", "zsc", "lsp", "--stdio"]` to `["lake", "exe", "zsc-lsp", "--stdio"]` later upgrades the compiler engine without touching a single line of TypeScript.

---

## 3. Strict Vertical Milestones (Build in Order — No Skipping Ahead)

### Milestone 1 — Declarative Syntax, Authority Highlighting & Editor Ergonomics
*Goal: Immediate high-clarity reading and editing of `.zs` files with zero background process required.*

1. **Extension Manifest (`editors/vscode-zensin/package.json`):**
   - Register language `zensin` (`.zs`) and secondary macro grammar `zensin-grow` (`.zsg`).
   - Declare configuration settings:
     - `zensin.server.command`: command array launching the stdio LSP server.
     - `zensin.lean.workspacePath`: path to `lean/` directory containing `lakefile.lean` (auto-detected upward from workspace root).
     - `zensin.verifyOnSave`: `"fast-falsify"` | `"lean-kernel"` (default `"lean-kernel"` when companion `*Proofs.lean` exists).
2. **Language Configuration (`language-configuration.json`):**
   - Line comment `//`; auto-closing & surrounding pairs `{ }`, `[ ]`, `( )`.
   - Indentation rules (`increaseIndentPattern` after `{`, `decreaseIndentPattern` on `}`).
   - Folding markers for multi-line `fn`, `pred`, `while`, `if`, and header comment blocks.
3. **Authority-Aware TextMate Grammar (`syntaxes/zensin.tmLanguage.json`):**
   Derived 1-to-1 from `zsc/lexer.py` and [keywords-operators-tokens.md](keywords-operators-tokens.md), assigning distinct scopes so security reviewers spot trust boundaries immediately:
   - **Proof & Contract Gates (`keyword.control.contract.zensin`):** `must`, `where`, `invariant`, `pred`.
   - **Hardware & Memory Boundaries (`storage.modifier.external.zensin`):** `ext`, `mem`.
   - **Indirection & Mutation Sigils (`keyword.operator.reference.zensin`):** prefix `#` (address/slot ref), prefix `@` (dereference / indirect call `(@fp)(...)`), and postfix `#` in reference types (`u64#`).
   - **Core Declarations & Control Flow:** `fn`, `let`, `const`, `if`, `else`, `while`, `return`.
   - **Types & Literals:** primitive types (`u64`, `bool`), predicate-refinement types (`UpperCamelCase` after `:`), boolean literals (`true`, `false`), and 64-bit hex/binary/decimal integer literals (`0x8000_0000`, `0b1010`, `123`).
4. **Low-Ceremony Snippets (`snippets/zensin.code-snippets`):**
   - `fn`, `fnw` (`fn ... where (...)`), `pred`, `mem`, `ext`, `whilei` (`while ... invariant (...)`).
5. **Milestone 1 Verification Gate:**
   - Automated grammar snapshot test tokenizing all `examples/*.zs` files with zero broken scopes, plus `npx @vscode/vsce package` producing an installable `vscode-zensin-0.1.0.vsix`.

---

### Milestone 2 — Sub-30ms Core LSP (`zsc lsp`): Diagnostics, Hover Obligations, Goto & Canonical Format
*Goal: Instant compiler intelligence inside `.zs` files using a dependency-free Python JSON-RPC 2.0 stdio loop (`zsc/lsp.py`).*

1. **Live Diagnostics (`textDocument/didOpen`, `didChange`):**
   - Map `LexError`, `ParseError`, and `SemanticError` (`Span(line, col)`) to LSP `Diagnostic` ranges (`0`-indexed UTF-16 positions).
   - Report definite-assignment errors, `#`/`@` reference mismatches, unknown identifiers, and indirect-call syntax hints (`"Ambiguous prefix @f(x); write (@f)(x) to call through reference"`).
2. **Obligation-Aware Hover (`textDocument/hover`):**
   - **On `fn` name:** Renders a clean Markdown contract card:
     - Signature, `Assumes` (expanded parameter `pred`s + `where` clauses), `Guarantees` (expanded return `pred`), memory footprint (`reads/writes: frame_bitmap`), `ext fn` dependencies, and extracted obligation count.
   - **On `pred` type annotation (e.g., `frame_idx: ValidFrameIndex`):** Expands the predicate definition inline (`pred ValidFrameIndex(idx: u64) := idx < 256`).
   - **On `must(...)`, `mem[idx]`, `<<` / `>>`, `/` / `%`, or function calls:** Displays the exact extracted **Proof Obligation ID(s)** and path assumptions at that span (e.g., `alloc_specific_frame_ob_2 [UB_BOUNDS]: word_idx < 4`).
3. **Navigation & Outline (`textDocument/definition`, `textDocument/documentSymbol`, `textDocument/references`):**
   - Jump-to-definition and Find-References across `const`, `mem`, `pred`, `fn`, `ext fn`, parameters, and local `let` bindings.
   - Structured Outline tree grouping `Constants`, `Memory Regions`, `Predicates`, `External Hardware Hooks`, and `Functions`.
4. **Canonical Format-on-Save (`textDocument/formatting`):**
   - Backed directly by `zsc/printer.py` (whose round-trip AST invariance `parse(print_program(ast)) == ast` is already Csmith-tested).
5. **Semantic Tokens (`textDocument/semanticTokens/full`):**
   - Distinguish `ext fn` calls (privileged hardware boundary crossings), global `mem` array accesses, and `u64#` reference variables from ordinary pure locals.
6. **Milestone 2 Verification Gate:**
   - Headless Python `pytest` LSP integration suite sending real `Content-Length` JSON-RPC frames over pipes (`initialize`, `didOpen`, `hover`, `definition`, `formatting`, syntax-error `didChange`) and asserting sub-50ms round-trip responses.

---

### Milestone 3 — Companion `.zs` $\leftrightarrow$ `Proofs.lean` Bridge & Real Lean 4 Kernel Gate
*Goal: Connect `.zs` editing directly to real Lean 4 kernel verification (`lake build` + `#print axioms`) and effortless cross-file proof authoring.*

1. **On-Save Two-Stage Verification Pipeline (`textDocument/didSave`):**
   - **Stage A (50 ms Falsification Pre-Check):** Run `verify-lite` / boundary falsification on functions touched since last save. Any falsified obligation immediately publishes an `Error`-severity LSP diagnostic on the offending `.zs` span with the shrunk counterexample assignment—halting before `lake build`.
   - **Stage B (Asynchronous Real Lean 4 Kernel Gate):** Locate companion `lean/Zensin/Generated/<Module>.lean` and `<Module>Proofs.lean`. Regenerate `<Module>.lean` spec if AST obligations changed, then run `audit_lean_proof_file` (`lake build` + `#print axioms`) asynchronously in a background worker (cancelling stale runs on rapid saves).
   - **Strict Truth Rule:** A function or module is marked `Verified` **if and only if** the real Lean 4 kernel exits `0` with zero `sorryAx` and zero unauthorized axioms. If `lake` fails on `theorem foo_ob_3_proof`, parse the failing theorem name from Lean's diagnostic output and place a clickable warning diagnostic directly on `foo`'s `ob_3` span in `.zs`!
2. **Non-Destructive Proof-Stub Synchronization (`emit-lean --sync-proofs`):**
   - Add an incremental `--sync-proofs` mode to `codegen_lean.py` (exposed as a VS Code Quick Fix `Ctrl+.` and command `"Zensin: Sync Companion Lean Spec & Proof Stubs"`):
     - Preserves all existing custom user tactic proofs and helper lemmas in `<Module>Proofs.lean`!
     - Appends `zs_discharge` theorem stubs *only* for newly added obligation IDs and updates `ProofSuite` constructor fields cleanly.
3. **CodeLens & Bidirectional `Alt+P` (`zensin.switchSourceProof`) Navigation:**
   - **Function CodeLens in `.zs`:**
     - `✓ 6/6 Lean Kernel Verified  |  Go to FrameAllocatorProofs.lean  |  Preview Verified C11`
     - `⚠ 1/6 Obligation Unproven (ob_3)  |  Jump to Failing Theorem`
   - **`Alt+P` on a `.zs` line:** Resolves the nearest enclosing `must(...)` / UB expression (or `fn`) to `<fn>_ob_<k>_proof` and opens `<Module>Proofs.lean` with the cursor right on that theorem (where the official `leanprover.lean4` extension immediately opens the Lean InfoView goal state!).
   - **`Alt+P` inside `*Proofs.lean`:** Parses the `Discharges [<KIND>] (line:col)` doc-comment or theorem name and jumps straight back to the exact line and column in `.zs`.
4. **Read-Only Verified C11 Virtual Document (`zensin-c://` URI Scheme):**
   - Clicking `Preview Verified C11` opens a live side-by-side read-only virtual tab showing the `must`-erased Freestanding C11 emitted for that module (refusing to strip the `[UNVERIFIED PREVIEW]` banner until the Lean 4 kernel gate is green).

---

### Milestone 4 — Native "Zensin Audit Surface" Sidebar TreeView
*Goal: Give human reviewers the 30-second anti-specification-gaming overview right inside VS Code's sidebar.*

Implement a native VS Code `TreeDataProvider` (`ZensinAuditTreeProvider`, zero custom HTML/JS bundle bloat) populated by a custom LSP request `zensin/auditSurface`:
1. **Specification Predicates (`pred`):** Lists each predicate with a green check or high-visibility `⚠ SPEC-GAMING (100% True)` / `⚠ VACUOUS (100% False)` badge; clicking jumps to the `pred` declaration.
2. **Hardware & Memory Trust Boundaries:** Lists every `mem name[N]` region and `ext fn` (showing caller `Requires` vs. `Hardware Axiom` postconditions).
3. **Indirect Control Flow:** Lists every `(@fn_ref)(...)` dynamic dispatch site (`"0 — 100% static call graph"` when empty).
4. **Contracts & Lean 4 Kernel Axiom Footprint:** Lists per-function obligation counts and the exact `#print axioms verified_module` kernel certificate.

---

## 4. Explicit Anti-Sprawl Guardrails (For Engineers & Autonomous Agents)

1. **NO Duplicate Parser in TypeScript:** Never write a `.zs` lexer, parser, or VC extractor in TypeScript. All AST, semantic, formatting, and Lean-kernel logic stays behind the `stdio` LSP boundary so CLI (`zsc` / `lake exe`) and IDE behave identically.
2. **NO Fake Green Checkmarks:** Never mark an obligation "Verified" in CodeLens or the Audit TreeView based on `verify-lite` alone or regex scanning `.lean` text—distinguish `"Pre-checked (algebraic)"` vs. `"Lean 4 Kernel Verified (.olean + #print axioms)"` explicitly.
3. **NO Custom Webview Dashboards Before Milestones 1–3 Ship:** Use native VS Code primitives (`Diagnostics`, `Hover`, `CodeLens`, `CodeAction`, `TextDocumentContentProvider`, `TreeView`). Do not build React/HTML Webview apps.
4. **Coexist Cleanly With `leanprover.lean4`:** Register file associations **only** for `.zs` (and `.zsg`), never hijacking `.lean` language registration—only register the lightweight `Alt+P` return-jump command inside `*Proofs.lean` buffers.

---

## 5. Proposed File Tree (`editors/vscode-zensin/`)

```text
zensin/
├── zsc/
│   └── lsp.py                                # Dependency-free JSON-RPC 2.0 stdio Language Server
├── tests/
│   └── test_lsp_and_proof_sync.py            # Headless JSON-RPC pipe + incremental `--sync-proofs` tests
└── editors/
    └── vscode-zensin/
        ├── package.json                      # Extension manifest, commands, settings, keybindings (`Alt+P`)
        ├── tsconfig.json
        ├── language-configuration.json       # Comments, brackets, indentation, folding
        ├── syntaxes/
        │   └── zensin.tmLanguage.json        # Authority-aware TextMate grammar for `.zs`
        ├── snippets/
        │   └── zensin.code-snippets          # Core `.zs` declaration & loop-invariant snippets
        └── src/
            ├── extension.ts                  # `LanguageClient` lifecycle & `zensin-c://` preview provider
            ├── proofBridge.ts                # Bidirectional `.zs` <-> `*Proofs.lean` (`Alt+P`) jumper
            └── auditTreeView.ts              # Native VS Code `TreeDataProvider` for Audit Surface
```
