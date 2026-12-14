# `vscode-zensin` — Zensin Proving Compiler & Language Support

Two-speed proving IDE support for **Zensin (`.zs` / `.zsg`)** across VS Code, Antigravity, Cursor, and Windsurf:

1. **Speed 1 (`< 30 ms` on edit / `< 50 ms` on save):**
   - Authority-aware TextMate & LSP semantic highlighting powered by **`lsp_tokens.zs`** — an LSP 3.17 semantic-token engine written in Zensin itself and proven 100% UB-free in Lean 4 (`LspTokensProofs.lean`).
   - Instant `LL(1)` syntax, definite-assignment, and `#`/`@` reference diagnostics.
   - Obligation-aware Markdown hovers, Jump-to-Definition, Find-References, structured Outline, canonical formatting (`zsc/printer.py`), and minimal 64-bit counterexample falsification on save.
2. **Speed 2 (Authoritative Lean 4 Kernel Gate):**
   - CodeLens & `zensin-c://` Freestanding C11 preview gated strictly behind live specification freshness, `lake build`, and `Zensin.AxiomAudit` semantic LRAT certificate verification (never regex heuristics).
   - Bidirectional **`Alt+P`** navigation jumping directly between `.zs` assertions/functions and their companion `<Module>Proofs.lean` theorems (coexisting cleanly with `leanprover.lean4`).
   - Non-destructive Quick-Fix proof stub synchronization (`Zensin: Sync Companion Lean Spec & Proof Stubs`).
   - Native **Zensin Audit Surface** sidebar TreeView surfacing specification-gaming/vacuity warnings, `mem`/`ext fn` hardware trust boundaries, indirect calls, and the Lean 4 kernel axiom footprint.
