# `vscode-zensin` — Zensin Proving Compiler & Language Support

Two-speed proving IDE support for **Zensin (`.zs` / `.zsg`)** across VS Code, Antigravity, Cursor, and Windsurf:

1. **Speed 1 (`< 30 ms` on edit / `< 50 ms` on save):**
   - Authority-aware TextMate & LSP semantic highlighting powered by **`lsp_tokens.zs`** — an LSP 3.17 semantic-token engine written in Zensin itself and proven 100% UB-free in Lean 4 (`Gate.LspTokensGate`).
   - Instant `LL(1)` syntax, definite-assignment, and `#`/`@` reference diagnostics.
   - Obligation-aware Markdown hovers, Jump-to-Definition, Find-References, structured Outline, canonical formatting (`zsc/printer.py`), and minimal 64-bit counterexample falsification on save.
2. **Speed 2 (Authoritative Lean 4 Kernel Gate):**
   - CodeLens & `zensin-c://` Freestanding C11 preview gated strictly behind live specification freshness, `lake build`, and `Zensin.AxiomAudit` semantic LRAT certificate verification (never regex heuristics).
   - Bidirectional **`Alt+P`** navigation jumping directly between `.zs` assertions/functions and their companion `<Module>Proofs.lean` theorems (coexisting cleanly with `leanprover.lean4`).
   - Non-destructive Quick-Fix proof stub synchronization (`Zensin: Sync Companion Lean Spec & Proof Stubs`).
   - Native **Zensin Audit Surface** sidebar TreeView surfacing specification-gaming/vacuity warnings, `mem`/`ext fn` hardware trust boundaries, indirect calls, and the Lean 4 kernel axiom footprint.

## Standalone server

Run these commands from the repository root with the pinned Lean toolchain, a native C11 compiler, Python 3.9+ and Node.js with WASI Preview 1 support.

```sh
python -X utf8 editors/vscode-zensin/scripts/build_lsp.py
python -X utf8 -m unittest discover -s tests -p test_compiled_lsp.py -v
```

The build creates `build/lsp/zensin-lsp.exe` on Windows (`zensin-lsp` on Unix), `zensin-lsp.wasm` and a `verified.json` report. Both servers use LSP Content-Length framing on binary stdin and stdout. There is no Python or Lean process at runtime.

* To launch the native binary in VS Code, set `"zensin.server.command": ["E:/Projects/zensin/build/lsp/zensin-lsp.exe", "--stdio"]`, substituting your absolute path.
* To bundle WASI, build the server first, then run `npm ci` and `npm run compile` in this directory. Clear any command override and set `"zensin.server.mode": "standalone"`. Reload the window after changing settings. The WASI host grants the module only stdin, stdout and exit.
* The default `"proving"` mode uses the Python language server for compiler diagnostics, filesystem imports, proof commands, audit views and verified C previews.

The standalone server supports initialization, shutdown and exit, full-text open/change/save/close, diagnostics, semantic tokens, hover, completion, document symbols, definition, references and formatting. Navigation uses lexical names across open documents. Diagnostics cover common incomplete edits, including unbalanced delimiters and comments, missing names and expressions, and simple uninitialized returns. Text positions use UTF-16. Stale revisions and incremental edits are ignored.

### Limits and recovery

| Resource | Bound | At the limit |
| --- | ---: | --- |
| Input chunk | 4,096 bytes | Frames may cross any number of reads. |
| Header and body | 1,024 bytes and 524,288 bytes | Invalid lengths and malformed frames produce a parse error. A truncated frame at EOF exits with status 1. |
| JSON | 64 nested containers, 8,191 nodes including keys | Excess nesting or nodes produce a parse error. |
| Documents | 8 open, 65,536 UTF-16 units each | An oversized update invalidates the old snapshot and publishes a capacity diagnostic. |
| URI and request ID | 1,024 units each | Overlong URIs are ignored on notification. Invalid IDs produce a request error. |
| Semantic tokens | 8,192 per document | The index contains the first 8,192 tokens. Formatting skips a saturated index. |
| Output | 2 MiB including 32 reserved header bytes | An oversized result is replaced with an error before sending the frame. |

### Verification boundary

The [builder](scripts/build_lsp.py) forces the Lean gate on [the entry module](lsp_server.zs) and its imports, checks the [static ASCII pool](scripts/lsp_literals.py), then compiles the resulting C for both targets. Regenerate the pool with `python scripts/lsp_literals.py` in this directory after editing the protocol strings. All parsing, document storage, requests, and response serialization run in Zensin. The [C adapter](stdio.c) implements the two byte-slice contracts and the read pump.

The six modules have 160 generated obligations, including indexing, byte-slice extents, shifts and division. [The Lean proofs](../../proofs/LspServer.lean) also check the generated writer, packet reader, decoded-unit store and the fact that retrying the input step requires a nonempty read. The [control checker](scripts/check_lsp.lean) parses the same imports, requires direct acyclic calls and checks a positive guard and an immediate decrement on every literal loop budget. It rejects other accesses to the counter, including address-taking.

For the extracted control plan with weight `W`, every path is finite and a stream of `N` bytes costs at most `(N + 1) * W` abstract steps. The bound deliberately includes paths skipped by early returns. It is conservative and gives no wall-clock latency guarantee. A live server can keep waiting for new input. This argument trusts the source-to-plan extraction, the compiler and linker, and the host to respect the slice contracts and return from I/O. It does not prove machine-code equivalence or completeness of the editor diagnostics.
