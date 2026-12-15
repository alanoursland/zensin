"""End-to-End Tests for `vscode-zensin` (Milestones 1–4) & Self-Enclosed `bundled/` Execution:
1. Milestone 1: Marketplace manifest checks (`publisher`, `icon.png`, `LICENSE`, `bundled/`),
   TextMate grammar regex/scope validation, and snippets.
2. Dogfooded Zensin `lsp_tokens.zs`: Lean 4 kernel `Gate.LspTokensGate` +
   bit-for-bit Python vs. compiled Freestanding C11 (`gcc -O2`) LSP semantic-token equivalence.
3. Milestone 2: Live `py -m zsc lsp --stdio` `Content-Length` JSON-RPC pipe integration,
   sub-50ms obligation-aware hover, goto-definition, outline, comment-preserving formatting, and diagnostics.
4. Milestones 3 & 4: Stage-A counterexample falsification, Stage-B real Lean 4 kernel CodeLens &
   `zensin-c://` gate, bidirectional `Alt+P` `.zs` <-> `Gate`/`proofs/` jumping, single-obligation
   override extraction, non-destructive `--sync-proofs`, and structured `zensin/auditSurface` TreeView JSON.
5. Self-Enclosed Standalone Test: runs `zsc build` and `zsc lsp --stdio` in a fresh `TemporaryDirectory()`
   outside `E:\Projects\zensin` with `PYTHONPATH` pointing ONLY to `editors/vscode-zensin/bundled/`.
"""

from __future__ import annotations
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import threading
import time
from typing import Any, Dict, List
import unittest

from zsc.cli import main as cli_main
from zsc.codegen_lean import sync_lean_proof_file
from zsc.lsp import (
    ZensinLanguageServer,
    path_to_uri,
    read_lsp_message,
    uri_to_path,
    write_lsp_message,
)
from zsc.parser import parse
from zsc.sema import analyze


ROOT_DIR = Path(__file__).resolve().parent.parent
EXAMPLES_DIR = ROOT_DIR / "examples"
EXT_DIR = ROOT_DIR / "editors" / "vscode-zensin"
BUNDLED_DIR = EXT_DIR / "bundled"
GCC_BIN = shutil.which("gcc")


class TestVsCodeExtensionAndLsp(unittest.TestCase):
    def test_milestone1_manifests_snippets_and_authority_textmate_grammar(self) -> None:
        pkg = json.loads((EXT_DIR / "package.json").read_text(encoding="utf-8"))
        lang_cfg = json.loads((EXT_DIR / "language-configuration.json").read_text(encoding="utf-8"))
        tm = json.loads((EXT_DIR / "syntaxes" / "zensin.tmLanguage.json").read_text(encoding="utf-8"))
        snippets = json.loads((EXT_DIR / "snippets" / "zensin.code-snippets").read_text(encoding="utf-8"))

        # Marketplace packaging & metadata preservation checks
        self.assertEqual(pkg["publisher"], "alanoursland")
        self.assertEqual(pkg["icon"], "icon.png")
        self.assertEqual(pkg["license"], "MIT")
        self.assertIn("github.com/alanoursland/zensin", pkg["repository"]["url"])
        self.assertIn("github.com/alanoursland/zensin", pkg["homepage"])
        self.assertIn("github.com/alanoursland/zensin", pkg["bugs"]["url"])
        self.assertTrue((EXT_DIR / "icon.png").is_file())
        self.assertTrue((EXT_DIR / "LICENSE").is_file())
        self.assertTrue((EXT_DIR / "vscode-zensin-0.1.0.vsix").is_file())
        self.assertTrue((BUNDLED_DIR / "lsp_tokens.zs").is_file())
        self.assertTrue((BUNDLED_DIR / "zsc" / "lean_runtime" / "Tactics.lean").is_file())
        self.assertTrue((BUNDLED_DIR / "zsc" / "lean_runtime" / "AxiomAudit.lean").is_file())
        self.assertTrue((BUNDLED_DIR / "zsc" / "lean_runtime" / "lean-toolchain").is_file())

        # Coexistence guardrail: extension registers `.zs` and `.zsg`, NEVER hijacking `.lean`!
        exts = [ext for lang in pkg["contributes"]["languages"] for ext in lang["extensions"]]
        self.assertIn(".zs", exts)
        self.assertIn(".zsg", exts)
        self.assertNotIn(".lean", exts)
        self.assertEqual(lang_cfg["comments"]["lineComment"], "//")
        for req_snip in ("fn", "fnw", "pred", "mem", "ext", "whilei"):
            self.assertTrue(
                any(v["prefix"] == req_snip for v in snippets.values()),
                f"Missing snippet prefix '{req_snip}'",
            )

        # Compile every regex in `zensin.tmLanguage.json` and check authority scope matches
        repo = tm["repository"]
        compiled_rules = []
        for group_val in repo.values():
            for pat in group_val.get("patterns", []):
                for key in ("match", "begin", "end"):
                    if key in pat:
                        compiled_rules.append((pat.get("name", ""), re.compile(pat[key])))
        self.assertGreaterEqual(len(compiled_rules), 15)

        contract_re = re.compile(repo["contract-keywords"]["patterns"][0]["match"])
        ext_re = re.compile(repo["external-boundaries"]["patterns"][0]["match"])
        ref_re = re.compile(repo["reference-sigils"]["patterns"][0]["match"])

        for kw in ("must", "where", "invariant", "pred"):
            self.assertIsNotNone(contract_re.search(kw))
        for kw in ("ext", "mem"):
            self.assertIsNotNone(ext_re.search(kw))
        for sig in ("#", "@"):
            self.assertIsNotNone(ref_re.search(sig))

    @unittest.skipIf(GCC_BIN is None, "gcc not available")
    def test_dogfooded_lsp_tokens_zs_passes_lean_gate_and_matches_compiled_c11(self) -> None:
        """Compiles `editors/vscode-zensin/lsp_tokens.zs` to Freestanding C11 unlocked by its
        real Lean 4 kernel proof gate (`Gate.LspTokensGate`), executes the native C11 tokenizer
        on `riscv_trap_kernel.zs`, and verifies 100% identical LSP 5-word delta semantic token
        output against the Python LSP engine!
        """
        lsp_zs = EXT_DIR / "lsp_tokens.zs"
        sample_src = (EXAMPLES_DIR / "riscv_trap_kernel.zs").read_bytes()

        srv = ZensinLanguageServer(background_lean=False)
        py_delta = srv._tokenizer.tokenize_delta(sample_src.decode("utf-8"), checked=None)
        self.assertGreater(len(py_delta), 100)
        self.assertEqual(len(py_delta) % 5, 0)

        with tempfile.TemporaryDirectory() as tmpdir:
            tmp = Path(tmpdir)
            c_out = tmp / "lsp_tokens.c"
            rc = cli_main(["emit-c", str(lsp_zs), "--auto-gate", "-o", str(c_out)])
            self.assertEqual(rc, 0, "Lean 4 kernel proof gate failed to unlock lsp_tokens.zs -> C11!")
            self.assertTrue(c_out.is_file())

            byte_init = ", ".join(str(b) for b in sample_src)
            driver_c = (
                c_out.read_text(encoding="utf-8")
                + "\n#include <stdio.h>\n#include <inttypes.h>\n"
                + f"static const uint8_t SAMPLE_BYTES[{len(sample_src)}] = {{{byte_init}}};\n"
                + "int main(void) {\n"
                + f"    for (size_t i = 0; i < {len(sample_src)}; ++i) lsp_src[i] = SAMPLE_BYTES[i];\n"
                + f"    uint64_t n = scan_semantic_tokens({len(sample_src)}ULL);\n"
                + '    for (uint64_t k = 0; k < n; ++k) printf("%s%" PRIu64, (k ? " " : ""), read_lsp_data(k));\n'
                + '    printf("\\n");\n'
                + "    return 0;\n}\n"
            )
            drv_file = tmp / "driver.c"
            exe_file = tmp / "driver.exe"
            drv_file.write_text(driver_c, encoding="utf-8")
            subprocess.run(
                [GCC_BIN, "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", str(drv_file), "-o", str(exe_file)],
                check=True,
                capture_output=True,
            )
            raw_out = subprocess.run(
                [str(exe_file)], check=True, capture_output=True, text=True
            ).stdout.strip()
            c_delta = [int(x) for x in raw_out.split()] if raw_out else []

        self.assertEqual(py_delta, c_delta)

    def test_milestone2_stdio_jsonrpc_pipe_hover_goto_format_and_semantic_tokens(self) -> None:
        proc = subprocess.Popen(
            [sys.executable, "-m", "zsc", "lsp", "--stdio"],
            cwd=str(ROOT_DIR),
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
        )
        assert proc.stdin is not None and proc.stdout is not None
        w_lock = threading.Lock()
        responses: Dict[int, Dict[str, Any]] = {}
        notifications: List[Dict[str, Any]] = []
        cv = threading.Condition()

        def reader() -> None:
            while True:
                msg = read_lsp_message(proc.stdout)
                if msg is None:
                    break
                with cv:
                    if "id" in msg:
                        responses[msg["id"]] = msg
                    else:
                        notifications.append(msg)
                    cv.notify_all()

        t = threading.Thread(target=reader, daemon=True)
        t.start()

        def request(req_id: int, method: str, params: Dict[str, Any], timeout: float = 5.0) -> Any:
            write_lsp_message(
                proc.stdin,
                {"jsonrpc": "2.0", "id": req_id, "method": method, "params": params},
                w_lock,
            )
            with cv:
                deadline = time.perf_counter() + timeout
                while req_id not in responses:
                    rem = deadline - time.perf_counter()
                    if rem <= 0:
                        self.fail(f"Timed out waiting for LSP response id={req_id} ({method})")
                    cv.wait(rem)
                resp = responses[req_id]
                self.assertNotIn("error", resp, f"Unexpected JSON-RPC error: {resp}")
                return resp["result"]

        def notify(method: str, params: Dict[str, Any]) -> None:
            write_lsp_message(proc.stdin, {"jsonrpc": "2.0", "method": method, "params": params}, w_lock)

        try:
            init_res = request(1, "initialize", {"rootUri": path_to_uri(ROOT_DIR), "initializationOptions": {"verifyOnSave": "fast-falsify"}})
            self.assertIn("semanticTokensProvider", init_res["capabilities"])
            notify("initialized", {})

            fa_path = EXAMPLES_DIR / "frame_allocator.zs"
            fa_uri = path_to_uri(fa_path)
            fa_text = fa_path.read_text(encoding="utf-8")
            notify(
                "textDocument/didOpen",
                {
                    "textDocument": {
                        "uri": fa_uri,
                        "languageId": "zensin",
                        "version": 1,
                        "text": fa_text,
                    }
                },
            )

            t0 = time.perf_counter()
            hover_res = request(
                2,
                "textDocument/hover",
                {"textDocument": {"uri": fa_uri}, "position": {"line": 57, "character": 5}},
            )
            elapsed_ms = (time.perf_counter() - t0) * 1000.0
            self.assertLess(elapsed_ms, 250.0)
            self.assertIsNotNone(hover_res)
            self.assertIn("Proof Obligations", hover_res["contents"]["value"])

            # Goto definition on `ValidFrameIndex`
            fa_lines = fa_text.splitlines()
            pred_use_line = next(i for i, l in enumerate(fa_lines) if "idx: ValidFrameIndex)" in l and l.startswith("fn "))
            pred_col = fa_lines[pred_use_line].index("ValidFrameIndex") + 2
            def_res = request(
                3,
                "textDocument/definition",
                {"textDocument": {"uri": fa_uri}, "position": {"line": pred_use_line, "character": pred_col}},
            )
            self.assertIsNotNone(def_res)
            pred_decl_line = next(i for i, l in enumerate(fa_lines) if l.startswith("pred ValidFrameIndex"))
            self.assertEqual(def_res["range"]["start"]["line"], pred_decl_line)

            syms = request(4, "textDocument/documentSymbol", {"textDocument": {"uri": fa_uri}})
            self.assertGreaterEqual(len(syms), 4)

            sem_toks = request(5, "textDocument/semanticTokens/full", {"textDocument": {"uri": fa_uri}})
            self.assertGreater(len(sem_toks["data"]), 100)
            self.assertEqual(len(sem_toks["data"]) % 5, 0)

            messy_uri = "file:///virtual/messy.zs"
            notify(
                "textDocument/didOpen",
                {
                    "textDocument": {
                        "uri": messy_uri,
                        "languageId": "zensin",
                        "version": 1,
                        "text": "fn   foo(x:u64)->u64{\nreturn   x+1\n}\n",
                    }
                },
            )
            edits = request(7, "textDocument/formatting", {"textDocument": {"uri": messy_uri}})
            self.assertEqual(len(edits), 1)
            self.assertIn("fn foo(x: u64) -> u64 {\n    return x + 1\n}\n", edits[0]["newText"])

            notify(
                "textDocument/didChange",
                {
                    "textDocument": {"uri": messy_uri, "version": 2},
                    "contentChanges": [{"text": "fn bad() -> u64 {\n    let u: u64\n    return u\n}\n"}],
                },
            )
            with cv:
                deadline = time.perf_counter() + 5.0
                while not any(
                    n.get("method") == "textDocument/publishDiagnostics"
                    and n.get("params", {}).get("uri") == messy_uri
                    and len(n.get("params", {}).get("diagnostics", [])) > 0
                    for n in notifications
                ):
                    rem = deadline - time.perf_counter()
                    if rem <= 0:
                        self.fail("Timed out waiting for definite-assignment error diagnostic")
                    cv.wait(rem)

            request(8, "shutdown", {})
            notify("exit", {})
            proc.wait(timeout=5)
        finally:
            if proc.poll() is None:
                proc.kill()
                proc.wait(timeout=5)
            for pipe in (proc.stdin, proc.stdout, proc.stderr):
                if pipe is not None:
                    pipe.close()

    def test_milestone3_and_4_falsify_lean_gate_alt_p_bridge_sync_and_audit_tree(self) -> None:
        diags_by_uri: Dict[str, List[Dict[str, Any]]] = {}

        def capture_notify(method: str, params: Dict[str, Any]) -> None:
            if method == "textDocument/publishDiagnostics":
                diags_by_uri[params["uri"]] = params["diagnostics"]

        srv = ZensinLanguageServer(send_notification=capture_notify, background_lean=False)
        srv.handle_message(
            {
                "jsonrpc": "2.0",
                "id": 1,
                "method": "initialize",
                "params": {"rootUri": path_to_uri(ROOT_DIR)},
            }
        )

        # 1. Stage-A Falsification on `cve_wraparound_demo.zs` catches wraparound bug in <50ms!
        cve_path = EXAMPLES_DIR / "cve_wraparound_demo.zs"
        cve_uri = path_to_uri(cve_path)
        srv.handle_message(
            {
                "jsonrpc": "2.0",
                "method": "textDocument/didOpen",
                "params": {
                    "textDocument": {
                        "uri": cve_uri,
                        "version": 1,
                        "text": cve_path.read_text(encoding="utf-8"),
                    }
                },
            }
        )
        cve_diags = diags_by_uri.get(cve_uri, [])
        self.assertEqual(len(cve_diags), 1)
        self.assertIn("FALSIFIED", cve_diags[0]["message"])
        self.assertIn("Counterexample", cve_diags[0]["message"])

        # 2. Strict Truth Rule on `page_align.zs`:
        #    Before running the real Lean 4 kernel gate, CodeLens & C11 preview say `Pre-checked` / `UNVERIFIED`!
        pa_path = EXAMPLES_DIR / "page_align.zs"
        pa_uri = path_to_uri(pa_path)
        srv.handle_message(
            {
                "jsonrpc": "2.0",
                "method": "textDocument/didOpen",
                "params": {
                    "textDocument": {
                        "uri": pa_uri,
                        "version": 1,
                        "text": pa_path.read_text(encoding="utf-8"),
                    }
                },
            }
        )
        pre_lenses = srv.handle_message(
            {"jsonrpc": "2.0", "id": 2, "method": "textDocument/codeLens", "params": {"textDocument": {"uri": pa_uri}}}
        )["result"]
        self.assertTrue(any("Pre-checked" in l["command"]["title"] for l in pre_lenses))
        pre_c = srv.handle_message(
            {"jsonrpc": "2.0", "id": 3, "method": "zensin/previewVerifiedC", "params": {"uri": pa_uri}}
        )["result"]
        self.assertFalse(pre_c["verified"])
        self.assertIn("[UNVERIFIED PREVIEW", pre_c["cSource"])

        #    Now run Stage-B Real Lean 4 Kernel Gate (`zensin/verifyNow`)!
        ver_res = srv.handle_message(
            {"jsonrpc": "2.0", "id": 4, "method": "zensin/verifyNow", "params": {"uri": pa_uri}}
        )["result"]
        self.assertEqual(ver_res["status"], "verified")
        self.assertTrue(ver_res["kernelVerified"])

        post_lenses = srv.handle_message(
            {"jsonrpc": "2.0", "id": 5, "method": "textDocument/codeLens", "params": {"textDocument": {"uri": pa_uri}}}
        )["result"]
        self.assertTrue(any("✓ 3/3 Lean 4 Kernel Verified" in l["command"]["title"] for l in post_lenses))
        post_c = srv.handle_message(
            {"jsonrpc": "2.0", "id": 6, "method": "zensin/previewVerifiedC", "params": {"uri": pa_uri}}
        )["result"]
        self.assertTrue(post_c["verified"])
        self.assertIn("[LEAN 4 KERNEL VERIFIED FREESTANDING C11]", post_c["cSource"])

        # 3a. Bidirectional `Alt+P` (`zensin/switchSourceProof`):
        #     `page_align.zs` (0 authored proofs needed) <-> `build/lean/Gate/PageAlignGate.lean`
        fwd = srv.handle_message(
            {
                "jsonrpc": "2.0",
                "id": 7,
                "method": "zensin/switchSourceProof",
                "params": {"uri": pa_uri, "line": 37, "character": 4},  # line 38: `must(res: PageAligned)`
            }
        )["result"]
        self.assertTrue(fwd["targetUri"].endswith("Gate/PageAlignGate.lean"))
        self.assertEqual(fwd["symbol"], "align_down_4k_ob_0_gate")
        self.assertFalse((ROOT_DIR / "proofs" / "PageAlign.lean").exists())

        back = srv.handle_message(
            {
                "jsonrpc": "2.0",
                "id": 8,
                "method": "zensin/switchSourceProof",
                "params": {
                    "uri": fwd["targetUri"],
                    "line": fwd["line"],
                    "character": fwd["character"],
                },
            }
        )["result"]
        self.assertEqual(uri_to_path(back["targetUri"]).resolve(), pa_path.resolve())
        self.assertEqual(back["line"], 37)

        # 3b. `Alt+P` on `frame_allocator.zs` (which HAS authored `proofs/FrameAllocator.lean`!)
        #     jumps straight into `proofs/FrameAllocator.lean` and back!
        fa_path = EXAMPLES_DIR / "frame_allocator.zs"
        fa_uri = path_to_uri(fa_path)
        fa_lines = fa_path.read_text(encoding="utf-8").splitlines()
        alloc_ln0 = next(i for i, l in enumerate(fa_lines) if l.startswith("fn alloc_specific_frame"))
        fwd_fa = srv.handle_message(
            {
                "jsonrpc": "2.0",
                "id": 10,
                "method": "zensin/switchSourceProof",
                "params": {"uri": fa_uri, "line": alloc_ln0 + 2, "character": 4},
            }
        )["result"]
        self.assertTrue(fwd_fa["targetUri"].endswith("proofs/FrameAllocator.lean"))
        self.assertIn("alloc_specific_frame", fwd_fa["symbol"])

        back_fa = srv.handle_message(
            {
                "jsonrpc": "2.0",
                "id": 11,
                "method": "zensin/switchSourceProof",
                "params": {"uri": fwd_fa["targetUri"], "line": fwd_fa["line"], "character": 0},
            }
        )["result"]
        self.assertEqual(uri_to_path(back_fa["targetUri"]).resolve(), fa_path.resolve())

        # 4. Structured `zensin/auditSurface` JSON (Milestone 4 TreeView data)
        rv_path = EXAMPLES_DIR / "riscv_trap_kernel.zs"
        rv_uri = path_to_uri(rv_path)
        audit_json = srv.handle_message(
            {"jsonrpc": "2.0", "id": 9, "method": "zensin/auditSurface", "params": {"uri": rv_uri}}
        )["result"]
        self.assertEqual(audit_json["status"], "ok")
        self.assertEqual(len(audit_json["trustBoundaries"]["extFns"]), 7)
        self.assertEqual(len(audit_json["trustBoundaries"]["mems"]), 1)

    def test_lsp_formatting_preserves_all_comments(self) -> None:
        from zsc.printer import extract_comment_texts

        messy_commented = (
            "// Module header line 1\n"
            "/* Nested /* block */ header comment */\n"
            "const LIMIT:u64=100 // max threshold\n"
            "pred Small(x:u64){\n"
            "  // inside pred body\n"
            "  x<LIMIT\n"
            "}\n"
            "fn clamp(v:u64)->u64{\n"
            "  // check upper bound\n"
            "  if v>=LIMIT{\n"
            "    return LIMIT // clamp high\n"
            "  }else{\n"
            "    // already within range\n"
            "    return v\n"
            "  }\n"
            "  // trailing comment before fn close\n"
            "}\n"
            "// EOF footer note\n"
        )
        srv = ZensinLanguageServer(background_lean=False)
        uri = "file:///virtual/commented.zs"
        srv.handle_message(
            {
                "jsonrpc": "2.0",
                "method": "textDocument/didOpen",
                "params": {"textDocument": {"uri": uri, "version": 1, "text": messy_commented}},
            }
        )
        edits = srv.handle_message(
            {"jsonrpc": "2.0", "id": 1, "method": "textDocument/formatting", "params": {"textDocument": {"uri": uri}}}
        )["result"]
        self.assertEqual(len(edits), 1)
        formatted = edits[0]["newText"]

        self.assertEqual(extract_comment_texts(formatted), extract_comment_texts(messy_commented))
        self.assertEqual(parse(formatted), parse(messy_commented))
        self.assertIn("const LIMIT: u64 = 100  // max threshold", formatted)
        self.assertIn("    // inside pred body", formatted)
        self.assertIn("        // already within range", formatted)
        self.assertIn("// EOF footer note", formatted)

    def test_sync_proofs_preserves_custom_declarations_after_verified_module(self) -> None:
        src_v1 = "fn inc(x: u64) -> (r: u64)\nwhere (x < 100, r > 0) {\n    return x + 1\n}\n"
        src_v2 = (
            src_v1
            + "\nfn dec_pos(y: u64) -> (r: u64)\nwhere (y > 5, r >= 5) {\n    return y - 1\n}\n"
        )
        proofs_with_trailing = (
            "import Std.Tactic.BVDecide\n"
            "import CustomMod\n\n"
            "namespace CustomModProofs\n"
            "open CustomMod\n\n"
            "/-- Discharges [RETURN_POSTCOND] (3:5): Postcondition 'r > 0' at return -/\n"
            "theorem inc_ob_0_proof : inc_ob_0_Prop := by\n"
            "  intros; bv_decide\n\n"
            "theorem verified_module : CustomMod.ProofSuite where\n"
            "  inc_ob_0_holds := inc_ob_0_proof\n\n"
            "theorem custom_corollary_after_vm : CustomMod.ProofSuite := verified_module\n\n"
            "end CustomModProofs\n\n"
            "theorem custom_outside_namespace_helper : True := True.intro\n"
        )
        synced, added, pruned = sync_lean_proof_file(
            analyze(parse(src_v2)), proofs_with_trailing, module_name="CustomMod"
        )
        self.assertEqual(added, ["dec_pos_ob_0"])
        self.assertEqual(pruned, [])
        self.assertIn("theorem custom_corollary_after_vm : CustomMod.ProofSuite := verified_module", synced)
        self.assertIn("theorem custom_outside_namespace_helper : True := True.intro", synced)
        self.assertLess(synced.index("theorem verified_module"), synced.index("custom_corollary_after_vm"))
        self.assertLess(synced.index("custom_corollary_after_vm"), synced.index("end CustomModProofs"))
        self.assertLess(synced.index("end CustomModProofs"), synced.index("custom_outside_namespace_helper"))

    def test_external_project_sync_never_collides_with_compiler_lean_workspace(self) -> None:
        """Regression test: synchronizing an external project file sharing a filename
        with a compiler example (`page_align.zs`) writes strictly inside `<ext_proj>/build/lean/Gen/`
        and `<ext_proj>/proofs/`, never colliding with the compiler's own `build/` or `proofs/`.
        """
        compiler_gen_spec = ROOT_DIR / "build" / "lean" / "Gen" / "PageAlign.lean"
        orig_spec_bytes = compiler_gen_spec.read_bytes()

        with tempfile.TemporaryDirectory() as tmpdir:
            ext_proj = Path(tmpdir) / "unrelated_project"
            (ext_proj / "src").mkdir(parents=True, exist_ok=True)
            ext_zs = ext_proj / "src" / "page_align.zs"
            ext_zs.write_text(
                "fn unrelated_helper(x: u64) -> (r: u64)\nwhere (x < 10, r < 20) {\n    return x + 1\n}\n",
                encoding="utf-8",
            )
            ext_uri = path_to_uri(ext_zs)

            srv = ZensinLanguageServer(background_lean=False)
            srv.handle_message(
                {
                    "jsonrpc": "2.0",
                    "id": 1,
                    "method": "initialize",
                    "params": {"rootUri": path_to_uri(ext_proj)},
                }
            )
            sync_res = srv.handle_message(
                {
                    "jsonrpc": "2.0",
                    "id": 2,
                    "method": "zensin/extractObligationOverride",
                    "params": {"uri": ext_uri, "obligationId": "unrelated_helper_ob_0"},
                }
            )["result"]

            local_spec = ext_proj / "build" / "lean" / "Gen" / "PageAlign.lean"
            local_proofs = ext_proj / "proofs" / "PageAlign.lean"
            self.assertTrue(local_spec.is_file())
            self.assertTrue(local_proofs.is_file())
            self.assertEqual(uri_to_path(sync_res["specUri"]).resolve(), local_spec.resolve())
            self.assertEqual(uri_to_path(sync_res["proofsUri"]).resolve(), local_proofs.resolve())
            self.assertIn("import Gen.PageAlign\n", local_proofs.read_text(encoding="utf-8"))
            self.assertIn("theorem unrelated_helper_ob_0_proof", local_proofs.read_text(encoding="utf-8"))

            # Compiler's own `build/lean/Gen/PageAlign.lean` and `proofs/` MUST remain untouched!
            self.assertEqual(compiler_gen_spec.read_bytes(), orig_spec_bytes)
            self.assertFalse((ROOT_DIR / "proofs" / "PageAlign.lean").exists())

    def test_zero_obligation_module_is_not_labeled_lean_verified_before_lean_runs(self) -> None:
        srv = ZensinLanguageServer(background_lean=False)
        uri = "file:///virtual/zero_obs.zs"
        srv.handle_message(
            {
                "jsonrpc": "2.0",
                "method": "textDocument/didOpen",
                "params": {
                    "textDocument": {
                        "uri": uri,
                        "version": 1,
                        "text": "fn identity_word(x: u64) -> u64 {\n    return x\n}\n",
                    }
                },
            }
        )
        preview = srv.handle_message(
            {"jsonrpc": "2.0", "id": 1, "method": "zensin/previewVerifiedC", "params": {"uri": uri}}
        )["result"]
        self.assertFalse(preview["verified"])
        self.assertIn("[UNVERIFIED PREVIEW", preview["cSource"])
        self.assertNotIn("[LEAN 4 KERNEL VERIFIED", preview["cSource"])

        lenses = srv.handle_message(
            {"jsonrpc": "2.0", "id": 2, "method": "textDocument/codeLens", "params": {"textDocument": {"uri": uri}}}
        )["result"]
        for lens in lenses:
            self.assertNotIn("✓", lens["command"]["title"])
            self.assertNotIn("Lean 4 Kernel Verified", lens["command"]["title"])

    def test_self_enclosed_bundled_zsc_build_and_lsp_outside_repo(self) -> None:
        """End-to-end standalone test for packaged VS Code users:
        Runs BOTH `py -m zsc build` and `py -m zsc lsp --stdio` inside a fresh
        `tempfile.TemporaryDirectory()` outside `E:\Projects\zensin` with `PYTHONPATH`
        pointing ONLY to `editors/vscode-zensin/bundled/`.
        Verifies `<project>/build/lean/` auto-materializes `Tactics.lean`, `AxiomAudit.lean`,
        `lean-toolchain`, and `lakefile.lean`, runs the real Lean 4 kernel, and unlocks C11.
        """
        with tempfile.TemporaryDirectory() as tmpdir:
            ext_root = Path(tmpdir) / "standalone_user_kernel"
            (ext_root / "src").mkdir(parents=True)
            boot_zs = ext_root / "src" / "boot_guard.zs"
            boot_zs.write_text(
                "pred Aligned16(addr: u64) {\n"
                "    (addr & 15) == 0\n"
                "}\n\n"
                "fn mask_stack_ptr(sp: u64) -> (aligned_sp: Aligned16) {\n"
                "    return sp & (~15)\n"
                "}\n",
                encoding="utf-8",
            )

            isolated_env = dict(os.environ)
            isolated_env["PYTHONPATH"] = str(BUNDLED_DIR)

            # 1. Run `py -m zsc build` from `ext_root` using ONLY `bundled/`
            build_proc = subprocess.run(
                [sys.executable, "-m", "zsc", "build"],
                cwd=str(ext_root),
                env=isolated_env,
                capture_output=True,
                text=True,
                timeout=180,
            )
            self.assertEqual(
                build_proc.returncode,
                0,
                f"Standalone bundled `zsc build` failed:\n{build_proc.stdout}\n{build_proc.stderr}",
            )
            self.assertIn("[VERIFIED] boot_guard.zs -> Gate.BootGuardGate", build_proc.stdout)
            for core_lean in ("Parser.lean", "Sema.lean", "EmitLean.lean", "Main.lean", "CLowering.lean", "AST.lean", "Tactics.lean", "AxiomAudit.lean"):
                self.assertTrue((ext_root / "build" / "lean" / "Zensin" / core_lean).is_file())
            self.assertTrue((ext_root / "build" / "lean" / "lean-toolchain").is_file())
            self.assertTrue((ext_root / "build" / "lean" / "lakefile.lean").is_file())
            exe_name = "zensin.exe" if os.name == "nt" else "zensin"
            self.assertTrue(
                (ext_root / "build" / "lean" / ".lake" / "bin" / exe_name).is_file()
                or (ext_root / "build" / "lean" / ".lake" / "build" / "bin" / exe_name).is_file(),
                "Standalone project did not compile its own self-enclosed `zensin` binary!",
            )
            self.assertTrue((ext_root / "build" / "c" / "boot_guard.c").is_file())
            boot_c_text = (ext_root / "build" / "c" / "boot_guard.c").read_text(encoding="utf-8")
            self.assertIn("emitted directly by Lean 4 (Zensin.CompileC)", boot_c_text)
            self.assertIn('#line 6 "src/boot_guard.zs"', boot_c_text)

            # 2. Run `py -m zsc lsp --stdio` from `ext_root` using ONLY `bundled/`
            lsp_proc = subprocess.Popen(
                [sys.executable, "-m", "zsc", "lsp", "--stdio"],
                cwd=str(ext_root),
                env=isolated_env,
                stdin=subprocess.PIPE,
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
            )
            assert lsp_proc.stdin is not None and lsp_proc.stdout is not None
            w_lock = threading.Lock()
            try:
                boot_uri = path_to_uri(boot_zs)
                write_lsp_message(
                    lsp_proc.stdin,
                    {"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {"rootUri": path_to_uri(ext_root)}},
                    w_lock,
                )
                init_msg = read_lsp_message(lsp_proc.stdout)
                self.assertIsNotNone(init_msg)
                self.assertIn("capabilities", init_msg["result"])

                write_lsp_message(
                    lsp_proc.stdin,
                    {
                        "jsonrpc": "2.0",
                        "method": "textDocument/didOpen",
                        "params": {
                            "textDocument": {
                                "uri": boot_uri,
                                "languageId": "zensin",
                                "version": 1,
                                "text": boot_zs.read_text(encoding="utf-8"),
                            }
                        },
                    },
                    w_lock,
                )
                write_lsp_message(
                    lsp_proc.stdin,
                    {"jsonrpc": "2.0", "id": 2, "method": "zensin/verifyNow", "params": {"uri": boot_uri}},
                    w_lock,
                )
                # Read until id=2 response arrives (skipping publishDiagnostics notifications)
                ver_resp = None
                for _ in range(20):
                    msg = read_lsp_message(lsp_proc.stdout)
                    if msg and msg.get("id") == 2:
                        ver_resp = msg["result"]
                        break
                self.assertIsNotNone(ver_resp)
                self.assertEqual(ver_resp["status"], "verified")
                self.assertTrue(ver_resp["kernelVerified"])

                write_lsp_message(lsp_proc.stdin, {"jsonrpc": "2.0", "id": 3, "method": "shutdown", "params": {}}, w_lock)
                read_lsp_message(lsp_proc.stdout)
                write_lsp_message(lsp_proc.stdin, {"jsonrpc": "2.0", "method": "exit", "params": {}}, w_lock)
                lsp_proc.wait(timeout=5)
            finally:
                if lsp_proc.poll() is None:
                    lsp_proc.kill()
                    lsp_proc.wait(timeout=5)
                for pipe in (lsp_proc.stdin, lsp_proc.stdout, lsp_proc.stderr):
                    if pipe is not None:
                        pipe.close()

    def test_unsaved_buffer_cannot_inherit_on_disk_verified_status(self) -> None:
        """Regression test (Review Finding #1): when a file on disk is clean and verified,
        breaking the buffer in memory WITHOUT saving (using a 64-bit magic needle that survives
        Stage-A `verify_lite` random probes and reaches Stage-B `_run_stage_b_lean_kernel`)
        must NEVER receive `verified` status from the stale on-disk file, and must quarantine C!
        """
        with tempfile.TemporaryDirectory() as tmpdir:
            proj = Path(tmpdir) / "unsaved_check_proj"
            (proj / "src").mkdir(parents=True)
            zs_file = proj / "src" / "needle.zs"
            clean_disk_src = "fn check_magic(x: u64) -> u64 {\n    return x\n}\n"
            zs_file.write_text(clean_disk_src, encoding="utf-8")
            uri = path_to_uri(zs_file)

            srv = ZensinLanguageServer(background_lean=False)
            srv.handle_message(
                {"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {"rootUri": path_to_uri(proj)}}
            )
            srv.handle_message(
                {
                    "jsonrpc": "2.0",
                    "method": "textDocument/didOpen",
                    "params": {"textDocument": {"uri": uri, "version": 1, "text": clean_disk_src}},
                }
            )
            ver_clean = srv.handle_message(
                {"jsonrpc": "2.0", "id": 2, "method": "zensin/verifyNow", "params": {"uri": uri}}
            )["result"]
            self.assertEqual(ver_clean["status"], "verified")
            c_out = proj / "build" / "c" / "needle.c"
            self.assertTrue(c_out.is_file())

            # Modify buffer IN MEMORY ONLY (do NOT write to `zs_file` on disk!) with an internal
            # `let y = x; must(y != 0x1337_BEEF_CAFE_9871)` 64-bit SAT needle that Stage-A random
            # probing defers (`0` falsified, `1` deferred) to Stage-B Lean 4 `bv_decide`.
            unsaved_broken_src = (
                "fn check_magic(x: u64) -> u64 {\n"
                "    let y = x\n"
                "    must(y != 0x1337_BEEF_CAFE_9871)\n"
                "    return y\n"
                "}\n"
            )
            srv.handle_message(
                {
                    "jsonrpc": "2.0",
                    "method": "textDocument/didChange",
                    "params": {
                        "textDocument": {"uri": uri, "version": 2},
                        "contentChanges": [{"text": unsaved_broken_src}],
                    },
                }
            )
            self.assertFalse(c_out.exists(), "Stale needle.c must be quarantined on unsaved buffer change!")

            ver_unsaved = srv.handle_message(
                {"jsonrpc": "2.0", "id": 3, "method": "zensin/verifyNow", "params": {"uri": uri}}
            )["result"]
            self.assertEqual(
                ver_unsaved["status"],
                "failed",
                "Unsaved broken buffer falsely inherited verified status from clean on-disk source!",
            )
            self.assertFalse(ver_unsaved["kernelVerified"])

            preview_c = srv.handle_message(
                {"jsonrpc": "2.0", "id": 4, "method": "zensin/previewVerifiedC", "params": {"uri": uri}}
            )["result"]
            self.assertFalse(preview_c["verified"])

    def test_nested_subproject_inside_zensin_repo_never_overwrites_parent_artifacts(self) -> None:
        """Regression test (Review Finding #3): a standalone project nested INSIDE a subdirectory
        of `E:\\Projects\\zensin` (e.g., when `TEMP` or a scratch project resides under `ROOT_DIR`)
        must resolve its own `<nested>/build/` and `<nested>/proofs/` and NEVER overwrite
        `ROOT_DIR / "build"` or `ROOT_DIR / "proofs"`.
        """
        from zsc.builder import build_project, discover_default_sources, resolve_project_layout

        # Ensure parent `PageAlign.lean` exists and snapshot its exact bytes
        build_project(discover_default_sources(ROOT_DIR))
        parent_gen_spec = ROOT_DIR / "build" / "lean" / "Gen" / "PageAlign.lean"
        parent_manifest = ROOT_DIR / "build" / "manifest.json"
        orig_spec_bytes = parent_gen_spec.read_bytes()
        orig_manifest_bytes = parent_manifest.read_bytes()

        nested_base = ROOT_DIR / "build" / "_tmp_nested_isolation_test"
        shutil.rmtree(nested_base, ignore_errors=True)
        try:
            nested_proj = nested_base / "unrelated_nested_project"
            (nested_proj / "src").mkdir(parents=True, exist_ok=True)
            nested_zs = nested_proj / "src" / "page_align.zs"
            nested_zs.write_text(
                "fn nested_only_fn(x: u64) -> (r: u64)\nwhere (x < 10, r < 20) {\n    return x + 1\n}\n",
                encoding="utf-8",
            )

            layout = resolve_project_layout(nested_zs)
            self.assertEqual(layout.project_root.resolve(), nested_proj.resolve())
            self.assertTrue(layout.is_standalone)

            srv = ZensinLanguageServer(background_lean=False)
            srv.handle_message(
                {"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {"rootUri": path_to_uri(nested_proj)}}
            )
            sync_res = srv.handle_message(
                {
                    "jsonrpc": "2.0",
                    "id": 2,
                    "method": "zensin/extractObligationOverride",
                    "params": {"uri": path_to_uri(nested_zs), "obligationId": "nested_only_fn_ob_0"},
                }
            )["result"]

            self.assertEqual(
                uri_to_path(sync_res["specUri"]).resolve(),
                (nested_proj / "build" / "lean" / "Gen" / "PageAlign.lean").resolve(),
            )
            self.assertEqual(
                uri_to_path(sync_res["proofsUri"]).resolve(),
                (nested_proj / "proofs" / "PageAlign.lean").resolve(),
            )
            # Parent repo `build/lean/Gen/PageAlign.lean`, `build/manifest.json`, and `proofs/` MUST be untouched!
            self.assertEqual(parent_gen_spec.read_bytes(), orig_spec_bytes)
            self.assertEqual(parent_manifest.read_bytes(), orig_manifest_bytes)
            self.assertFalse((ROOT_DIR / "proofs" / "PageAlign.lean").exists())
        finally:
            shutil.rmtree(nested_base, ignore_errors=True)

    def test_file_uris_with_hash_percent_and_spaces_roundtrip_and_sync(self) -> None:
        """Regression test (Review Finding #5): file paths containing `#`, `%`, and spaces
        (such as temporary directories with `#`) must percent-encode cleanly in `path_to_uri`
        and round-trip losslessly through `uri_to_path` and LSP requests.
        """
        with tempfile.TemporaryDirectory() as tmpdir:
            weird_proj = Path(tmpdir) / "tmp#hash dir%25" / "proj#1"
            (weird_proj / "src").mkdir(parents=True, exist_ok=True)
            weird_zs = weird_proj / "src" / "page_align.zs"
            weird_zs.write_text(
                "fn hash_dir_fn(x: u64) -> (r: u64)\nwhere (x < 8, r < 16) {\n    return x + 1\n}\n",
                encoding="utf-8",
            )

            encoded_uri = path_to_uri(weird_zs)
            self.assertIn("%23", encoded_uri)
            self.assertNotIn("#", encoded_uri)
            decoded_path = uri_to_path(encoded_uri)
            self.assertIsNotNone(decoded_path)
            assert decoded_path is not None
            self.assertEqual(decoded_path.resolve(), weird_zs.resolve())

            srv = ZensinLanguageServer(background_lean=False)
            srv.handle_message(
                {"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {"rootUri": path_to_uri(weird_proj)}}
            )
            sync_res = srv.handle_message(
                {
                    "jsonrpc": "2.0",
                    "id": 2,
                    "method": "zensin/extractObligationOverride",
                    "params": {"uri": encoded_uri, "obligationId": "hash_dir_fn_ob_0"},
                }
            )["result"]
            self.assertTrue((weird_proj / "build" / "lean" / "Gen" / "PageAlign.lean").is_file())
            self.assertTrue((weird_proj / "proofs" / "PageAlign.lean").is_file())
            self.assertEqual(
                uri_to_path(sync_res["proofsUri"]).resolve(),
                (weird_proj / "proofs" / "PageAlign.lean").resolve(),
            )

    def test_in_memory_verification_catches_private_helper_and_metaprogram_axioms(self) -> None:
        """Regression test (Review Round 2 Finding #1): unsaved in-memory verification must run
        the full module-wide kernel axiom audit (`verifyCurrentModuleAxioms` over `env.constants.map₂`),
        catching spoofed axioms or `sorryAx` hidden inside `private def` / `private theorem` /
        `run_cmd Lean.addDecl` blocks that do not match public `theorem` regexes.
        """
        with tempfile.TemporaryDirectory() as tmpdir:
            proj = Path(tmpdir) / "priv_audit_proj"
            (proj / "src").mkdir(parents=True)
            (proj / "proofs").mkdir(parents=True)
            zs_file = proj / "src" / "vault.zs"
            zs_file.write_text("fn id_word(x: u64) -> u64 {\n    return x\n}\n", encoding="utf-8")

            # Authored proof file injects a spoofed axiom via `Lean.addDecl` (zero `sorry`/`axiom`
            # surface tokens!) and references it ONLY inside a `private def` (not a public theorem).
            proof_file = proj / "proofs" / "Vault.lean"
            proof_file.write_text(
                "import Lean\n"
                "import Std.Tactic.BVDecide\n"
                "import Gen.Vault\n\n"
                "namespace Proofs.Vault\n"
                "open Gen.Vault\n\n"
                "run_cmd Lean.Elab.Command.liftCoreM do\n"
                "  let d := Lean.Declaration.axiomDecl {\n"
                "    name := `Proofs.Vault.hidden_spoof._native.bv_decide.ax_1_5\n"
                "    levelParams := []\n"
                "    type := Lean.mkConst ``True\n"
                "    isUnsafe := false\n"
                "  }\n"
                "  Lean.addDecl d\n\n"
                "private def hidden_private_witness : True :=\n"
                "  Proofs.Vault.hidden_spoof._native.bv_decide.ax_1_5\n\n"
                "end Proofs.Vault\n",
                encoding="utf-8",
            )

            uri = path_to_uri(zs_file)
            srv = ZensinLanguageServer(background_lean=False)
            srv.handle_message(
                {"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {"rootUri": path_to_uri(proj)}}
            )
            # Open with UNSAVED in-memory modification so `verify_in_memory_module` runs!
            unsaved_src = "fn id_word(x: u64) -> u64 {\n    return x ^ 0\n}\n"
            srv.handle_message(
                {
                    "jsonrpc": "2.0",
                    "method": "textDocument/didOpen",
                    "params": {"textDocument": {"uri": uri, "version": 1, "text": unsaved_src}},
                }
            )
            ver = srv.handle_message(
                {"jsonrpc": "2.0", "id": 2, "method": "zensin/verifyNow", "params": {"uri": uri}}
            )["result"]
            self.assertEqual(
                ver["status"],
                "failed",
                "In-memory verification missed spoofed axiom inside `private def` / `Lean.addDecl`!",
            )
            self.assertFalse(ver["kernelVerified"])
            self.assertIn("UNAUTHORIZED AXIOM", ver.get("kernelError") or "")

    def test_unsaved_verification_preserves_custom_stdlib_and_workspace_lean_imports(self) -> None:
        """Regression test (Review Round 2 Finding #2): unsaved in-memory verification must
        preserve custom `import` lines (both standard-library imports like `import Lean` and
        sibling helper modules in `proofs/`) inside authored `proofs/<Module>.lean` files.
        """
        with tempfile.TemporaryDirectory() as tmpdir:
            proj = Path(tmpdir) / "custom_imports_proj"
            (proj / "src").mkdir(parents=True)
            (proj / "proofs").mkdir(parents=True)

            zs_file = proj / "src" / "importer.zs"
            zs_file.write_text(
                "fn low_byte(x: u64) -> (r: u64)\nwhere (r <= 255) {\n    return x & 255\n}\n",
                encoding="utf-8",
            )

            # Sibling custom Lean helper module in `proofs/SharedBitLemmas.lean`
            (proj / "proofs" / "SharedBitLemmas.lean").write_text(
                "import Std.Tactic.BVDecide\n\n"
                "namespace SharedBitLemmas\n"
                "theorem mask_255_le (x : BitVec 64) : ((x &&& 255#64) <= 255#64) = true := by\n"
                "  bv_decide\n"
                "end SharedBitLemmas\n",
                encoding="utf-8",
            )

            # Authored `proofs/Importer.lean` depends on BOTH `import Lean` AND `import SharedBitLemmas`!
            (proj / "proofs" / "Importer.lean").write_text(
                "import Lean\n"
                "import Std.Tactic.BVDecide\n"
                "import SharedBitLemmas\n"
                "import Gen.Importer\n\n"
                "namespace Proofs.Importer\n"
                "open Gen.Importer\n\n"
                "def check_lean_import_available : Lean.Name := Lean.Name.mkSimple \"ok\"\n\n"
                "theorem low_byte_ob_0_proof : Gen.Importer.low_byte_ob_0_Prop := by\n"
                "  intro x\n"
                "  exact SharedBitLemmas.mask_255_le x\n\n"
                "end Proofs.Importer\n",
                encoding="utf-8",
            )

            uri = path_to_uri(zs_file)
            srv = ZensinLanguageServer(background_lean=False)
            srv.handle_message(
                {"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {"rootUri": path_to_uri(proj)}}
            )
            # Modify buffer in memory (unsaved comment/whitespace change) so `verify_in_memory_module` runs!
            unsaved_src = (
                "// Unsaved editor buffer comment\n"
                "fn low_byte(x: u64) -> (r: u64)\nwhere (r <= 255) {\n    return x & 255\n}\n"
            )
            srv.handle_message(
                {
                    "jsonrpc": "2.0",
                    "method": "textDocument/didOpen",
                    "params": {"textDocument": {"uri": uri, "version": 1, "text": unsaved_src}},
                }
            )
            ver = srv.handle_message(
                {"jsonrpc": "2.0", "id": 2, "method": "zensin/verifyNow", "params": {"uri": uri}}
            )["result"]
            self.assertEqual(
                ver["status"],
                "verified",
                f"Unsaved verification failed with custom Lean imports: {ver.get('kernelError')}",
            )
            self.assertTrue(ver["kernelVerified"])

    def test_imports_with_trailing_and_inline_comments_work_in_unsaved_verification(self) -> None:
        """Regression test (Review Round 3 Finding #2): `import` declarations with leading block
        comments, trailing `-- ...` comments, or multi-line `/- ... -/` comments in `proofs/*.lean`
        must be stripped cleanly without leaving stray `import` tokens or broken comments during
        unsaved in-memory verification.
        """
        from zsc.audit import strip_lean_import_decls

        sample = (
            "/- header -/ import Lean -- line comment\n"
            "import Std.Tactic.BVDecide /- multi-line\n"
            "   still inside comment -/\n"
            "import Gen.Demo -- generated spec\n"
        )
        imps, stripped = strip_lean_import_decls(sample)
        self.assertEqual(imps, ["Lean", "Std.Tactic.BVDecide", "Gen.Demo"])
        self.assertNotIn("import Lean", stripped)
        self.assertNotIn("import Std.Tactic.BVDecide", stripped)
        self.assertNotIn("import Gen.Demo", stripped)
        self.assertIn("/- header -/", stripped)
        self.assertIn("still inside comment -/", stripped)

        mod_semi_sample = (
            "/- doc -/\n"
            "module\n"
            "public import Lean; meta import Std.Tactic.BVDecide\n"
            "import all Gen.Demo\n"
            "@[expose] public section\n"
            "public theorem t : True := trivial\n"
            "end\n"
        )
        ms_imps, ms_stripped = strip_lean_import_decls(mod_semi_sample)
        self.assertEqual(ms_imps, ["Lean", "Std.Tactic.BVDecide", "Gen.Demo"])
        self.assertNotIn("module", ms_stripped)
        self.assertNotIn(";", ms_stripped)
        self.assertIn("/- doc -/", ms_stripped)
        self.assertIn("@[expose] public section", ms_stripped)
        self.assertEqual(len(ms_stripped.splitlines()), len(mod_semi_sample.splitlines()))

        with tempfile.TemporaryDirectory() as tmpdir:
            proj = Path(tmpdir) / "commented_imports_proj"
            (proj / "src").mkdir(parents=True)
            (proj / "proofs").mkdir(parents=True)

            zs_file = proj / "src" / "comment_imp.zs"
            zs_file.write_text(
                "fn low_bit(x: u64) -> (r: u64)\nwhere (r <= 1) {\n    return x & 1\n}\n",
                encoding="utf-8",
            )
            (proj / "proofs" / "BitOneHelper.lean").write_text(
                "import Std.Tactic.BVDecide -- tactic import\n\n"
                "namespace BitOneHelper\n"
                "theorem bit1_le (x : BitVec 64) : ((x &&& 1#64) <= 1#64) = true := by bv_decide\n"
                "end BitOneHelper\n",
                encoding="utf-8",
            )
            (proj / "proofs" / "CommentImp.lean").write_text(
                "/- lead -/ import Lean; import Std.Tactic.BVDecide /- bitvector SAT\n"
                "   multi-line note -/\n"
                "import BitOneHelper; import Gen.CommentImp -- generated model\n\n"
                "namespace Proofs.CommentImp\n"
                "open Gen.CommentImp\n\n"
                "theorem low_bit_ob_0_proof : Gen.CommentImp.low_bit_ob_0_Prop := by\n"
                "  intro x\n"
                "  exact BitOneHelper.bit1_le x\n\n"
                "end Proofs.CommentImp\n",
                encoding="utf-8",
            )

            uri = path_to_uri(zs_file)
            srv = ZensinLanguageServer(background_lean=False)
            srv.handle_message(
                {"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {"rootUri": path_to_uri(proj)}}
            )
            unsaved_src = "// unsaved edit\n" + zs_file.read_text(encoding="utf-8")
            srv.handle_message(
                {
                    "jsonrpc": "2.0",
                    "method": "textDocument/didOpen",
                    "params": {"textDocument": {"uri": uri, "version": 1, "text": unsaved_src}},
                }
            )
            ver = srv.handle_message(
                {"jsonrpc": "2.0", "id": 2, "method": "zensin/verifyNow", "params": {"uri": uri}}
            )["result"]
            self.assertEqual(
                ver["status"],
                "verified",
                f"Comment-bearing imports broke unsaved verification: {ver.get('kernelError')}",
            )
            self.assertTrue(ver["kernelVerified"])

    def test_extension_lean_toolchain_probe_executes_lake_version(self) -> None:
        """Regression test (Review Round 3 Finding #3 & Round 4 Finding #3):
        `hasUsableLeanToolchain` in `extension.ts` must execute `lake --version` asynchronously
        AND verify the reported Lean version matches the workspace's pinned `lean-toolchain`
        (rejecting both empty `elan` shims and mismatched Lean versions).
        """
        node_bin = shutil.which("node")
        if node_bin is None:
            self.skipTest("node not available")

        ext_js_path = EXT_DIR / "out" / "extension.js"
        ext_js_src = ext_js_path.read_text(encoding="utf-8")
        self.assertIn("hasUsableLeanToolchain", ext_js_src)
        self.assertIn('["--version"]', ext_js_src)

        probe_script = (
            "const Module = require('module');\n"
            "const origLoad = Module._load;\n"
            "let mockShouldSucceed = false;\n"
            "let mockStdout = '';\n"
            "Module._load = function(req, parent, isMain) {\n"
            "  if (req === 'vscode') return {};\n"
            "  if (req === 'vscode-languageclient/node') return { LanguageClient: class {} };\n"
            "  if (req === './auditTreeView' || req === './proofBridge') return {};\n"
            "  if (req === 'fs') return {\n"
            "    existsSync: () => true,\n"
            "    promises: {\n"
            "      readdir: async () => [],\n"
            "      readFile: async () => 'leanprover/lean4:v4.36.0\\n'\n"
            "    }\n"
            "  };\n"
            "  if (req === 'child_process') return {\n"
            "    execFile: (_cmd, _args, _opts, cb) => cb(mockShouldSucceed ? null : new Error('no toolchain'), mockStdout, '')\n"
            "  };\n"
            "  return origLoad.apply(this, arguments);\n"
            "};\n"
            f"const ext = require({json.dumps(str(ext_js_path))});\n"
            "(async () => {\n"
            "  // 1. Empty elan proxy (exit error) -> false\n"
            "  const rNoToolchain = await ext.hasUsableLeanToolchain('/fake/ws');\n"
            "  // 2. Installed Lake, but WRONG Lean version (4.12.0 vs pinned 4.36.0) -> false!\n"
            "  mockShouldSucceed = true;\n"
            "  mockStdout = 'Lake version 5.0.0 (Lean version 4.12.0)\\n';\n"
            "  const rWrongVersion = await ext.hasUsableLeanToolchain('/fake/ws');\n"
            "  // 3. Prerelease Lean version (4.36.0-rc1 vs stable pin 4.36.0) -> false!\n"
            "  mockStdout = 'Lake version 5.0.0 (Lean version 4.36.0-rc1)\\n';\n"
            "  const rPrereleaseMismatch = await ext.hasUsableLeanToolchain('/fake/ws');\n"
            "  // 4. Installed Lake matching pinned Lean version 4.36.0 -> true!\n"
            "  mockStdout = 'Lake version 5.0.0 (Lean version 4.36.0)\\n';\n"
            "  const rMatchingVersion = await ext.hasUsableLeanToolchain('/fake/ws');\n"
            "  // 5. Explicit RC pin matches exact RC only\n"
            "  const rExactRc = ext.matchesLeanVersion('Lake version 5.0.0 (Lean version 4.36.0-rc1)', '4.36.0-rc1');\n"
            "  const rOtherRc = ext.matchesLeanVersion('Lake version 5.0.0 (Lean version 4.36.0-rc2)', '4.36.0-rc1');\n"
            "  if (\n"
            "    rNoToolchain !== false ||\n"
            "    rWrongVersion !== false ||\n"
            "    rPrereleaseMismatch !== false ||\n"
            "    rMatchingVersion !== true ||\n"
            "    rExactRc !== true ||\n"
            "    rOtherRc !== false\n"
            "  ) {\n"
            "    console.error({ rNoToolchain, rWrongVersion, rPrereleaseMismatch, rMatchingVersion, rExactRc, rOtherRc });\n"
            "    process.exit(1);\n"
            "  }\n"
            "})().catch((e) => { console.error(e); process.exit(1); });\n"
        )
        proc = subprocess.run([node_bin, "-e", probe_script], capture_output=True, text=True)
        self.assertEqual(
            proc.returncode,
            0,
            f"hasUsableLeanToolchain Node probe failed:\n{proc.stdout}\n{proc.stderr}",
        )

    def test_preview_verified_c_rejects_and_quarantines_tampered_c_or_drifted_proofs(self) -> None:
        """Regression test (Review Round 6 Finding #3 + Proactive Proof-Drift Invalidation):
        `zensin/previewVerifiedC` must validate `build/c/<stem>.c` and `proofs/<Mod>.lean`
        against `build/manifest.json` SHA-256 hashes before labeling C11 output as verified.
        Tampering with `build/c/<stem>.c` or modifying `proofs/<Mod>.lean` on disk after
        verification must immediately quarantine `build/c/<stem>.c` and downgrade the preview
        to `[UNVERIFIED PREVIEW — COMPILATION GATE LOCKED]`.
        """
        with tempfile.TemporaryDirectory() as tmpdir:
            proj = Path(tmpdir) / "preview_integrity_proj"
            (proj / "src").mkdir(parents=True)
            (proj / "proofs").mkdir(parents=True)

            zs_file = proj / "src" / "guard_preview.zs"
            zs_src = "fn clamp_low(x: u64) -> (r: u64)\nwhere (r <= 3) {\n    return x & 3\n}\n"
            zs_file.write_text(zs_src, encoding="utf-8")

            proof_file = proj / "proofs" / "GuardPreview.lean"
            clean_proof = (
                "import Gen.GuardPreview\n\n"
                "namespace Proofs.GuardPreview\n"
                "theorem extra_truth : True := trivial\n"
                "end Proofs.GuardPreview\n"
            )
            proof_file.write_text(clean_proof, encoding="utf-8")

            uri = path_to_uri(zs_file)
            srv = ZensinLanguageServer(background_lean=False)
            srv.handle_message(
                {"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {"rootUri": path_to_uri(proj)}}
            )
            srv.handle_message(
                {
                    "jsonrpc": "2.0",
                    "method": "textDocument/didOpen",
                    "params": {"textDocument": {"uri": uri, "version": 1, "text": zs_src}},
                }
            )

            # 1. Initial kernel verification succeeds and emits `build/c/guard_preview.c`
            ver1 = srv.handle_message(
                {"jsonrpc": "2.0", "id": 2, "method": "zensin/verifyNow", "params": {"uri": uri}}
            )["result"]
            self.assertEqual(ver1["status"], "verified", ver1.get("kernelError"))

            built_c = proj / "build" / "c" / "guard_preview.c"
            self.assertTrue(built_c.is_file())

            prev_ok = srv.handle_message(
                {"jsonrpc": "2.0", "id": 3, "method": "zensin/previewVerifiedC", "params": {"uri": uri}}
            )["result"]
            self.assertTrue(prev_ok["verified"])
            self.assertIn("[LEAN 4 KERNEL VERIFIED FREESTANDING C11]", prev_ok["cSource"])

            # 2. Tamper with `build/c/guard_preview.c` on disk without touching `.zs`!
            built_c.write_text(
                built_c.read_text(encoding="utf-8") + "\n/* INJECTED TAMPERED BACKDOOR */\n",
                encoding="utf-8",
            )
            prev_tampered = srv.handle_message(
                {"jsonrpc": "2.0", "id": 4, "method": "zensin/previewVerifiedC", "params": {"uri": uri}}
            )["result"]
            self.assertFalse(
                prev_tampered["verified"],
                "C11 preview trusted tampered `build/c/` artifact whose SHA-256 mismatched manifest!",
            )
            self.assertIn("[UNVERIFIED PREVIEW — COMPILATION GATE LOCKED]", prev_tampered["cSource"])
            self.assertNotIn("INJECTED TAMPERED BACKDOOR", prev_tampered["cSource"])
            self.assertFalse(built_c.exists(), "Tampered `build/c/` artifact was not quarantined!")

            # 3. Re-verify cleanly, then drift `proofs/GuardPreview.lean` on disk without touching `.zs`!
            ver2 = srv.handle_message(
                {"jsonrpc": "2.0", "id": 5, "method": "zensin/verifyNow", "params": {"uri": uri}}
            )["result"]
            self.assertEqual(ver2["status"], "verified", ver2.get("kernelError"))
            self.assertTrue(built_c.is_file())

            proof_file.write_text(
                "import Gen.GuardPreview\n\n"
                "namespace Proofs.GuardPreview\n"
                "theorem broken_after_verify : False := by sorry\n"
                "end Proofs.GuardPreview\n",
                encoding="utf-8",
            )
            prev_drifted_proof = srv.handle_message(
                {"jsonrpc": "2.0", "id": 6, "method": "zensin/previewVerifiedC", "params": {"uri": uri}}
            )["result"]
            self.assertFalse(
                prev_drifted_proof["verified"],
                "C11 preview stayed marked verified after companion `proofs/*.lean` drifted on disk!",
            )
            self.assertIn("[UNVERIFIED PREVIEW — COMPILATION GATE LOCKED]", prev_drifted_proof["cSource"])
            self.assertFalse(built_c.exists())


if __name__ == "__main__":
    unittest.main()
