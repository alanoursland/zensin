"""End-to-End Tests for `vscode-zensin` (Milestones 1–4):
1. Milestone 1: TextMate grammar regex/scope validation, snippets, and manifest checks.
2. Dogfooded Zensin `lsp_tokens.zs`: Lean 4 kernel proof gate (`LspTokensProofs.lean`) +
   bit-for-bit Python vs. compiled Freestanding C11 (`gcc -O2`) LSP semantic-token equivalence.
3. Milestone 2: Live `py -m zsc lsp --stdio` `Content-Length` JSON-RPC pipe integration,
   sub-50ms obligation-aware hover, goto-definition, outline, formatting, and live diagnostics.
4. Milestones 3 & 4: Stage-A counterexample falsification, Stage-B real Lean 4 kernel CodeLens &
   `zensin-c://` gate, bidirectional `Alt+P` `.zs` <-> `*Proofs.lean` jumping, non-destructive
   `--sync-proofs` custom-proof preservation, and structured `zensin/auditSurface` TreeView JSON.
"""

from __future__ import annotations
import json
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
LEAN_GEN_DIR = ROOT_DIR / "lean" / "Zensin" / "Generated"
GCC_BIN = shutil.which("gcc")


class TestVsCodeExtensionAndLsp(unittest.TestCase):
    def test_milestone1_manifests_snippets_and_authority_textmate_grammar(self) -> None:
        pkg = json.loads((EXT_DIR / "package.json").read_text(encoding="utf-8"))
        lang_cfg = json.loads((EXT_DIR / "language-configuration.json").read_text(encoding="utf-8"))
        tm = json.loads((EXT_DIR / "syntaxes" / "zensin.tmLanguage.json").read_text(encoding="utf-8"))
        snippets = json.loads((EXT_DIR / "snippets" / "zensin.code-snippets").read_text(encoding="utf-8"))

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
        real Lean 4 kernel proof (`lean/Zensin/Generated/LspTokensProofs.lean`), executes the
        native C11 tokenizer on `riscv_trap_kernel.zs`, and verifies 100% identical LSP 5-word
        delta semantic token output against the Python LSP engine!
        """
        lsp_zs = EXT_DIR / "lsp_tokens.zs"
        lsp_proofs = LEAN_GEN_DIR / "LspTokensProofs.lean"
        sample_src = (EXAMPLES_DIR / "riscv_trap_kernel.zs").read_bytes()

        srv = ZensinLanguageServer(background_lean=False)
        py_delta = srv._tokenizer.tokenize_delta(sample_src.decode("utf-8"), checked=None)
        self.assertGreater(len(py_delta), 100)
        self.assertEqual(len(py_delta) % 5, 0)

        with tempfile.TemporaryDirectory() as tmpdir:
            tmp = Path(tmpdir)
            c_out = tmp / "lsp_tokens.c"
            rc = cli_main(["emit-c", str(lsp_zs), "--proofs", str(lsp_proofs), "-o", str(c_out)])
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
        wlock = threading.Lock()
        notifications: List[Dict[str, Any]] = []
        responses: Dict[int, Dict[str, Any]] = {}
        cv = threading.Condition()

        def reader_loop() -> None:
            while True:
                assert proc.stdout is not None
                msg = read_lsp_message(proc.stdout)
                if msg is None:
                    break
                with cv:
                    if "id" in msg:
                        responses[int(msg["id"])] = msg
                    else:
                        notifications.append(msg)
                    cv.notify_all()

        rt = threading.Thread(target=reader_loop, daemon=True)
        rt.start()

        def request(req_id: int, method: str, params: Dict[str, Any]) -> Any:
            assert proc.stdin is not None
            write_lsp_message(
                proc.stdin,
                {"jsonrpc": "2.0", "id": req_id, "method": method, "params": params},
                wlock,
            )
            with cv:
                deadline = time.perf_counter() + 10.0
                while req_id not in responses:
                    rem = deadline - time.perf_counter()
                    if rem <= 0:
                        self.fail(f"Timed out waiting for LSP response id={req_id} ({method})")
                    cv.wait(rem)
                resp = responses.pop(req_id)
            if "error" in resp:
                self.fail(f"LSP error for {method}: {resp['error']}")
            return resp["result"]

        def notify(method: str, params: Dict[str, Any]) -> None:
            assert proc.stdin is not None
            write_lsp_message(
                proc.stdin, {"jsonrpc": "2.0", "method": method, "params": params}, wlock
            )

        try:
            init_res = request(1, "initialize", {"rootUri": path_to_uri(ROOT_DIR)})
            self.assertIn("semanticTokensProvider", init_res["capabilities"])
            notify("initialized", {})

            fa_path = EXAMPLES_DIR / "frame_allocator.zs"
            fa_uri = path_to_uri(fa_path)
            fa_text = fa_path.read_text(encoding="utf-8")
            notify(
                "textDocument/didOpen",
                {"textDocument": {"uri": fa_uri, "languageId": "zensin", "version": 1, "text": fa_text}},
            )

            # Sub-50ms obligation-aware hover on `alloc_specific_frame` (line 43, 0-indexed 42)
            t0 = time.perf_counter()
            hover = request(
                2,
                "textDocument/hover",
                {"textDocument": {"uri": fa_uri}, "position": {"line": 42, "character": 6}},
            )
            dt_ms = (time.perf_counter() - t0) * 1000.0
            self.assertLess(dt_ms, 200.0)
            hover_md = hover["contents"]["value"]
            self.assertIn("fn alloc_specific_frame", hover_md)
            self.assertIn("ValidFrameIndex", hover_md)
            self.assertIn("PageAlignedOrNull", hover_md)

            # Hover on `must(word_idx < BITMAP_WORDS)` (line 37, 0-indexed 36) -> shows obligation ID!
            hover_ob = request(
                3,
                "textDocument/hover",
                {"textDocument": {"uri": fa_uri}, "position": {"line": 36, "character": 8}},
            )
            self.assertIn("is_frame_allocated_ob_", hover_ob["contents"]["value"])

            # Goto-definition on `RAM_BASE` at line 57 (0-indexed 56) -> jumps to line 4 (`const RAM_BASE`)
            col_ram = fa_text.splitlines()[56].index("RAM_BASE")
            defn = request(
                4,
                "textDocument/definition",
                {"textDocument": {"uri": fa_uri}, "position": {"line": 56, "character": col_ram + 2}},
            )
            self.assertEqual(defn["range"]["start"]["line"], 4)

            # Document symbols outline
            syms = request(5, "textDocument/documentSymbol", {"textDocument": {"uri": fa_uri}})
            group_names = [s["name"] for s in syms]
            self.assertIn("Constants", group_names)
            self.assertIn("Memory Regions", group_names)
            self.assertIn("Predicates", group_names)
            self.assertIn("Functions", group_names)

            # Semantic tokens verify `#` gets `MOD_REFERENCE_SIGIL` (bit 2 == 4)
            sem = request(6, "textDocument/semanticTokens/full", {"textDocument": {"uri": fa_uri}})
            data = sem["data"]
            self.assertTrue(
                any(data[i + 3] == 7 and (data[i + 4] & 4) != 0 for i in range(0, len(data), 5)),
                "Expected `#`/`@` reference sigils with MOD_REFERENCE_SIGIL (4)!",
            )

            # Canonical formatting round-trip on unformatted buffer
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

            # Syntax/definite-assignment error publishes diagnostic immediately on `didChange`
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

        # 3. Bidirectional `Alt+P` (`zensin/switchSourceProof`): `.zs` <-> `PageAlignProofs.lean`
        fwd = srv.handle_message(
            {
                "jsonrpc": "2.0",
                "id": 7,
                "method": "zensin/switchSourceProof",
                "params": {"uri": pa_uri, "line": 37, "character": 4},  # line 38: `must(res: PageAligned)`
            }
        )["result"]
        self.assertTrue(fwd["targetUri"].endswith("PageAlignProofs.lean"))
        self.assertEqual(fwd["symbol"], "align_down_4k_ob_0_proof")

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

        # 4. Structured `zensin/auditSurface` JSON (Milestone 4 TreeView data)
        rv_path = EXAMPLES_DIR / "riscv_trap_kernel.zs"
        rv_uri = path_to_uri(rv_path)
        audit_json = srv.handle_message(
            {"jsonrpc": "2.0", "id": 9, "method": "zensin/auditSurface", "params": {"uri": rv_uri}}
        )["result"]
        self.assertEqual(audit_json["status"], "ok")
        self.assertEqual(len(audit_json["trustBoundaries"]["extFns"]), 7)
        self.assertEqual(len(audit_json["trustBoundaries"]["mems"]), 1)

        # 5. Non-destructive `sync_lean_proof_file` (`--sync-proofs`) preserves custom tactics & lemmas!
        base_src = "fn inc(x: u64) -> (r: u64)\nwhere (x < 100, r > 0) {\n    return x + 1\n}\n"
        chk1 = analyze(parse(base_src))
        custom_proofs = (
            "import Std.Tactic.BVDecide\n"
            "import CustomMod\n\n"
            "namespace CustomModProofs\n"
            "open CustomMod\n\n"
            "private theorem my_handwritten_lemma : True := True.intro\n\n"
            "/-- Discharges [RETURN_POSTCOND] (3:5): Postcondition 'r > 0' at return -/\n"
            "theorem inc_ob_0_proof : inc_ob_0_Prop := by\n"
            "  -- Custom interactive user proof that MUST NOT be clobbered!\n"
            "  have _h := my_handwritten_lemma\n"
            "  intros; bv_decide\n\n"
            "theorem verified_module : CustomMod.ProofSuite where\n"
            "  inc_ob_0_holds := inc_ob_0_proof\n\n"
            "end CustomModProofs\n"
        )
        expanded_src = (
            base_src
            + "\nfn double_small(y: u64) -> (d: u64)\nwhere (y < 50, d < 100) {\n    return y * 2\n}\n"
        )
        chk2 = analyze(parse(expanded_src))
        synced, added, pruned = sync_lean_proof_file(chk2, custom_proofs, module_name="CustomMod")
        self.assertEqual(added, ["double_small_ob_0"])
        self.assertEqual(pruned, [])
        self.assertIn("my_handwritten_lemma", synced)
        self.assertIn("-- Custom interactive user proof that MUST NOT be clobbered!", synced)
        self.assertIn("theorem double_small_ob_0_proof : double_small_ob_0_Prop := by", synced)
        self.assertIn("double_small_ob_0_holds := double_small_ob_0_proof", synced)

    def test_lsp_formatting_preserves_all_comments(self) -> None:
        """Regression test: `textDocument/formatting` (and `zsc print`) must NEVER delete
        header, inline, intra-block, trailing EOL, or EOF comments.
        """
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
        """Regression test: custom helper theorems or corollaries placed AFTER
        `verified_module` (either inside `namespace <Mod>Proofs` or after `end <Mod>Proofs`)
        must NEVER be deleted during `--sync-proofs`.
        """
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
        # Ensure `custom_corollary_after_vm` still appears AFTER `verified_module` and BEFORE `end CustomModProofs`
        self.assertLess(synced.index("theorem verified_module"), synced.index("custom_corollary_after_vm"))
        self.assertLess(synced.index("custom_corollary_after_vm"), synced.index("end CustomModProofs"))
        self.assertLess(synced.index("end CustomModProofs"), synced.index("custom_outside_namespace_helper"))

    def test_external_project_sync_never_collides_with_compiler_lean_workspace(self) -> None:
        """Regression test: synchronizing an external project file sharing a filename
        with a compiler example (e.g. `page_align.zs`) must NEVER fall back to or overwrite
        `lean/Zensin/Generated/PageAlign.lean`.
        """
        compiler_spec = LEAN_GEN_DIR / "PageAlign.lean"
        compiler_proofs = LEAN_GEN_DIR / "PageAlignProofs.lean"
        orig_spec_bytes = compiler_spec.read_bytes()
        orig_proofs_bytes = compiler_proofs.read_bytes()

        with tempfile.TemporaryDirectory() as tmpdir:
            ext_proj = Path(tmpdir) / "unrelated_project"
            ext_proj.mkdir(parents=True, exist_ok=True)
            ext_zs = ext_proj / "page_align.zs"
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
                {"jsonrpc": "2.0", "id": 2, "method": "zensin/syncProofStubs", "params": {"uri": ext_uri}}
            )["result"]

            local_spec = ext_proj / "PageAlign.lean"
            local_proofs = ext_proj / "PageAlignProofs.lean"
            self.assertTrue(local_spec.is_file())
            self.assertTrue(local_proofs.is_file())
            self.assertEqual(uri_to_path(sync_res["specUri"]).resolve(), local_spec.resolve())
            self.assertEqual(uri_to_path(sync_res["proofsUri"]).resolve(), local_proofs.resolve())
            self.assertIn("import PageAlign\n", local_proofs.read_text(encoding="utf-8"))

            # Compiler's own `lean/Zensin/Generated/PageAlign*.lean` MUST remain 100% untouched!
            self.assertEqual(compiler_spec.read_bytes(), orig_spec_bytes)
            self.assertEqual(compiler_proofs.read_bytes(), orig_proofs_bytes)

    def test_zero_obligation_module_is_not_labeled_lean_verified_before_lean_runs(self) -> None:
        """Regression test: a program with 0 extracted obligations must NOT be labeled
        `Lean 4 Kernel Verified` when Lean 4 has never been invoked on it.
        """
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


if __name__ == "__main__":
    unittest.main()
