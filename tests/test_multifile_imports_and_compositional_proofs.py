"""Milestone C End-to-End Regression Suite:
Multi-File Modules (`import`), Compositional Cross-Module Lean 4 Proofs, Transitive
Cache & Quarantine Hardening, Cross-File LSP Navigation, and 4-Way Execution Equivalence
on `examples/microkernel_boot.zs`.
"""

from __future__ import annotations
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import threading
import time
from typing import Any, Dict, List
import unittest

from zsc.audit import find_lean_toolchain
from zsc.builder import (
    build_project,
    ensure_zensin_exe,
    load_manifest,
    quarantine_if_dirty,
    resolve_project_layout,
)
from zsc.codegen_c import emit_c
from zsc.codegen_py import load_python_module
from zsc.codegen_rust import emit_rust
from zsc.lsp import path_to_uri, read_lsp_message, uri_to_path, write_lsp_message
from zsc.parser import ParseError, parse
from zsc.printer import print_program
from zsc.sema import SemanticError, analyze_file


ROOT_DIR = Path(__file__).resolve().parent.parent
EXAMPLES_DIR = ROOT_DIR / "examples"
BUILD_DIR = ROOT_DIR / "build"

GCC_BIN = shutil.which("gcc")
RUSTC_BIN = shutil.which("rustc")
NM_BIN = shutil.which("nm")


class TestMultiFileImportsAndCompositionalProofs(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        toolchain = find_lean_toolchain()
        assert toolchain is not None, "Lean 4 toolchain required for Milestone C tests"
        cls.lake_bin, cls.lean_bin = toolchain
        zensin_exe, err = ensure_zensin_exe(cls.lake_bin, resolve_project_layout(ROOT_DIR))
        assert zensin_exe is not None, f"Failed to build zensin binary: {err}"
        cls.zensin_exe = zensin_exe

    def _run_zensin_check(self, target_zs: Path, project_root: Path) -> subprocess.CompletedProcess[str]:
        return subprocess.run(
            [
                str(self.zensin_exe),
                "check",
                str(target_zs),
                "--project-root",
                str(project_root),
            ],
            cwd=str(project_root),
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            check=False,
        )

    def test_import_syntax_cycles_diamonds_and_cross_module_symbol_conflicts(self) -> None:
        """Verifies positive diamond imports + identical pure symbol coalescing AND negative
        rejections (cycles, self-import, missing module, duplicate import, mid-file import,
        conflicting const/pred/ext, duplicate mem/fn, local shadowing, and module-name collisions)
        across BOTH Lean 4 (`zensin check`) and Python (`analyze_file`).
        """
        # 1. Syntax rejections: duplicate import and mid-file import
        for bad_syntax in (
            "import foo\nimport foo\nfn f() -> u64 { return 0 }\n",
            "const X: u64 = 1\nimport foo\nfn f() -> u64 { return X }\n",
        ):
            with self.assertRaises(ParseError):
                parse(bad_syntax)
            with tempfile.TemporaryDirectory() as tmpdir:
                p = Path(tmpdir) / "bad_syn.zs"
                p.write_text(bad_syntax, encoding="utf-8")
                res = self._run_zensin_check(p, Path(tmpdir))
                self.assertNotEqual(res.returncode, 0)

        # 2. Formatting round-trip preserves leading `import` header declarations + comments
        src_with_imports = (
            "// Leading module comment\n"
            "import alpha\n"
            "import beta\n\n"
            "const K: u64 = 7\n"
        )
        reparsed = parse(print_program(parse(src_with_imports)))
        self.assertEqual([imp.module_name for imp in reparsed.imports], ["alpha", "beta"])

        # 3. Diamond import deduplication + identical `const` / alpha-equivalent `pred` / identical `ext fn`
        with tempfile.TemporaryDirectory() as tmpdir:
            root = Path(tmpdir)
            (root / "shared_base.zs").write_text(
                "const SHARED_LIMIT: u64 = 4\n"
                "mem shared_slots[4]\n"
                "pred SmallIdx(i: u64) {\n"
                "    i < SHARED_LIMIT\n"
                "}\n"
                "ext fn hw_tick(v: SmallIdx) -> (out: u64)\n"
                "fn read_slot(idx: SmallIdx) -> u64 {\n"
                "    return shared_slots[idx]\n"
                "}\n",
                encoding="utf-8",
            )
            (root / "branch_left.zs").write_text(
                "import shared_base\n"
                "const SIBLING_TAG: u64 = 0xAA\n"
                "pred BoundedWord(x: u64) {\n"
                "    (x & 1) == 0\n"
                "}\n"
                "ext fn hw_ping(code: BoundedWord)\n"
                "fn write_left(idx: SmallIdx, v: u64) {\n"
                "    shared_slots[idx] = v ^ SIBLING_TAG\n"
                "}\n",
                encoding="utf-8",
            )
            # `branch_right` declares identical `SIBLING_TAG`, alpha-equivalent `BoundedWord(w)`
            # (parameter `w` instead of `x`!), and identical `ext fn hw_ping`!
            (root / "branch_right.zs").write_text(
                "import shared_base\n"
                "const SIBLING_TAG: u64 = 170\n"
                "pred BoundedWord(w: u64) {\n"
                "    (w & 1) == 0\n"
                "}\n"
                "ext fn hw_ping(code: BoundedWord)\n"
                "fn read_right(idx: SmallIdx) -> u64 {\n"
                "    let _t = hw_tick(idx)\n"
                "    return read_slot(idx)\n"
                "}\n",
                encoding="utf-8",
            )
            top_zs = root / "diamond_top.zs"
            top_zs.write_text(
                "import branch_left\n"
                "import branch_right\n"
                "fn run_diamond(idx: SmallIdx, ev: BoundedWord) -> u64 {\n"
                "    hw_ping(ev)\n"
                "    write_left(idx, 12)\n"
                "    return read_right(idx)\n"
                "}\n",
                encoding="utf-8",
            )

            z_res = self._run_zensin_check(top_zs, root)
            self.assertEqual(z_res.returncode, 0, f"Lean check failed on diamond:\n{z_res.stdout}\n{z_res.stderr}")
            checked = analyze_file(top_zs, project_root=root)
            self.assertEqual([m.module_name for m in checked.imported_modules], ["SharedBase", "BranchLeft", "BranchRight"])
            c_code = emit_c(checked)
            self.assertEqual(c_code.count("uint64_t shared_slots[4]"), 1)
            self.assertEqual(c_code.count("uint64_t read_slot(uint64_t ZS_UNUSED idx) {"), 1)

        # 4. Negative graph & symbol-conflict matrix (must fail in BOTH Lean `zensin` and Python `analyze_file`)
        negative_graphs = (
            # (files_dict, entry_file, description)
            (
                {"self_cycle.zs": "import self_cycle\nfn f() -> u64 { return 0 }\n"},
                "self_cycle.zs",
                "self import cycle",
            ),
            (
                {
                    "cyc_a.zs": "import cyc_b\nfn fa() -> u64 { return 0 }\n",
                    "cyc_b.zs": "import cyc_a\nfn fb() -> u64 { return 0 }\n",
                },
                "cyc_a.zs",
                "2-node import cycle",
            ),
            (
                {"missing_imp.zs": "import nonexistent_subsys\nfn f() -> u64 { return 0 }\n"},
                "missing_imp.zs",
                "missing import",
            ),
            (
                {
                    "c1.zs": "const K: u64 = 1\n",
                    "c2.zs": "const K: u64 = 2\n",
                    "main.zs": "import c1\nimport c2\nfn f() -> u64 { return K }\n",
                },
                "main.zs",
                "conflicting const value across imports",
            ),
            (
                {
                    "p1.zs": "pred Valid(x: u64) { x < 4 }\n",
                    "p2.zs": "pred Valid(x: u64) { x < 8 }\n",
                    "main.zs": "import p1\nimport p2\nfn f(v: Valid) -> u64 { return v }\n",
                },
                "main.zs",
                "conflicting pred body across imports",
            ),
            (
                {
                    "e1.zs": "ext fn hw_op(x: u64) -> (r: u64)\n",
                    "e2.zs": "ext fn hw_op(x: u64)\n",
                    "main.zs": "import e1\nimport e2\nfn f() -> u64 { return 0 }\n",
                },
                "main.zs",
                "conflicting ext fn signature across imports",
            ),
            (
                {
                    "m1.zs": "mem buf[4]\n",
                    "m2.zs": "mem buf[4]\n",
                    "main.zs": "import m1\nimport m2\nfn f() -> u64 { return buf[0] }\n",
                },
                "main.zs",
                "duplicate stateful mem array across sibling imports",
            ),
            (
                {
                    "f1.zs": "fn helper() -> u64 { return 1 }\n",
                    "f2.zs": "fn helper() -> u64 { return 1 }\n",
                    "main.zs": "import f1\nimport f2\nfn f() -> u64 { return helper() }\n",
                },
                "main.zs",
                "duplicate fn definition across sibling imports",
            ),
            (
                {
                    "base.zs": "fn helper() -> u64 { return 1 }\n",
                    "main.zs": "import base\nfn helper() -> u64 { return 2 }\n",
                },
                "main.zs",
                "local fn shadowing imported fn",
            ),
        )

        for files_map, entry_rel, desc in negative_graphs:
            with self.subTest(negative_case=desc):
                with tempfile.TemporaryDirectory() as tmpdir:
                    root = Path(tmpdir)
                    for rel_p, content in files_map.items():
                        fp = root / rel_p
                        fp.parent.mkdir(parents=True, exist_ok=True)
                        fp.write_text(content, encoding="utf-8")
                    entry_p = root / entry_rel
                    with self.assertRaises(SemanticError, msg=f"Python Sema failed to reject: {desc}"):
                        analyze_file(entry_p, project_root=root)
                    z_res = self._run_zensin_check(entry_p, root)
                    self.assertNotEqual(
                        z_res.returncode,
                        0,
                        f"Lean `zensin check` failed to reject: {desc}",
                    )

        # 5. Transitive normalized module-name collision (`foo_bar.zs` vs `foo-bar.zs` -> `FooBar`)
        with tempfile.TemporaryDirectory() as tmpdir:
            root = Path(tmpdir)
            (root / "sub").mkdir()
            f_under = root / "foo_bar.zs"
            f_dash = root / "sub" / "foo-bar.zs"
            f_under.write_text("const A_VAL: u64 = 1\n", encoding="utf-8")
            f_dash.write_text("import foo_bar\nfn run() -> u64 { return A_VAL }\n", encoding="utf-8")
            z_col = self._run_zensin_check(f_dash, root)
            self.assertNotEqual(z_col.returncode, 0)
            self.assertIn("FooBar", z_col.stdout + z_col.stderr)

    def test_transitive_zs_and_proof_invalidation_and_quarantine(self) -> None:
        """Verifies that `zsc build` caches across multi-file `import` graphs AND immediately
        invalidates cache + quarantines (unlinks) `build/c/*.c` and `build/rs/*.rs` when:
          (a) an imported `.zs` file changes in a contract-breaking way, OR
          (b) an imported `proofs/<Dep>.lean` file is injected with `sorry` (even when building
              only the top-level `.zs` file!).
        """
        with tempfile.TemporaryDirectory() as tmpdir:
            proj = Path(tmpdir)
            src_dir = proj / "src"
            proofs_dir = proj / "proofs"
            src_dir.mkdir(parents=True)
            proofs_dir.mkdir(parents=True)

            base_zs = src_dir / "math_base.zs"
            app_zs = src_dir / "kernel_app.zs"
            base_proof = proofs_dir / "MathBase.lean"

            base_zs.write_text(
                "pred SmallVal(x: u64) {\n"
                "    x < 100\n"
                "}\n"
                "fn double_small(x: SmallVal) -> (y: u64)\n"
                "where (y < 200) {\n"
                "    return x * 2\n"
                "}\n",
                encoding="utf-8",
            )
            app_zs.write_text(
                "import math_base\n"
                "fn compute_entry(v: SmallVal) -> u64 {\n"
                "    let d = double_small(v)\n"
                "    must(d < 200)\n"
                "    return d + 1\n"
                "}\n",
                encoding="utf-8",
            )
            base_proof.write_text(
                "import Std.Tactic.BVDecide\n"
                "import Gen.MathBase\n\n"
                "namespace Proofs.MathBase\n"
                "open Gen.MathBase\n\n"
                "theorem helper_bound (x : Word) (h : SmallVal x = true) : (x * 2#64) < 200#64 := by\n"
                "  bv_decide\n\n"
                "end Proofs.MathBase\n",
                encoding="utf-8",
            )

            # 1. Initial clean build (emitting both C and Rust)
            s1 = build_project([app_zs])
            self.assertTrue(s1.all_verified, [r.error_message for r in s1.results])
            app_c = proj / "build" / "c" / "kernel_app.c"
            app_rs = proj / "build" / "rs" / "kernel_app.rs"
            self.assertTrue(app_c.is_file())
            self.assertTrue(app_rs.is_file())

            # 2. Warm cache hit when nothing changed
            s2 = build_project([app_zs])
            self.assertTrue(s2.all_verified)
            self.assertTrue(s2.results[0].cache_hit)

            # 3. Inject `sorry` into IMPORTED `proofs/MathBase.lean` and build ONLY `app_zs`!
            base_proof.write_text(
                "import Gen.MathBase\n"
                "namespace Proofs.MathBase\n"
                "theorem poisoned_lemma : False := by sorry\n"
                "end Proofs.MathBase\n",
                encoding="utf-8",
            )
            s3 = build_project([app_zs])
            self.assertFalse(s3.all_verified, "Transitive `sorry` in imported proof must fail top-level build!")
            self.assertFalse(app_c.exists(), "Quarantine failed to unlink kernel_app.c on imported proof failure!")
            self.assertFalse(app_rs.exists(), "Quarantine failed to unlink kernel_app.rs on imported proof failure!")
            mf3 = load_manifest(proj / "build" / "manifest.json")
            self.assertFalse(mf3["modules"]["KernelApp"]["verified"])

            # 4. Restore clean `proofs/MathBase.lean` -> re-verifies cleanly
            base_proof.write_text(
                "import Std.Tactic.BVDecide\n"
                "import Gen.MathBase\n"
                "namespace Proofs.MathBase\n"
                "open Gen.MathBase\n"
                "theorem helper_bound (x : Word) (h : SmallVal x = true) : (x * 2#64) < 200#64 := by\n"
                "  bv_decide\n"
                "end Proofs.MathBase\n",
                encoding="utf-8",
            )
            s4 = build_project([app_zs])
            self.assertTrue(s4.all_verified)
            self.assertTrue(app_c.is_file())

            # 5. Change implementation + weaken postcondition in IMPORTED `math_base.zs`
            #    (`x * 3` with `y < 500`, which passes `MathBaseGate` since `99 * 3 < 500`,
            #     but falsifies `kernel_app.zs`'s `must(d < 200)` since `99 * 3 = 297 >= 200`!)
            base_zs.write_text(
                "pred SmallVal(x: u64) {\n"
                "    x < 100\n"
                "}\n"
                "fn double_small(x: SmallVal) -> (y: u64)\n"
                "where (y < 500) {\n"
                "    return x * 3\n"
                "}\n",
                encoding="utf-8",
            )
            # Even before running Lean, `quarantine_if_dirty` sees the transitive `.zs` hash drift!
            quarantine_if_dirty(app_zs)
            self.assertFalse(app_c.exists(), "quarantine_if_dirty must unlink C output when imported .zs changes!")

            s5 = build_project([app_zs])
            self.assertFalse(s5.all_verified)
            self.assertFalse(app_c.exists())
            self.assertFalse(app_rs.exists())

    def test_cross_file_lsp_goto_definition_hover_and_references(self) -> None:
        """Verifies cross-module LSP navigation over stdio JSON-RPC on `examples/microkernel_boot.zs`:
        - `textDocument/definition` on `import frame_allocator` -> `examples/frame_allocator.zs`
        - `textDocument/definition` on `alloc_specific_frame` -> `fn alloc_specific_frame` in `frame_allocator.zs`
        - `textDocument/definition` on `ValidFrameIndex` -> `pred ValidFrameIndex` in `frame_allocator.zs`
        - `textDocument/hover` on `mint_root_cap` -> contract hover from `capability_vault.zs`
        - `textDocument/references` on `alloc_specific_frame` -> spans across `frame_allocator.zs` + `microkernel_boot.zs`
        """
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
        cv = threading.Condition()

        def reader() -> None:
            while True:
                msg = read_lsp_message(proc.stdout)
                if msg is None:
                    break
                with cv:
                    if "id" in msg:
                        responses[msg["id"]] = msg
                        cv.notify_all()

        t = threading.Thread(target=reader, daemon=True)
        t.start()

        def send_req(req_id: int, method: str, params: Any) -> Dict[str, Any]:
            write_lsp_message(proc.stdin, {"jsonrpc": "2.0", "id": req_id, "method": method, "params": params}, w_lock)
            deadline = time.time() + 20.0
            with cv:
                while req_id not in responses and time.time() < deadline:
                    cv.wait(timeout=0.5)
                self.assertIn(req_id, responses, f"Timed out waiting for LSP {method}")
                return responses[req_id]

        try:
            send_req(
                1,
                "initialize",
                {"processId": None, "rootUri": path_to_uri(ROOT_DIR), "capabilities": {}},
            )
            mb_path = EXAMPLES_DIR / "microkernel_boot.zs"
            fa_path = EXAMPLES_DIR / "frame_allocator.zs"
            mb_text = mb_path.read_text(encoding="utf-8")
            mb_uri = path_to_uri(mb_path)
            write_lsp_message(
                proc.stdin,
                {
                    "jsonrpc": "2.0",
                    "method": "textDocument/didOpen",
                    "params": {
                        "textDocument": {
                            "uri": mb_uri,
                            "languageId": "zensin",
                            "version": 1,
                            "text": mb_text,
                        }
                    },
                },
                w_lock,
            )

            lines = mb_text.splitlines()

            def pos_of(needle: str, offset: int = 2) -> Dict[str, int]:
                for ln_idx, ln in enumerate(lines):
                    col = ln.find(needle)
                    if col >= 0:
                        return {"line": ln_idx, "character": col + offset}
                raise AssertionError(f"Needle '{needle}' not found")

            # 1. Goto-definition on `import frame_allocator`
            imp_def = send_req(
                2,
                "textDocument/definition",
                {"textDocument": {"uri": mb_uri}, "position": pos_of("import frame_allocator", offset=10)},
            )["result"]
            self.assertIsNotNone(imp_def)
            self.assertEqual(uri_to_path(imp_def["uri"]).resolve(), fa_path.resolve())

            # 2. Goto-definition on imported function `alloc_specific_frame`
            fn_def = send_req(
                3,
                "textDocument/definition",
                {"textDocument": {"uri": mb_uri}, "position": pos_of("alloc_specific_frame(")},
            )["result"]
            self.assertIsNotNone(fn_def)
            self.assertEqual(uri_to_path(fn_def["uri"]).resolve(), fa_path.resolve())
            self.assertGreater(fn_def["range"]["start"]["line"], 35)

            # 3. Goto-definition on imported refinement predicate `ValidFrameIndex`
            pred_def = send_req(
                4,
                "textDocument/definition",
                {"textDocument": {"uri": mb_uri}, "position": pos_of("ValidFrameIndex")},
            )["result"]
            self.assertIsNotNone(pred_def)
            self.assertEqual(uri_to_path(pred_def["uri"]).resolve(), fa_path.resolve())

            # 4. Hover on imported `mint_root_cap`
            hov = send_req(
                5,
                "textDocument/hover",
                {"textDocument": {"uri": mb_uri}, "position": pos_of("mint_root_cap(")},
            )["result"]
            self.assertIsNotNone(hov)
            self.assertIn("mint_root_cap", hov["contents"]["value"])
            self.assertIn("ValidSlot", hov["contents"]["value"])

            # 5. Cross-file `textDocument/references` on `alloc_specific_frame`
            refs = send_req(
                6,
                "textDocument/references",
                {
                    "textDocument": {"uri": mb_uri},
                    "position": pos_of("alloc_specific_frame("),
                    "context": {"includeDeclaration": True},
                },
            )["result"]
            ref_files = {uri_to_path(r["uri"]).resolve() for r in refs}
            self.assertIn(mb_path.resolve(), ref_files)
            self.assertIn(fa_path.resolve(), ref_files)

            send_req(7, "shutdown", None)
            write_lsp_message(proc.stdin, {"jsonrpc": "2.0", "method": "exit", "params": None}, w_lock)
        finally:
            for stream in (proc.stdin, proc.stdout, proc.stderr):
                try:
                    if stream is not None:
                        stream.close()
                except Exception:
                    pass
            try:
                proc.kill()
                proc.wait(timeout=5)
            except Exception:
                pass

    @unittest.skipIf(GCC_BIN is None or RUSTC_BIN is None or NM_BIN is None, "gcc/rustc/nm missing")
    def test_composed_microkernel_boot_4way_equivalence_and_symbol_audit(self) -> None:
        """Executes the composed 6-file `examples/microkernel_boot.zs` program across ALL 4 backends:
          1. Authoritative Lean 4 Freestanding C11 (`build/c/microkernel_boot.c`, `Zensin.CompileC`)
          2. Python reference simulator (`load_python_module`)
          3. Bootstrap C11 oracle (`zsc.codegen_c.emit_c`)
          4. Bare-metal `#![no_std]` Rust (`zsc.codegen_rust.emit_rust` + `rustc -C panic=abort -O`)
        Verifying bit-for-bit agreement across transactional OOM rollback, dual-domain SV39 boot,
        page-fault containment, synchronous badged syscall-IPC rendezvous, and 1-bit SEU trapping,
        PLUS `nm -u` object-file symbol auditing confirming ONLY the 7 declared `ext fn` hardware
        hooks are undefined!
        """
        mb_zs = EXAMPLES_DIR / "microkernel_boot.zs"
        bsum = build_project([mb_zs])
        self.assertTrue(bsum.all_verified, [r.error_message for r in bsum.results])

        lean_c_path = BUILD_DIR / "c" / "microkernel_boot.c"
        self.assertTrue(lean_c_path.is_file())
        lean_c_src = lean_c_path.read_text(encoding="utf-8")
        self.assertIn("emitted directly by Lean 4 (Zensin.CompileC)", lean_c_src)

        # 1. Object-file undefined symbol audit (`nm -u`): ONLY the 7 declared `ext fn` CSR/UART hooks!
        declared_ext_hooks = {
            "hw_uart_putc",
            "hw_write_stvec",
            "hw_write_satp",
            "hw_sfence_vma",
            "hw_read_scause",
            "hw_read_sepc",
            "hw_write_sepc",
        }
        with tempfile.TemporaryDirectory() as tmpdir:
            obj_p = Path(tmpdir) / "mb.o"
            subprocess.run(
                [GCC_BIN, "-std=c11", "-ffreestanding", "-fno-stack-protector", "-O2", "-c", str(lean_c_path), "-o", str(obj_p)],
                check=True,
                capture_output=True,
            )
            nm_out = subprocess.run([NM_BIN, "-u", str(obj_p)], check=True, capture_output=True, text=True).stdout
            undef_syms = set()
            for ln in nm_out.splitlines():
                parts = ln.strip().split()
                if parts:
                    sym = parts[-1].lstrip("_")
                    undef_syms.add(sym)
            self.assertTrue(
                undef_syms.issubset(declared_ext_hooks),
                f"Unexpected undefined symbols outside declared `ext fn` boundary: {undef_syms - declared_ext_hooks}",
            )

        # 2. Run deterministic scenario in Python simulator
        checked = analyze_file(mb_zs, project_root=ROOT_DIR)
        py_mod = load_python_module(checked)
        py_mod.reset_all_mem()

        hw_state = {"scause": 8, "sepc": 0x8020_0100, "stvec": 0, "satp": 0, "sfence": 0, "uart": []}
        py_mod.register_ext("hw_uart_putc", lambda b: hw_state["uart"].append(b))
        py_mod.register_ext("hw_write_stvec", lambda v: hw_state.__setitem__("stvec", v))
        py_mod.register_ext("hw_write_satp", lambda v: hw_state.__setitem__("satp", v))
        py_mod.register_ext("hw_sfence_vma", lambda: hw_state.__setitem__("sfence", hw_state["sfence"] + 1))
        py_mod.register_ext("hw_read_scause", lambda: hw_state["scause"])
        py_mod.register_ext("hw_read_sepc", lambda: hw_state["sepc"])
        py_mod.register_ext("hw_write_sepc", lambda v: hw_state.__setitem__("sepc", v))

        # Step A: Pre-allocate frame 5, then test transactional OOM rollback on (4, 5)
        pre_pa5 = py_mod.alloc_specific_frame(5)
        oom_res = py_mod.boot_partition_domain(4, 5, 1, 0x8000_1000, 0, 3, 1, 10)
        f4_after_rb = int(py_mod.is_frame_allocated(4))

        # Step B: Boot Receiver Partition (frames 0 & 1, ASID 1, cap_slot 0, tid 1, dom 10)
        #         and Sender Partition   (frames 2 & 3, ASID 2, cap_slot 1, tid 2, dom 20)
        satp_recv = py_mod.boot_partition_domain(0, 1, 1, 0x8000_1000, 0, 3, 1, 10)
        satp_send = py_mod.boot_partition_domain(2, 3, 2, 0x8000_1000, 1, 7, 2, 20)

        # Step C: Establish badged IPC channel on ep 0 (recv=1 cslot=0, send=2 cslot=1, badge=0xABCD0042)
        py_mod.establish_badged_ipc_channel(0, 1, 2, 0, 1, 0xABCD0042)
        wait_rc = py_mod.ipc_wait_recv(1, 0)

        # Step D: Store page fault (`scause = 15`) -> contained `STATUS_DENIED` (0)
        hw_state["scause"] = 15
        pf_rc = py_mod.dispatch_verified_syscall_ipc(2, 1, 0x8000_3010, 1, 1, 0x1111_2222)

        # Step E: U-mode `ecall` (`scause = 8`) -> authorized `IPC_OK` (1), delivers payload + badge!
        hw_state["scause"] = 8
        ipc_rc = py_mod.dispatch_verified_syscall_ipc(2, 1, 0x8000_3010, 5, 1, 0xCAFE_BABE_1234_5678)
        delivered_msg = py_mod.read_thread_msg(1)
        delivered_badge = py_mod.read_thread_badge(1)
        recv_state = py_mod.read_thread_state(1)

        # Step F: Inject 1-bit SEU flip into `cap_table[1 * 4 + 2]` (perms word of sender cap_slot 1)
        py_mod.cap_table[1 * 4 + 2] ^= (1 << 1)
        seu_rc = py_mod.dispatch_verified_syscall_ipc(2, 1, 0x8000_3010, 1, 1, 0x9999)

        expected_trace = [
            pre_pa5,
            oom_res,
            f4_after_rb,
            satp_recv,
            satp_send,
            wait_rc,
            pf_rc,
            ipc_rc,
            delivered_msg,
            delivered_badge,
            recv_state,
            seu_rc,
            hw_state["sepc"],
            hw_state["sfence"],
            len(hw_state["uart"]),
            *list(py_mod.kernel_counters),
        ]
        self.assertEqual(oom_res, 0)
        self.assertEqual(f4_after_rb, 0)
        self.assertEqual(ipc_rc, 1)
        self.assertEqual(delivered_msg, 0xCAFE_BABE_1234_5678)
        self.assertEqual(delivered_badge, 0xABCD0042)
        self.assertEqual(seu_rc, 0xDEAD)
        self.assertEqual(bytes(hw_state["uart"]), b"ZS0\nZS0\n!..")

        # 3. Shared C harness for Lean C11, Bootstrap C11, and `#![no_std]` Rust
        c_harness_body = """
#include <stdio.h>
#include <inttypes.h>

static uint64_t g_scause = 8ULL;
static uint64_t g_sepc = 0x80200100ULL;
static uint64_t g_stvec = 0ULL;
static uint64_t g_satp = 0ULL;
static uint64_t g_sfence = 0ULL;
static uint64_t g_uart_len = 0ULL;

void hw_uart_putc(uint64_t b) { (void)b; g_uart_len++; }
void hw_write_stvec(uint64_t v) { g_stvec = v; }
void hw_write_satp(uint64_t v) { g_satp = v; }
void hw_sfence_vma(void) { g_sfence++; }
uint64_t hw_read_scause(void) { return g_scause; }
uint64_t hw_read_sepc(void) { return g_sepc; }
void hw_write_sepc(uint64_t v) { g_sepc = v; }

int main(void) {
    uint64_t pre_pa5 = alloc_specific_frame(5ULL);
    uint64_t oom_res = boot_partition_domain(4ULL, 5ULL, 1ULL, 0x80001000ULL, 0ULL, 3ULL, 1ULL, 10ULL);
    uint64_t f4_after_rb = is_frame_allocated(4ULL) ? 1ULL : 0ULL;

    uint64_t satp_recv = boot_partition_domain(0ULL, 1ULL, 1ULL, 0x80001000ULL, 0ULL, 3ULL, 1ULL, 10ULL);
    uint64_t satp_send = boot_partition_domain(2ULL, 3ULL, 2ULL, 0x80001000ULL, 1ULL, 7ULL, 2ULL, 20ULL);

    establish_badged_ipc_channel(0ULL, 1ULL, 2ULL, 0ULL, 1ULL, 0xABCD0042ULL);
    uint64_t wait_rc = ipc_wait_recv(1ULL, 0ULL);

    g_scause = 15ULL;
    uint64_t pf_rc = dispatch_verified_syscall_ipc(2ULL, 1ULL, 0x80003010ULL, 1ULL, 1ULL, 0x11112222ULL);

    g_scause = 8ULL;
    uint64_t ipc_rc = dispatch_verified_syscall_ipc(2ULL, 1ULL, 0x80003010ULL, 5ULL, 1ULL, 0xCAFEBABE12345678ULL);
    uint64_t delivered_msg = read_thread_msg(1ULL);
    uint64_t delivered_badge = read_thread_badge(1ULL);
    uint64_t recv_state = read_thread_state(1ULL);

    cap_table[1 * 4 + 2] ^= (1ULL << 1);
    uint64_t seu_rc = dispatch_verified_syscall_ipc(2ULL, 1ULL, 0x80003010ULL, 1ULL, 1ULL, 0x9999ULL);

    uint64_t out[19] = {
        pre_pa5, oom_res, f4_after_rb, satp_recv, satp_send, wait_rc, pf_rc, ipc_rc,
        delivered_msg, delivered_badge, recv_state, seu_rc, g_sepc, g_sfence, g_uart_len,
        kernel_counters[0], kernel_counters[1], kernel_counters[2], kernel_counters[3]
    };
    for (int i = 0; i < 19; ++i) {
        printf("%s%" PRIu64, (i ? " " : ""), out[i]);
    }
    printf("\\n");
    return 0;
}
"""

        with tempfile.TemporaryDirectory() as tmpdir:
            tmp = Path(tmpdir)

            # (A) Lean 4 Freestanding C11 (`Zensin.CompileC`)
            lean_drv = tmp / "lean_mb.c"
            lean_exe = tmp / "lean_mb.exe"
            lean_drv.write_text(lean_c_src + "\n" + c_harness_body, encoding="utf-8")
            subprocess.run(
                [
                    GCC_BIN,
                    "-std=c11",
                    "-Wall",
                    "-Wextra",
                    "-Werror",
                    "-Wno-unused-function",
                    "-pedantic",
                    "-O2",
                    str(lean_drv),
                    "-o",
                    str(lean_exe),
                ],
                check=True,
                capture_output=True,
            )
            lean_trace = [
                int(x)
                for x in subprocess.run([str(lean_exe)], check=True, capture_output=True, text=True).stdout.strip().split()
            ]

            # (B) Bootstrap Python C11 (`zsc.codegen_c.emit_c`)
            boot_drv = tmp / "boot_mb.c"
            boot_exe = tmp / "boot_mb.exe"
            boot_drv.write_text(emit_c(checked) + "\n" + c_harness_body, encoding="utf-8")
            subprocess.run([GCC_BIN, "-std=c11", "-O2", str(boot_drv), "-o", str(boot_exe)], check=True, capture_output=True)
            boot_trace = [
                int(x)
                for x in subprocess.run([str(boot_exe)], check=True, capture_output=True, text=True).stdout.strip().split()
            ]

            # (C) Bare-Metal `#![no_std]` Rust (`rustc --emit=obj -C panic=abort -O`)
            rs_file = tmp / "mb.rs"
            rs_obj = tmp / "mb_rs.o"
            rs_drv = tmp / "mb_rs_drv.c"
            rs_exe = tmp / "mb_rs.exe"
            rs_file.write_text(emit_rust(checked, include_no_std_attr=True, extern_c_abi=True), encoding="utf-8")
            subprocess.run(
                [RUSTC_BIN, "--edition=2021", "--crate-type=lib", "--emit=obj", "-C", "panic=abort", "-O", str(rs_file), "-o", str(rs_obj)],
                check=True,
                capture_output=True,
            )
            rs_extern_decls = """
#include <stdint.h>
#include <stdbool.h>
extern uint64_t cap_table[64];
extern uint64_t kernel_counters[4];
extern uint64_t alloc_specific_frame(uint64_t);
extern bool is_frame_allocated(uint64_t);
extern uint64_t boot_partition_domain(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
extern void establish_badged_ipc_channel(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
extern uint64_t ipc_wait_recv(uint64_t, uint64_t);
extern uint64_t dispatch_verified_syscall_ipc(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
extern uint64_t read_thread_msg(uint64_t);
extern uint64_t read_thread_badge(uint64_t);
extern uint64_t read_thread_state(uint64_t);
"""
            rs_drv.write_text(rs_extern_decls + "\n" + c_harness_body, encoding="utf-8")
            subprocess.run([GCC_BIN, "-std=c11", "-O2", str(rs_drv), str(rs_obj), "-o", str(rs_exe)], check=True, capture_output=True)
            rs_trace = [
                int(x)
                for x in subprocess.run([str(rs_exe)], check=True, capture_output=True, text=True).stdout.strip().split()
            ]

        self.assertEqual(expected_trace, lean_trace)
        self.assertEqual(expected_trace, boot_trace)
        self.assertEqual(expected_trace, rs_trace)


if __name__ == "__main__":
    unittest.main()
