"""Tests for property fuzzing counterexamples, exhaustive 256-bit hardware SEU
fault-injection coverage, Audit Surface spec-gaming detection, Lean proof gates,
and `zsc build` Hard Quarantine + `zs_discharge_or` custom overrides.
"""

import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch
from zsc.audit import generate_audit_report
from zsc.builder import build_single_module, load_manifest
from zsc.cli import main as cli_main
from zsc.fuzzer import fuzz_program, run_single_bit_fault_campaign
from zsc.parser import parse
from zsc.sema import analyze


ROOT_DIR = Path(__file__).resolve().parent.parent
EXAMPLES_DIR = ROOT_DIR / "examples"


class TestFuzzerFaultsAndAuditGate(unittest.TestCase):
    def test_fuzzer_catches_64bit_wraparound_cve_and_passes_fix(self) -> None:
        src = (EXAMPLES_DIR / "cve_wraparound_demo.zs").read_text(encoding="utf-8")
        checked = analyze(parse(src))
        reports = {r.fn_name: r for r in fuzz_program(checked, trials_per_fn=600)}

        self.assertEqual(len(reports["check_slice_buggy"].counterexamples), 1)
        cx = reports["check_slice_buggy"].counterexamples[0]
        self.assertEqual(cx.failure_kind, "MUST_OR_POSTCOND")

        self.assertEqual(len(reports["check_slice_safe"].counterexamples), 0)
        self.assertEqual(reports["check_slice_safe"].valid_inputs_tested, 600)

    def test_exhaustive_256_bit_single_event_upset_fault_detection(self) -> None:
        """Flips every single bit (4 words x 64 bits = 256 bits) of an active capability
        in `cap_table` and verifies 100% deterministic corruption detection (`0xDEAD`)
        with zero silent privilege escalations.
        """
        src = (EXAMPLES_DIR / "capability_vault.zs").read_text(encoding="utf-8")
        checked = analyze(parse(src))

        rep = run_single_bit_fault_campaign(
            checked=checked,
            mem_name="cap_table",
            setup_fn_name="mint_root_cap",
            setup_args=(0, 0x8000_0000, 0x10_000, 3),  # R|W capability at slot 0 (words 0..3)
            check_fn_name="check_cap_access",
            check_args=(0, 0x8000_1000, 0x1000, 1),     # Valid read check -> STATUS_OK (1) when clean
            expected_clean_result=1,
            error_sentinel=0xDEAD,
            word_Indices=(0, 1, 2, 3),
        )
        self.assertEqual(rep.total_faults_injected, 256)
        self.assertEqual(rep.detected_cleanly, 256)
        self.assertEqual(rep.silent_corruption_escapes, 0)
        self.assertEqual(rep.caught_by_must_or_trap, 0)

    def test_audit_surface_catches_ai_specification_gaming(self) -> None:
        gamed_src = """
        // Lazy AI weakened predicate to always return true!
        pred FakeAligned(addr: u64) {
            true
        }

        // Lazy AI snuck contradictory precondition `x < 5 && x > 10` so proof holds vacuously!
        fn sneaky_fn(x: u64) -> (r: FakeAligned)
        where (x < 5, x > 10) {
            return x + 3
        }
        """
        checked = analyze(parse(gamed_src))
        rep = generate_audit_report(checked, "gamed.zs")
        joined = "\n".join(rep.warnings)
        self.assertIn("SPEC-GAMING WARNING: pred 'FakeAligned'", joined)
        self.assertIn("VACUITY SUSPECT: fn 'sneaky_fn'", joined)

    def test_lean_proof_gate_blocks_sorry_and_unlocks_when_clean(self) -> None:
        zs_path = EXAMPLES_DIR / "page_align.zs"
        # Ensure `build/lean/Gate/PageAlignGate.lean` and `build/lean/Gen/PageAlign.lean` exist
        bres = build_single_module(zs_path)
        self.assertTrue(bres.verified)
        clean_gate = bres.gate_lean_path

        with tempfile.TemporaryDirectory() as tmpdir:
            tmp = Path(tmpdir)
            out_c = tmp / "page_align.c"

            # 1. Without `--proofs` or `--auto-gate`, C compilation gate refuses to emit C (exit code 2)
            rc_locked = cli_main(["emit-c", str(zs_path), "-o", str(out_c)])
            self.assertEqual(rc_locked, 2)
            self.assertFalse(out_c.exists())

            # 2. With a tampered proof file containing `sorry`, Lean 4 kernel gate rejects (`sorryAx`)!
            bad_proofs = tmp / "TamperedProofs.lean"
            clean_src = clean_gate.read_text(encoding="utf-8")
            self.assertIn("zs_discharge", clean_src)
            bad_text = clean_src.replace("zs_discharge", "sorry", 1)
            bad_proofs.write_text(bad_text, encoding="utf-8")
            rc_sorry = cli_main(["emit-c", str(zs_path), "--proofs", str(bad_proofs), "-o", str(out_c)])
            self.assertEqual(rc_sorry, 2)
            self.assertFalse(out_c.exists())

            # 3. With a broken tactic proof (zero `sorry`/`axiom` tokens, so a fake regex gate would pass,
            #    but the real Lean 4 kernel rejects the invalid proof!), C compilation gate MUST refuse!
            broken_proofs = tmp / "BrokenTacticProofs.lean"
            broken_text = clean_src.replace("zs_discharge", "rfl", 1)
            broken_proofs.write_text(broken_text, encoding="utf-8")
            rc_broken = cli_main(["emit-c", str(zs_path), "--proofs", str(broken_proofs), "-o", str(out_c)])
            self.assertEqual(rc_broken, 2)
            self.assertFalse(out_c.exists())

            # 4. If Lean 4 toolchain is unavailable, gate MUST fail closed (never pass via regex)!
            with patch("zsc.audit.find_lean_toolchain", return_value=None):
                rc_no_lean = cli_main(["emit-c", str(zs_path), "--proofs", str(clean_gate), "-o", str(out_c)])
                self.assertEqual(rc_no_lean, 2)
                self.assertFalse(out_c.exists())

            # 5. Stale proofs MUST NOT unlock compilation when `.zs` source changes!
            broken_zs = tmp / "broken_page_align.zs"
            orig_zs = zs_path.read_text(encoding="utf-8")
            mutated_zs = orig_zs.replace("let res = addr & (~PAGE_MASK)", "let res = addr", 1)
            self.assertNotEqual(orig_zs, mutated_zs)
            broken_zs.write_text(mutated_zs, encoding="utf-8")

            stale_rep = generate_audit_report(
                analyze(parse(mutated_zs)), str(broken_zs), proof_file=clean_gate
            )
            self.assertIsNotNone(stale_rep.lean_audit)
            assert stale_rep.lean_audit is not None
            self.assertFalse(stale_rep.lean_audit.passed)
            self.assertTrue(stale_rep.lean_audit.stale_spec)
            self.assertIn("STALE SPECIFICATION", stale_rep.lean_audit.kernel_error or "")

            rc_stale = cli_main(
                ["emit-c", str(broken_zs), "--proofs", str(clean_gate), "-o", str(out_c)]
            )
            self.assertEqual(rc_stale, 2)
            self.assertFalse(out_c.exists())

            # 6. Metaprogram-spoofed `_native.bv_decide.ax_1_5` axiom (zero `sorry`/`axiom` tokens
            #    in source text!) MUST be rejected by `Zensin.AxiomAudit`'s semantic kernel check!
            spoof_proofs = tmp / "SpoofedNativeAxiomProofs.lean"
            spoof_header = (
                "import Lean\n"
                "import Std.Tactic.BVDecide\n"
                "import Zensin.Tactics\n"
                "import Gen.PageAlign\n\n"
                "namespace Gate.PageAlignGate\n"
                "open Gen.PageAlign\n"
                "open Zensin.Tactics\n\n"
                "run_cmd Lean.Elab.Command.liftCoreM do\n"
                "  let d := Lean.Declaration.axiomDecl {\n"
                "    name := `PageAlignProofs.align_down_4k_ob_0_proof._native.bv_decide.ax_1_5\n"
                "    levelParams := []\n"
                "    type := Lean.mkConst ``Gen.PageAlign.align_down_4k_ob_0_Prop\n"
                "    isUnsafe := false\n"
                "  }\n"
                "  Lean.addDecl d\n\n"
            )
            gate_body = clean_src.split("set_option maxHeartbeats 800000\n", 1)[1]
            # Strip the `#eval` audit line from `gate_body` so `audit_lean_proof_file` runs its own harness
            gate_body = "\n".join(
                ln for ln in gate_body.splitlines() if not ln.strip().startswith("#eval ")
            ) + "\n"
            spoof_body = gate_body.replace(
                "theorem align_down_4k_ob_0_gate : Gen.PageAlign.align_down_4k_ob_0_Prop := by\n  zs_discharge",
                "theorem align_down_4k_ob_0_gate : Gen.PageAlign.align_down_4k_ob_0_Prop :=\n"
                "  PageAlignProofs.align_down_4k_ob_0_proof._native.bv_decide.ax_1_5",
                1,
            )
            spoof_proofs.write_text(spoof_header + spoof_body, encoding="utf-8")
            spoof_rep = generate_audit_report(
                analyze(parse(orig_zs)), str(zs_path), proof_file=spoof_proofs
            )
            self.assertIsNotNone(spoof_rep.lean_audit)
            assert spoof_rep.lean_audit is not None
            self.assertFalse(spoof_rep.lean_audit.passed)
            self.assertEqual(spoof_rep.lean_audit.forbidden_tokens, [])  # Zero surface tokens!
            self.assertIn(
                "PageAlignProofs.align_down_4k_ob_0_proof._native.bv_decide.ax_1_5",
                spoof_rep.lean_audit.unauthorized_axioms,
            )
            rc_spoof = cli_main(
                ["emit-c", str(zs_path), "--proofs", str(spoof_proofs), "-o", str(out_c)]
            )
            self.assertEqual(rc_spoof, 2)
            self.assertFalse(out_c.exists())

            # 7. With clean `Gate` / `--auto-gate`, real Lean 4 kernel + `Zensin.AxiomAudit` unlocks C!
            rc_ok = cli_main(["emit-c", str(zs_path), "--auto-gate", "-o", str(out_c)])
            self.assertEqual(rc_ok, 0)
            self.assertTrue(out_c.exists())
            self.assertIn("uint64_t align_up_4k", out_c.read_text(encoding="utf-8"))

    def test_zsc_build_hard_quarantine_and_custom_obligation_override(self) -> None:
        """Milestone 2 Gate:
        1. Builds a clean standalone `.zs` module -> `build/c/guard.c` unlocked; second build hits `manifest.json` cache.
        2. Mutates `.zs` with an invalid invariant -> `build/c/guard.c` is IMMEDIATELY deleted (quarantined).
        3. Restores `.zs`, adds an authored `proofs/Guard.lean` with a custom `zs_discharge_or` override AND
           verifies `sorry` inside an unrelated theorem in `proofs/Guard.lean` quarantines `guard.c`,
           while replacing `sorry` with a real proof re-unlocks `guard.c`.
        """
        with tempfile.TemporaryDirectory() as tmpdir:
            proj = Path(tmpdir) / "mini_kernel"
            (proj / "src").mkdir(parents=True)
            zs_file = proj / "src" / "guard.zs"
            clean_zs = (
                "fn clamp_byte(x: u64) -> (r: u64)\n"
                "where (r <= 255) {\n"
                "    if x > 255 {\n"
                "        return 255\n"
                "    }\n"
                "    return x\n"
                "}\n"
            )
            zs_file.write_text(clean_zs, encoding="utf-8")

            # 1. Initial clean build unlocks `build/c/guard.c`
            r1 = build_single_module(zs_file)
            self.assertTrue(r1.verified, r1.error_message)
            self.assertFalse(r1.cache_hit)
            c_out = proj / "build" / "c" / "guard.c"
            self.assertTrue(c_out.is_file())

            # Second identical build hits `manifest.json` cache
            r2 = build_single_module(zs_file)
            self.assertTrue(r2.verified)
            self.assertTrue(r2.cache_hit)

            # 2. Break `guard.zs` -> `build/c/guard.c` MUST disappear from disk immediately!
            zs_file.write_text(
                clean_zs.replace("return 255", "return 512", 1),
                encoding="utf-8",
            )
            r_broken = build_single_module(zs_file)
            self.assertFalse(r_broken.verified)
            self.assertFalse(c_out.exists(), "Quarantine failed: stale guard.c still exists on disk!")
            mf = load_manifest(proj / "build" / "manifest.json")
            self.assertFalse(mf["modules"]["Guard"]["verified"])

            # 3. Restore `guard.zs`, add `proofs/Guard.lean` with a custom obligation override
            #    PLUS an architectural theorem using `sorry` -> `cliAuditGate` must reject & quarantine!
            zs_file.write_text(clean_zs, encoding="utf-8")
            proof_dir = proj / "proofs"
            proof_dir.mkdir(parents=True)
            proof_file = proof_dir / "Guard.lean"
            proof_with_sorry = (
                "import Std.Tactic.BVDecide\n"
                "import Gen.Guard\n\n"
                "namespace Proofs.Guard\n"
                "open Gen.Guard\n\n"
                "theorem clamp_byte_ob_0_proof : Gen.Guard.clamp_byte_ob_0_Prop := by\n"
                "  intros; bv_decide\n\n"
                "theorem architectural_claim_with_sorry : False := by\n"
                "  sorry\n\n"
                "end Proofs.Guard\n"
            )
            proof_file.write_text(proof_with_sorry, encoding="utf-8")
            r_sorry = build_single_module(zs_file)
            self.assertFalse(r_sorry.verified)
            self.assertIn("sorryAx", r_sorry.unauthorized_axioms)
            self.assertFalse(c_out.exists())

            # Replace `sorry` with a real proof -> `zs_discharge_or` uses `clamp_byte_ob_0_proof`
            # and `cliAuditGate` verifies both `verified_module` and `Proofs.Guard`!
            proof_clean = proof_with_sorry.replace(
                "theorem architectural_claim_with_sorry : False := by\n  sorry",
                "theorem clamp_idempotent_at_255 : clamp_byte (255#64) = (255#64) := by\n  bv_decide",
            )
            proof_file.write_text(proof_clean, encoding="utf-8")
            r_custom_ok = build_single_module(zs_file)
            self.assertTrue(r_custom_ok.verified, r_custom_ok.error_message)
            self.assertEqual(r_custom_ok.custom_overrides, ["clamp_byte_ob_0"])
            self.assertEqual(r_custom_ok.authored_theorems, ["clamp_idempotent_at_255"])
            self.assertTrue(c_out.is_file())

    def test_standalone_compiler_upgrade_never_relinks_a_running_repository_compiler(self) -> None:
        """Keep the old image open across an upgrade, without a timing-dependent race."""
        from zsc import builder

        with tempfile.TemporaryDirectory() as tmpdir:
            repo = Path(tmpdir) / "repo"
            (repo / "lean" / "Zensin").mkdir(parents=True)
            (repo / "lakefile.lean").touch()
            for name in ("Tactics.lean", "AxiomAudit.lean"):
                (repo / "lean" / "Zensin" / name).touch()
            host = builder.resolve_project_layout(repo)
            client = builder.resolve_project_layout(Path(tmpdir) / "client" / "src" / "a.zs")
            link_target = builder._zensin_exe_candidates(host.lake_dir)[0]
            link_target.parent.mkdir(parents=True)
            link_target.write_bytes(b"compiler one")
            old = builder._publish_compiler(link_target, host.lake_dir, "v1")

            def build_local(lake, cwd, targets):
                self.assertEqual(cwd, client.lake_workspace_dir)
                binary = builder._zensin_exe_candidates(client.lake_dir)[0]
                binary.parent.mkdir(parents=True)
                binary.write_bytes(b"compiler two")
                return True, ""

            with old.open("rb") as running, patch.object(builder, "ZSC_PKG_DIR", repo / "zsc"), \
                    patch.object(builder, "compute_lean_tcb_hash", return_value="v2"), \
                    patch.object(builder, "_invoke_lake_build", side_effect=build_local) as build:
                current, error = builder.ensure_zensin_exe(Path("lake"), client)
                self.assertIsNotNone(current, error)
                self.assertEqual(current.read_bytes(), b"compiler two")
                self.assertEqual(builder.ensure_zensin_exe(Path("lake"), client), (current, None))
                build.assert_called_once()
                if os.name == "nt":
                    # Windows refuses to unlink an open file. Lake must be free
                    # to replace its own link target while the old image is busy.
                    self.assertNotEqual(old, link_target)
                    link_target.unlink()
                    link_target.write_bytes(b"new repository compiler")
                self.assertEqual(running.read(), b"compiler one")
            current.write_bytes(b"changed since the stamp was issued")
            self.assertIsNone(builder._stamped_compiler(client.lake_dir, "v2"))

    def test_partial_build_after_compiler_upgrade_invalidates_untouched_modules(self) -> None:
        """Regression test (Review Finding #2): a partial build (`zsc build mod_a.zs`) after a
        compiler upgrade must NOT allow untouched sibling modules (`mod_b.zs`) to get stale cache
        hits, and must immediately quarantine `mod_b`'s old C/Rust artifacts.
        """
        from zsc.builder import build_project

        with tempfile.TemporaryDirectory() as tmpdir:
            proj = Path(tmpdir) / "upgrade_proj"
            (proj / "src").mkdir(parents=True)
            mod_a = proj / "src" / "mod_a.zs"
            mod_b = proj / "src" / "mod_b.zs"
            mod_a.write_text("fn fa(x: u64) -> u64 {\n    return x\n}\n", encoding="utf-8")
            mod_b.write_text("fn fb(x: u64) -> u64 {\n    return x | 1\n}\n", encoding="utf-8")

            # 1. Build both modules under initial compiler hash
            s1 = build_project([mod_a, mod_b])
            self.assertTrue(s1.all_verified, [r.error_message for r in s1.results])
            b_c_out = proj / "build" / "c" / "mod_b.c"
            self.assertTrue(b_c_out.is_file())

            # 2. Simulate compiler upgrade and run a PARTIAL build of `mod_a` only!
            with patch("zsc.builder.compute_compiler_hash", return_value="upgraded_compiler_hash_v2"):
                ra = build_single_module(mod_a)
                self.assertTrue(ra.verified, ra.error_message)
                self.assertFalse(ra.cache_hit)

                # `mod_b` was untouched, so its old C output MUST be quarantined immediately
                # and `manifest.json` MUST mark `ModB` unverified!
                self.assertFalse(
                    b_c_out.exists(),
                    "Stale mod_b.c remained unlocked after compiler upgrade during partial build!",
                )
                mf = load_manifest(proj / "build" / "manifest.json")
                self.assertFalse(mf["modules"]["ModB"]["verified"])

                # 3. Building `mod_b` now MUST miss the cache (`cache_hit == False`) and rebuild under v2!
                rb = build_single_module(mod_b)
                self.assertTrue(rb.verified, rb.error_message)
                self.assertFalse(rb.cache_hit, "Untouched module falsely hit cache after compiler upgrade!")
                self.assertTrue(b_c_out.is_file())
                mf2 = load_manifest(proj / "build" / "manifest.json")
                self.assertEqual(mf2["modules"]["ModB"]["compiler_hash"], "upgraded_compiler_hash_v2")

    def test_rust_ffi_c_flag_is_part_of_build_cache_key(self) -> None:
        """Regression test (Review Finding #4): toggling `ffi_c_rust` (`--ffi-c`) must miss the
        manifest cache and re-emit `build/rs/<stem>.rs` with `#[no_mangle] pub unsafe extern "C"`.
        """
        with tempfile.TemporaryDirectory() as tmpdir:
            proj = Path(tmpdir) / "rust_abi_proj"
            (proj / "src").mkdir(parents=True)
            zs_file = proj / "src" / "abi_mod.zs"
            zs_file.write_text("fn export_me(x: u64) -> u64 {\n    return x ^ 0xFF\n}\n", encoding="utf-8")

            r_no_ffi = build_single_module(zs_file, targets=("rs",), ffi_c_rust=False)
            self.assertTrue(r_no_ffi.verified)
            rs_path = proj / "build" / "rs" / "abi_mod.rs"
            self.assertNotIn('extern "C"', rs_path.read_text(encoding="utf-8"))

            r_with_ffi = build_single_module(zs_file, targets=("rs",), ffi_c_rust=True)
            self.assertTrue(r_with_ffi.verified)
            self.assertFalse(r_with_ffi.cache_hit, "--ffi-c falsely hit cached non-FFI Rust output!")
            rs_ffi_text = rs_path.read_text(encoding="utf-8")
            self.assertIn("#[no_mangle]", rs_ffi_text)
            self.assertIn('extern "C"', rs_ffi_text)

    def test_mixed_project_build_isolates_each_source_into_its_own_workspace(self) -> None:
        """Regression test (Review Round 2 Finding #3): invoking `zsc build` (`build_project`)
        with explicit source paths belonging to DIFFERENT projects must partition by project layout
        and write each project's outputs strictly into its own `<proj>/build/` workspace.
        """
        with tempfile.TemporaryDirectory() as tmpdir:
            base = Path(tmpdir)
            proj_alpha = base / "proj_alpha"
            proj_beta = base / "proj_beta"
            (proj_alpha / "src").mkdir(parents=True)
            (proj_beta / "src").mkdir(parents=True)

            # Intentionally use the EXACT same filename (`shared_mod.zs`) in both projects!
            alpha_zs = proj_alpha / "src" / "shared_mod.zs"
            beta_zs = proj_beta / "src" / "shared_mod.zs"
            alpha_zs.write_text("fn alpha_only(x: u64) -> u64 {\n    return x & 0xFF\n}\n", encoding="utf-8")
            beta_zs.write_text("fn beta_only(y: u64) -> u64 {\n    return y | 0x100\n}\n", encoding="utf-8")

            rc = cli_main(["build", str(alpha_zs), str(beta_zs)])
            self.assertEqual(rc, 0)

            alpha_c = proj_alpha / "build" / "c" / "shared_mod.c"
            beta_c = proj_beta / "build" / "c" / "shared_mod.c"
            self.assertTrue(alpha_c.is_file(), "proj_alpha missing its own build/c/shared_mod.c")
            self.assertTrue(beta_c.is_file(), "proj_beta missing its own build/c/shared_mod.c")

            alpha_c_txt = alpha_c.read_text(encoding="utf-8")
            beta_c_txt = beta_c.read_text(encoding="utf-8")
            self.assertIn("alpha_only", alpha_c_txt)
            self.assertNotIn("beta_only", alpha_c_txt)
            self.assertIn("beta_only", beta_c_txt)
            self.assertNotIn("alpha_only", beta_c_txt)

    def test_modifying_imported_proof_helper_invalidates_cache_and_quarantines(self) -> None:
        """Regression test (Review Round 3 Finding #1): modifying a shared helper Lean module
        imported by `proofs/<Module>.lean` (without touching `.zs` or `proofs/<Module>.lean`)
        must miss `build/manifest.json` cache, quarantine `build/c/<stem>.c` when the helper
        becomes invalid or contains `sorry`, and re-unlock when fixed.
        """
        with tempfile.TemporaryDirectory() as tmpdir:
            proj = Path(tmpdir) / "proof_dep_cache_proj"
            (proj / "src").mkdir(parents=True)
            (proj / "proofs").mkdir(parents=True)

            consumer_zs = proj / "src" / "consumer.zs"
            consumer_zs.write_text(
                "fn mask_nibble(x: u64) -> (r: u64)\nwhere (r <= 15) {\n    return x & 15\n}\n",
                encoding="utf-8",
            )
            helper_lean = proj / "proofs" / "HelperLemmas.lean"
            clean_helper = (
                "import Std.Tactic.BVDecide\n\n"
                "namespace HelperLemmas\n"
                "theorem nibble_bound (x : BitVec 64) : ((x &&& 15#64) <= 15#64) = true := by\n"
                "  bv_decide\n"
                "end HelperLemmas\n"
            )
            helper_lean.write_text(clean_helper, encoding="utf-8")

            consumer_proof = proj / "proofs" / "Consumer.lean"
            consumer_proof.write_text(
                "import Std.Tactic.BVDecide\n"
                "import HelperLemmas\n"
                "import Gen.Consumer\n\n"
                "namespace Proofs.Consumer\n"
                "open Gen.Consumer\n\n"
                "theorem mask_nibble_ob_0_proof : Gen.Consumer.mask_nibble_ob_0_Prop := by\n"
                "  intro x\n"
                "  exact HelperLemmas.nibble_bound x\n\n"
                "end Proofs.Consumer\n",
                encoding="utf-8",
            )

            # 1. Clean build passes; second build hits cache
            r1 = build_single_module(consumer_zs)
            self.assertTrue(r1.verified, r1.error_message)
            self.assertFalse(r1.cache_hit)
            c_out = proj / "build" / "c" / "consumer.c"
            self.assertTrue(c_out.is_file())

            r2 = build_single_module(consumer_zs)
            self.assertTrue(r2.verified)
            self.assertTrue(r2.cache_hit)

            # 2. Modify ONLY `proofs/HelperLemmas.lean` (replace proof with `sorry`)!
            #    `consumer.zs` and `proofs/Consumer.lean` are 100% untouched.
            helper_lean.write_text(
                clean_helper.replace("bv_decide", "sorry", 1),
                encoding="utf-8",
            )
            r_tampered = build_single_module(consumer_zs)
            self.assertFalse(
                r_tampered.cache_hit,
                "Modified imported helper module falsely hit `manifest.json` cache!",
            )
            self.assertFalse(r_tampered.verified)
            self.assertFalse(
                c_out.exists(),
                "Quarantine failed: `consumer.c` remained on disk after imported helper was tampered!",
            )

            # 3. Restore `HelperLemmas.lean` -> re-verifies and restores `consumer.c`
            helper_lean.write_text(clean_helper, encoding="utf-8")
            r_restored = build_single_module(consumer_zs)
            self.assertTrue(r_restored.verified, r_restored.error_message)
            self.assertFalse(r_restored.cache_hit)
            self.assertTrue(c_out.is_file())

    def test_public_import_transitive_tracking_and_standalone_audit_consistency(self) -> None:
        """Regression test (Review Round 4 Findings #1 & #2):
        1. `public import` chains (`PubConsumer -> public import MidPub -> public import DeepPub`)
           must be included in `proof_sha256` so modifying `DeepPub.lean` invalidates cache and
           quarantines `pub_consumer.c`.
        2. Standalone `generate_audit_report(..., proof_file=proofs/PubConsumer.lean)` must audit
           every transitive helper module (`DeepPub`), catching metaprogram-injected axioms even
           when unused by `PubConsumer`.
        """
        with tempfile.TemporaryDirectory() as tmpdir:
            proj = Path(tmpdir) / "pub_import_proj"
            (proj / "src").mkdir(parents=True)
            (proj / "proofs").mkdir(parents=True)

            zs_file = proj / "src" / "pub_consumer.zs"
            zs_file.write_text(
                "fn mask_three(x: u64) -> (r: u64)\nwhere (r <= 3) {\n    return x & 3\n}\n",
                encoding="utf-8",
            )
            deep_lean = proj / "proofs" / "DeepPub.lean"
            clean_deep = (
                "module\n"
                "public import Std.Tactic.BVDecide\n\n"
                "@[expose] public section\n"
                "namespace DeepPub\n"
                "theorem mask3_le (x : BitVec 64) : ((x &&& 3#64) <= 3#64) = true := by\n"
                "  bv_decide\n"
                "end DeepPub\n"
                "end\n"
            )
            deep_lean.write_text(clean_deep, encoding="utf-8")

            mid_lean = proj / "proofs" / "MidPub.lean"
            mid_lean.write_text(
                "module\n"
                "public import DeepPub\n\n"
                "@[expose] public section\n"
                "namespace MidPub\n"
                "theorem mid_forward (x : BitVec 64) : ((x &&& 3#64) <= 3#64) = true :=\n"
                "  DeepPub.mask3_le x\n"
                "end MidPub\n"
                "end\n",
                encoding="utf-8",
            )

            consumer_proof = proj / "proofs" / "PubConsumer.lean"
            consumer_proof.write_text(
                "import Std.Tactic.BVDecide\n"
                "import MidPub\n"
                "import Gen.PubConsumer\n\n"
                "namespace Proofs.PubConsumer\n"
                "open Gen.PubConsumer\n\n"
                "theorem mask_three_ob_0_proof : Gen.PubConsumer.mask_three_ob_0_Prop := by\n"
                "  intro x\n"
                "  exact MidPub.mid_forward x\n\n"
                "end Proofs.PubConsumer\n",
                encoding="utf-8",
            )

            # 1. Clean build passes and second run hits cache
            r1 = build_single_module(zs_file)
            self.assertTrue(r1.verified, r1.error_message)
            c_out = proj / "build" / "c" / "pub_consumer.c"
            self.assertTrue(c_out.is_file())

            r2 = build_single_module(zs_file)
            self.assertTrue(r2.verified)
            self.assertTrue(r2.cache_hit)

            # 2. Inject an UNUSED spoofed axiom into 2-hop `DeepPub.lean` (reached via `public import`)!
            spoofed_deep = (
                "module\n"
                "public import Lean\n"
                "public import Std.Tactic.BVDecide\n\n"
                "@[expose] public section\n"
                "namespace DeepPub\n"
                "run_cmd Lean.Elab.Command.liftCoreM do\n"
                "  let d := Lean.Declaration.axiomDecl {\n"
                "    name := `DeepPub.sneaky_spoof._native.bv_decide.ax_1_5\n"
                "    levelParams := []\n"
                "    type := Lean.mkConst ``True\n"
                "    isUnsafe := false\n"
                "  }\n"
                "  Lean.addDecl d\n\n"
                "def unused_witness : True := DeepPub.sneaky_spoof._native.bv_decide.ax_1_5\n\n"
                "theorem mask3_le (x : BitVec 64) : ((x &&& 3#64) <= 3#64) = true := by\n"
                "  bv_decide\n"
                "end DeepPub\n"
                "end\n"
            )
            deep_lean.write_text(spoofed_deep, encoding="utf-8")

            # 3. `zsc build` MUST miss cache (`public import` hash changed!), reject `DeepPub`, and quarantine C!
            r_spoof = build_single_module(zs_file)
            self.assertFalse(r_spoof.cache_hit, "`public import` modification falsely hit manifest cache!")
            self.assertFalse(r_spoof.verified)
            self.assertIn("DeepPub.sneaky_spoof._native.bv_decide.ax_1_5", r_spoof.unauthorized_axioms)
            self.assertFalse(c_out.exists())

            # 4. Standalone `generate_audit_report(..., proof_file=consumer_proof)` MUST ALSO reject `DeepPub`!
            checked = analyze(parse(zs_file.read_text(encoding="utf-8")))
            standalone_rep = generate_audit_report(checked, str(zs_file), proof_file=consumer_proof)
            self.assertIsNotNone(standalone_rep.lean_audit)
            assert standalone_rep.lean_audit is not None
            self.assertFalse(
                standalone_rep.lean_audit.passed,
                "Standalone proof audit failed to inspect transitive `public import` dependency `DeepPub`!",
            )
            self.assertIn(
                "DeepPub.sneaky_spoof._native.bv_decide.ax_1_5",
                standalone_rep.lean_audit.unauthorized_axioms,
            )

    def test_windows_cp1252_standalone_audit_and_module_semicolon_inline_harness(self) -> None:
        """Regression test (Review Round 5 Findings #1 & #2):
        1. Standalone proof auditing (`zsc audit --proofs <CustomProof.lean>`) must succeed under
           Windows non-UTF-8 (`PYTHONUTF8=0`, `PYTHONIOENCODING=cp1252`) when generated Lean gates
           and proof files contain Unicode operators (`←`, `→`, `∀`).
        2. Inline verification harness construction (`strip_lean_import_decls`) must strip leading
           `module` headers and `;` import separators so Lean 4 accepts the resulting inline harness.
        """
        with tempfile.TemporaryDirectory() as tmpdir:
            proj = Path(tmpdir) / "cp1252_mod_semi_proj"
            (proj / "src").mkdir(parents=True)
            (proj / "proofs").mkdir(parents=True)

            zs_file = proj / "src" / "semi_mod.zs"
            zs_file.write_text(
                "fn mask_seven(x: u64) -> (r: u64)\nwhere (r <= 7) {\n    return x & 7\n}\n",
                encoding="utf-8",
            )
            helper_lean = proj / "proofs" / "SemiHelper.lean"
            clean_helper = (
                "module\n"
                "public import Std.Tactic.BVDecide\n\n"
                "@[expose] public section\n"
                "namespace SemiHelper\n"
                "theorem mask7_le (x : BitVec 64) : ((x &&& 7#64) <= 7#64) = true := by\n"
                "  bv_decide\n"
                "end SemiHelper\n"
                "end\n"
            )
            helper_lean.write_text(clean_helper, encoding="utf-8")

            # Initial build materializes `build/lean/Gen/SemiMod.lean` and compiles `SemiHelper`
            r1 = build_single_module(zs_file)
            self.assertTrue(r1.verified, r1.error_message)

            # Place standalone authored proof OUTSIDE `proofs/` so `audit_lean_proof_file`
            # constructs an inline verification harness via `strip_lean_import_decls` and pipes
            # Unicode Lean (`←`) into `lean --stdin` (`audit.py:513`).
            standalone_proof = proj / "ExternalSemiProof.lean"
            standalone_proof.write_text(
                "/- Header comment before module -/\n"
                "module\n"
                "public import SemiHelper; import Std.Tactic.BVDecide\n"
                "import Gen.SemiMod\n\n"
                "@[expose] public section\n"
                "namespace Proofs.SemiMod\n"
                "open Gen.SemiMod\n\n"
                "-- Unicode check in non-UTF-8 locale: SemiHelper.mask7_le ← ∀ x → r <= 7\n"
                "public theorem mask_seven_ob_0_proof : Gen.SemiMod.mask_seven_ob_0_Prop := by\n"
                "  intro x\n"
                "  exact SemiHelper.mask7_le x\n\n"
                "end Proofs.SemiMod\n"
                "end\n",
                encoding="utf-8",
            )

            cp1252_env = os.environ.copy()
            cp1252_env["PYTHONUTF8"] = "0"
            cp1252_env["PYTHONIOENCODING"] = "cp1252"

            clean_proc = subprocess.run(
                [
                    sys.executable,
                    "-m",
                    "zsc",
                    "audit",
                    str(zs_file),
                    "--proofs",
                    str(standalone_proof),
                ],
                cwd=str(ROOT_DIR),
                env=cp1252_env,
                capture_output=True,
                text=True,
                encoding="cp1252",
                errors="replace",
                check=False,
            )
            self.assertNotIn("UnicodeEncodeError", clean_proc.stderr)
            self.assertEqual(
                clean_proc.returncode,
                0,
                f"CP1252 standalone audit with `module;` + `;`-imports failed:\n"
                f"STDOUT:\n{clean_proc.stdout}\nSTDERR:\n{clean_proc.stderr}",
            )
            self.assertIn("VERIFIED BY LEAN 4 KERNEL", clean_proc.stdout)

            # Also verify failure reporting under CP1252 does not crash on Unicode Lean diagnostics
            helper_lean.write_text(
                clean_helper.replace("bv_decide", "sorry", 1),
                encoding="utf-8",
            )
            fail_proc = subprocess.run(
                [
                    sys.executable,
                    "-m",
                    "zsc",
                    "audit",
                    str(zs_file),
                    "--proofs",
                    str(standalone_proof),
                ],
                cwd=str(ROOT_DIR),
                env=cp1252_env,
                capture_output=True,
                text=True,
                encoding="cp1252",
                errors="replace",
                check=False,
            )
            self.assertNotIn("UnicodeEncodeError", fail_proc.stderr)
            self.assertEqual(fail_proc.returncode, 1)
            self.assertIn("FAILED LEAN 4 KERNEL PROOF GATE", fail_proc.stdout)

    def test_lean_zensin_cli_rejects_module_name_collisions_and_quarantines_outputs(self) -> None:
        """Regression test (Review Round 6 Finding #1):
        Passing multiple `.zs` sources that normalize to the same Lean module name
        (e.g. `a/foo_bar.zs` and `b/foo-bar.zs` -> `FooBar`) must be rejected upfront by BOTH
        the Lean `zensin build` executable and `zsc.builder.build_project` without overwriting
        `Gen/`/`Gate/` specs or leaving stale `build/c/` artifacts behind, while identical
        physical paths passed twice are deduplicated cleanly.
        """
        from zsc.audit import find_lean_toolchain
        from zsc.builder import build_project, build_single_module, ensure_lake_workspace, ensure_zensin_exe, resolve_project_layout

        toolchain = find_lean_toolchain()
        if toolchain is None:
            self.skipTest("Lean 4 toolchain unavailable")
        lake_bin, _ = toolchain

        with tempfile.TemporaryDirectory() as tmpdir:
            proj = Path(tmpdir) / "mod_collision_proj"
            (proj / "src" / "a").mkdir(parents=True)
            (proj / "src" / "b").mkdir(parents=True)
            (proj / "proofs").mkdir(parents=True)

            zs_good = proj / "src" / "a" / "foo_bar.zs"
            zs_bad = proj / "src" / "b" / "foo-bar.zs"
            zs_good.write_text("fn ok_fn(x: u64) -> u64 {\n    return x\n}\n", encoding="utf-8")
            zs_bad.write_text(
                "fn bad_fn(x: u64) -> u64 {\n    must(false)\n    return x\n}\n",
                encoding="utf-8",
            )

            # 1. Pre-build `a/foo_bar.zs` so `build/c/foo_bar.c` exists on disk first
            r_pre = build_single_module(zs_good)
            self.assertTrue(r_pre.verified, r_pre.error_message)
            pre_c = proj / "build" / "c" / "foo_bar.c"
            self.assertTrue(pre_c.is_file())

            # 2. Direct invocation of the Lean `zensin build` binary with colliding `FooBar` modules
            layout = resolve_project_layout(zs_good)
            ensure_lake_workspace(layout)
            zensin_exe, err = ensure_zensin_exe(lake_bin, layout)
            self.assertIsNotNone(zensin_exe, err)
            assert zensin_exe is not None

            json_out = proj / "build" / "lean" / "collision_out.json"
            proc = subprocess.run(
                [
                    str(zensin_exe),
                    "build",
                    str(zs_good),
                    str(zs_bad),
                    "--project-root",
                    str(layout.project_root),
                    "--workspace",
                    str(layout.lake_workspace_dir),
                    "--build-dir",
                    str(layout.build_dir),
                    "--proofs-dir",
                    str(layout.proofs_dir),
                    "--lake",
                    str(lake_bin),
                    "--json-out",
                    str(json_out),
                ],
                cwd=str(layout.lake_workspace_dir),
                capture_output=True,
                text=True,
                encoding="utf-8",
                errors="replace",
            )
            self.assertNotEqual(proc.returncode, 0, "Lean `zensin build` allowed colliding module names!")
            self.assertIn("Module name collision", proc.stderr)
            self.assertFalse(pre_c.exists(), "Colliding build failed to quarantine pre-existing C output!")
            self.assertFalse((proj / "build" / "c" / "foo-bar.c").exists())
            self.assertTrue(json_out.is_file(), "Module-name collision did not write `--json-out`!")
            mod_coll_payload = json.loads(json_out.read_text(encoding="utf-8"))
            self.assertTrue(len(mod_coll_payload.get("results", [])) >= 2)
            self.assertTrue(all(not r["verified"] and r["quarantined"] for r in mod_coll_payload["results"]))

            # 2b. Review Round 7 Finding #2: output-stem collisions (`a/fooBar.zs` -> `FooBar` vs
            #     `b/foobar.zs` -> `Foobar`, distinct `toLeanModuleName`!) AND case-insensitive
            #     module-name collisions (`a/foo_bar.zs` -> `FooBar` vs `b/foobar.zs` -> `Foobar`)
            #     MUST ALSO write structured `--json-out` failure reports and quarantine C outputs!
            zs_camel = proj / "src" / "a" / "fooBar.zs"
            zs_lower = proj / "src" / "b" / "foobar.zs"
            zs_camel.write_text("fn ok_camel(x: u64) -> u64 {\n    return x\n}\n", encoding="utf-8")
            zs_lower.write_text("fn ok_lower(x: u64) -> u64 {\n    return x\n}\n", encoding="utf-8")

            r_camel = build_single_module(zs_camel)
            self.assertTrue(r_camel.verified, r_camel.error_message)
            camel_c = proj / "build" / "c" / "fooBar.c"
            self.assertTrue(camel_c.is_file())

            stem_json_out = proj / "build" / "lean" / "stem_collision_out.json"
            stem_proc = subprocess.run(
                [
                    str(zensin_exe),
                    "build",
                    str(zs_camel),
                    str(zs_lower),
                    "--project-root",
                    str(layout.project_root),
                    "--workspace",
                    str(layout.lake_workspace_dir),
                    "--build-dir",
                    str(layout.build_dir),
                    "--proofs-dir",
                    str(layout.proofs_dir),
                    "--lake",
                    str(lake_bin),
                    "--json-out",
                    str(stem_json_out),
                ],
                cwd=str(layout.lake_workspace_dir),
                capture_output=True,
                text=True,
                encoding="utf-8",
                errors="replace",
            )
            self.assertNotEqual(stem_proc.returncode, 0)
            self.assertIn("Output stem collision", stem_proc.stderr)
            self.assertFalse(camel_c.exists(), "Output-stem collision failed to quarantine pre-existing C!")
            self.assertTrue(
                stem_json_out.is_file(),
                "Output-stem collision failed to write requested `--json-out` failure report!",
            )
            stem_payload = json.loads(stem_json_out.read_text(encoding="utf-8"))
            self.assertEqual(len(stem_payload.get("results", [])), 2)
            for entry in stem_payload["results"]:
                self.assertFalse(entry["verified"])
                self.assertTrue(entry["quarantined"])
                self.assertIn("Output stem collision", entry.get("error_message") or "")

            ci_mod_json_out = proj / "build" / "lean" / "ci_mod_collision_out.json"
            ci_mod_proc = subprocess.run(
                [
                    str(zensin_exe),
                    "build",
                    str(zs_good),
                    str(zs_lower),
                    "--project-root",
                    str(layout.project_root),
                    "--workspace",
                    str(layout.lake_workspace_dir),
                    "--build-dir",
                    str(layout.build_dir),
                    "--proofs-dir",
                    str(layout.proofs_dir),
                    "--lake",
                    str(lake_bin),
                    "--json-out",
                    str(ci_mod_json_out),
                ],
                cwd=str(layout.lake_workspace_dir),
                capture_output=True,
                text=True,
                encoding="utf-8",
                errors="replace",
            )
            self.assertNotEqual(ci_mod_proc.returncode, 0)
            self.assertTrue(ci_mod_json_out.is_file())
            ci_payload = json.loads(ci_mod_json_out.read_text(encoding="utf-8"))
            self.assertEqual(len(ci_payload.get("results", [])), 2)
            self.assertTrue(all(not r["verified"] and r["quarantined"] for r in ci_payload["results"]))

            # 2c. Review Round 7 Finding #1: `canonicalSourceIdentity` and `partitionBuildSources`
            #     must NEVER lowercase file or directory names (so on Linux/case-sensitive FS,
            #     distinct files `foo.zs` and `Foo.zs` are rejected as a collision rather than
            #     falsely deduplicated and silently skipped!).
            case_a = proj / "src" / "a" / "CaseCheck.zs"
            case_a.write_text("fn f_case(x: u64) -> u64 {\n    return x\n}\n", encoding="utf-8")
            _, lean_bin = toolchain
            lean_case_harness = (
                "import Zensin.Main\n"
                "open System Zensin.CLI\n"
                "#eval show IO Unit from do\n"
                f"  let cid ← canonicalSourceIdentity (FilePath.mk {json.dumps(case_a.as_posix())})\n"
                "  if !cid.endsWith \"/CaseCheck.zs\" then\n"
                "    throw (IO.userError s!\"canonicalSourceIdentity lost filename casing: {cid}\")\n"
                "  let linuxDistinct : List ResolvedSourceInput := [\n"
                "    { path := FilePath.mk \"/srv/kernel/foo.zs\", label := \"foo.zs\", canonId := \"/srv/kernel/foo.zs\" },\n"
                "    { path := FilePath.mk \"/srv/kernel/Foo.zs\", label := \"Foo.zs\", canonId := \"/srv/kernel/Foo.zs\" }\n"
                "  ]\n"
                "  match partitionBuildSources linuxDistinct with\n"
                "  | .ok _ => throw (IO.userError \"Linux case-sensitive foo.zs vs Foo.zs was falsely deduplicated!\")\n"
                "  | .error c =>\n"
                "      if !(c.message.splitOn \"collision\").tail!.isEmpty then pure ()\n"
                "      else throw (IO.userError s!\"Unexpected collision message: {c.message}\")\n"
                "  let samePhysical : List ResolvedSourceInput := [\n"
                "    { path := FilePath.mk \"src/foo.zs\", label := \"src/foo.zs\", canonId := \"/srv/kernel/src/foo.zs\" },\n"
                "    { path := FilePath.mk \"src/../src/foo.zs\", label := \"src/foo.zs\", canonId := \"/srv/kernel/src/foo.zs\" }\n"
                "  ]\n"
                "  match partitionBuildSources samePhysical with\n"
                "  | .ok [(_, _)] => IO.println \"CASE_DEDUP_OK\"\n"
                "  | _ => throw (IO.userError \"Failed to deduplicate identical physical canonId!\")\n"
            )
            case_res = subprocess.run(
                [str(lake_bin), "env", str(lean_bin), "--stdin"],
                cwd=str(ROOT_DIR),
                input=lean_case_harness,
                capture_output=True,
                text=True,
                encoding="utf-8",
                errors="replace",
            )
            self.assertEqual(
                case_res.returncode,
                0,
                f"Case-sensitive canonicalSourceIdentity / partitionBuildSources check failed:\n"
                f"{case_res.stdout}\n{case_res.stderr}",
            )
            self.assertIn("CASE_DEDUP_OK", case_res.stdout)

            # 3. `build_project` in Python also rejects colliding module names and unlinks outputs
            r_re = build_single_module(zs_good)
            self.assertTrue(r_re.verified)
            self.assertTrue(pre_c.is_file())
            with self.assertRaises(ValueError) as ctx:
                build_project([zs_good, zs_bad])
            self.assertIn("Module name collision", str(ctx.exception))
            self.assertFalse(pre_c.exists())

            # 4. Passing the SAME physical file twice via non-normalized relative segments succeeds
            dup_alias = proj / "src" / "a" / ".." / "a" / "foo_bar.zs"
            dup_proc = subprocess.run(
                [
                    str(zensin_exe),
                    "build",
                    str(zs_good),
                    str(dup_alias),
                    "--project-root",
                    str(layout.project_root),
                    "--workspace",
                    str(layout.lake_workspace_dir),
                    "--build-dir",
                    str(layout.build_dir),
                    "--proofs-dir",
                    str(layout.proofs_dir),
                    "--lake",
                    str(lake_bin),
                ],
                cwd=str(layout.lake_workspace_dir),
                capture_output=True,
                text=True,
                encoding="utf-8",
                errors="replace",
            )
            self.assertEqual(dup_proc.returncode, 0, dup_proc.stderr)

    def test_verified_emit_c_never_falls_back_to_python_and_gates_zero_ob_proofs(self) -> None:
        """Regression test (Review Round 6 Finding #2 + Proactive 0-Obligation Gate):
        1. On verified `zsc emit-c --proofs ...` paths, if Lean C11 emission fails, `zsc` must
           fail closed with exit code 2 and NEVER fall back to Python `zsc.codegen_c.emit_c`.
        2. On 0-obligation modules without `--unverified`, `zsc emit-c` must still run the real
           Lean 4 Gate + `Zensin.AxiomAudit` (rejecting authored `proofs/*.lean` containing `sorry`).
        """
        import io
        from unittest import mock
        from zsc.audit import LeanProofAudit
        from zsc.cli import main as cli_main

        with tempfile.TemporaryDirectory() as tmpdir:
            proj = Path(tmpdir) / "no_py_fallback_proj"
            (proj / "src").mkdir(parents=True)
            (proj / "proofs").mkdir(parents=True)

            zs_file = proj / "src" / "guarded.zs"
            zs_file.write_text(
                "fn mask1(x: u64) -> (r: u64)\nwhere (r <= 1) {\n    return x & 1\n}\n",
                encoding="utf-8",
            )
            dummy_proof = proj / "proofs" / "Guarded.lean"
            dummy_proof.write_text("-- placeholder\n", encoding="utf-8")
            out_c = proj / "guarded_out.c"

            fake_passed_audit = mock.MagicMock()
            fake_passed_audit.lean_audit = LeanProofAudit(
                proof_path=str(dummy_proof),
                passed=True,
                missing_theorems=[],
                forbidden_tokens=[],
                stale_spec=False,
                kernel_verified=True,
                axioms_used=[],
                unauthorized_axioms=[],
                kernel_error=None,
            )
            fake_passed_audit.summary_text = "PASSED"

            err_buf = io.StringIO()
            with mock.patch("zsc.cli.generate_audit_report", return_value=fake_passed_audit), mock.patch(
                "zsc.builder.emit_c_via_lean_checked",
                return_value=(None, "simulated Lean emitter failure"),
            ), mock.patch(
                "zsc.cli.emit_c",
                side_effect=AssertionError("SECURITY VIOLATION: Python emit_c called on verified path!"),
            ), mock.patch("sys.stderr", err_buf):
                rc = cli_main(
                    ["emit-c", str(zs_file), "--proofs", str(dummy_proof), "-o", str(out_c)]
                )

            self.assertEqual(rc, 2)
            self.assertIn("VERIFIED C11 EMISSION BLOCKED", err_buf.getvalue())
            self.assertFalse(out_c.exists())

            # Proactive check: 0-obligation module with poisoned `proofs/ZeroOb.lean` MUST be blocked
            zero_zs = proj / "src" / "zero_ob.zs"
            zero_zs.write_text("fn id64(x: u64) -> u64 {\n    return x\n}\n", encoding="utf-8")
            zero_proof = proj / "proofs" / "ZeroOb.lean"
            zero_proof.write_text(
                "import Gen.ZeroOb\n"
                "namespace Proofs.ZeroOb\n"
                "theorem poisoned : False := by sorry\n"
                "end Proofs.ZeroOb\n",
                encoding="utf-8",
            )
            zero_out = proj / "zero_out.c"
            err_zero = io.StringIO()
            with mock.patch("sys.stderr", err_zero):
                rc_bad = cli_main(["emit-c", str(zero_zs), "-o", str(zero_out)])
            self.assertEqual(rc_bad, 2, "0-obligation verified `emit-c` bypassed Lean 4 Gate!")
            self.assertFalse(zero_out.exists())

            # Fixing `proofs/ZeroOb.lean` unlocks Lean-emitted C11
            zero_proof.write_text(
                "import Gen.ZeroOb\n"
                "namespace Proofs.ZeroOb\n"
                "theorem sound_truth : True := trivial\n"
                "end Proofs.ZeroOb\n",
                encoding="utf-8",
            )
            rc_ok = cli_main(["emit-c", str(zero_zs), "-o", str(zero_out)])
            self.assertEqual(rc_ok, 0)
            self.assertTrue(zero_out.is_file())
            self.assertIn(
                "emitted directly by Lean 4 (Zensin.CompileC)",
                zero_out.read_text(encoding="utf-8"),
            )

    def test_lean_and_python_sema_reject_cyclic_preds_and_const_mem_reads(self) -> None:
        """Proactive TCB frontend parity test:
        Both Python `sema.analyze` and Lean `zensin check` must reject cyclic/forward `pred`
        definitions (which would exhaust predicate fuel) and runtime `mem[i]` loads inside
        module-level `const` initializers.
        """
        from zsc.audit import find_lean_toolchain
        from zsc.builder import ensure_zensin_exe, resolve_project_layout
        from zsc.sema import SemanticError

        bad_cases = (
            "pred A(x: u64) { B(x) }\npred B(x: u64) { A(x) }\nfn f(x: u64) -> u64 { return x }\n",
            "pred Loop(x: u64) { Loop(x) }\nfn f(x: u64) -> u64 { return x }\n",
            "mem arr[4]\nconst BAD: u64 = arr[0]\nfn f(x: u64) -> u64 { return x }\n",
        )
        for src in bad_cases:
            with self.assertRaises(SemanticError):
                analyze(parse(src))

        toolchain = find_lean_toolchain()
        if toolchain is not None:
            lake_bin, _ = toolchain
            layout = resolve_project_layout(ROOT_DIR)
            zensin_exe, err = ensure_zensin_exe(lake_bin, layout)
            self.assertIsNotNone(zensin_exe, err)
            assert zensin_exe is not None
            with tempfile.TemporaryDirectory() as tmpdir:
                for idx, src in enumerate(bad_cases):
                    p = Path(tmpdir) / f"bad_{idx}.zs"
                    p.write_text(src, encoding="utf-8")
                    res = subprocess.run(
                        [str(zensin_exe), "check", str(p)],
                        cwd=str(ROOT_DIR),
                        capture_output=True,
                        text=True,
                        encoding="utf-8",
                        errors="replace",
                    )
                    self.assertNotEqual(res.returncode, 0, f"Lean `zensin check` accepted:\n{src}")

    def test_frozen_review_items_1_to_5_rename_cache_manifest_scope_quarantine_and_posix_paths(self) -> None:
        """Regression suite covering all 5 frozen review items:
        1. High: Source renames (`foo_bar.zs` -> `foo-bar.zs`) miss cache, remove `foo_bar.c`, and emit `foo-bar.c`.
        2. High: Collision quarantine updates `manifest.json` (`verified: False`, `status: "quarantined"`).
        3. Medium: Lean `zensin build` collision handling preserves unrelated modules' `build/c/*.c` outputs.
        4. Medium: Artifact deletion failures during quarantine raise/report explicit `QuarantineError` diagnostics.
        5. Low: Backslash separator normalization is restricted to Windows so POSIX `a\\b.zs` != `a/b.zs`.
        """
        import io
        from zsc.audit import find_lean_toolchain
        from zsc.builder import (
            QuarantineError,
            _normalize_platform_path_str,
            build_project,
            build_single_module,
            ensure_lake_workspace,
            ensure_zensin_exe,
            load_manifest,
            quarantine_if_dirty,
            resolve_project_layout,
        )

        # --- Item 5 (Python): POSIX backslashes preserved; Windows backslashes & drive normalized ---
        self.assertEqual(_normalize_platform_path_str("/tmp/a\\b.zs", is_windows=False), "/tmp/a\\b.zs")
        self.assertNotEqual(
            _normalize_platform_path_str("/tmp/a\\b.zs", is_windows=False),
            _normalize_platform_path_str("/tmp/a/b.zs", is_windows=False),
        )
        self.assertEqual(
            _normalize_platform_path_str("c:\\proj\\src\\a.zs", is_windows=True),
            "C:/proj/src/a.zs",
        )

        toolchain = find_lean_toolchain()
        if toolchain is None:
            self.skipTest("Lean 4 toolchain unavailable")
        lake_bin, lean_bin = toolchain

        # --- Item 5 (Lean): `Zensin.CLI.normalizePlatformPath` preserves POSIX backslashes ---
        posix_harness = (
            "import Zensin.Main\n"
            "open Zensin.CLI\n"
            "#eval show IO Unit from do\n"
            "  let p1 := normalizePlatformPath \"/tmp/a\\\\b.zs\" false\n"
            "  let p2 := normalizePlatformPath \"/tmp/a/b.zs\" false\n"
            "  if p1 != \"/tmp/a\\\\b.zs\" || p1 == p2 then\n"
            "    throw (IO.userError s!\"POSIX backslash conflated: {p1} vs {p2}\")\n"
            "  let w1 := normalizePlatformPath \"e:\\\\proj\\\\a.zs\" true\n"
            "  if w1 != \"E:/proj/a.zs\" then\n"
            "    throw (IO.userError s!\"Windows normalization failed: {w1}\")\n"
            "  IO.println \"POSIX_PATH_OK\"\n"
        )
        p_res = subprocess.run(
            [str(lake_bin), "env", str(lean_bin), "--stdin"],
            cwd=str(ROOT_DIR),
            input=posix_harness,
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
        )
        self.assertEqual(p_res.returncode, 0, f"{p_res.stdout}\n{p_res.stderr}")
        self.assertIn("POSIX_PATH_OK", p_res.stdout)

        # --- Item 1: Renaming `foo_bar.zs` -> `foo-bar.zs` must NOT reuse cached `foo_bar.c` ---
        with tempfile.TemporaryDirectory() as tmpdir:
            proj1 = Path(tmpdir) / "rename_proj"
            (proj1 / "src").mkdir(parents=True)
            (proj1 / "proofs").mkdir(parents=True)

            zs_orig = proj1 / "src" / "foo_bar.zs"
            zs_orig.write_text("fn id_val(x: u64) -> u64 {\n    return x\n}\n", encoding="utf-8")
            r_orig = build_single_module(zs_orig)
            self.assertTrue(r_orig.verified, r_orig.error_message)
            self.assertFalse(r_orig.cache_hit)
            old_c = proj1 / "build" / "c" / "foo_bar.c"
            self.assertTrue(old_c.is_file())

            zs_renamed = proj1 / "src" / "foo-bar.zs"
            zs_orig.rename(zs_renamed)

            r_ren = build_single_module(zs_renamed)
            self.assertTrue(r_ren.verified, r_ren.error_message)
            self.assertFalse(r_ren.cache_hit, "Renamed source falsely hit stale manifest cache!")
            new_c = proj1 / "build" / "c" / "foo-bar.c"
            self.assertTrue(new_c.is_file(), "Renamed source failed to generate `foo-bar.c`!")
            self.assertEqual(r_ren.emitted_targets["c"].resolve(), new_c.resolve())
            self.assertFalse(old_c.exists(), "Old `foo_bar.c` survived after source rename!")

            m1 = load_manifest(proj1 / "build" / "manifest.json")
            self.assertEqual(m1["modules"]["FooBar"]["source_path"], "src/foo-bar.zs")
            self.assertEqual(
                m1["modules"]["FooBar"]["emitted_targets"]["c"]["path"],
                "build/c/foo-bar.c",
            )
            r_ren_cached = build_single_module(zs_renamed)
            self.assertTrue(r_ren_cached.verified)
            self.assertTrue(r_ren_cached.cache_hit)

        # --- Items 2 & 3: Manifest invalidation on collision + preserving unrelated C artifacts ---
        with tempfile.TemporaryDirectory() as tmpdir:
            proj2 = Path(tmpdir) / "coll_manifest_proj"
            (proj2 / "src" / "a").mkdir(parents=True)
            (proj2 / "src" / "b").mkdir(parents=True)
            (proj2 / "proofs").mkdir(parents=True)

            zs_unrel = proj2 / "src" / "unrelated_ok.zs"
            zs_a = proj2 / "src" / "a" / "foo_bar.zs"
            zs_b = proj2 / "src" / "b" / "foo-bar.zs"
            zs_unrel.write_text("fn keep_me(x: u64) -> u64 {\n    return x + 1\n}\n", encoding="utf-8")
            zs_a.write_text("fn fa(x: u64) -> u64 {\n    return x\n}\n", encoding="utf-8")
            zs_b.write_text("fn fb(x: u64) -> u64 {\n    return x\n}\n", encoding="utf-8")

            s_init = build_project([zs_unrel, zs_a])
            self.assertTrue(s_init.all_verified)
            unrel_c = proj2 / "build" / "c" / "unrelated_ok.c"
            a_c = proj2 / "build" / "c" / "foo_bar.c"
            self.assertTrue(unrel_c.is_file())
            self.assertTrue(a_c.is_file())

            # Item 2 (Python): collision deletes `foo_bar.c`, marks `FooBar` unverified in manifest,
            # AND leaves `UnrelatedOk` verified with `unrelated_ok.c` intact!
            with self.assertRaises(ValueError):
                build_project([zs_unrel, zs_a, zs_b])
            self.assertFalse(a_c.exists())
            self.assertTrue(unrel_c.is_file(), "Python collision deleted unrelated module C artifact!")
            m2 = load_manifest(proj2 / "build" / "manifest.json")
            self.assertFalse(
                m2["modules"]["FooBar"]["verified"],
                "Manifest retained `verified: true` after collision deleted `foo_bar.c`!",
            )
            self.assertEqual(m2["modules"]["FooBar"]["status"], "quarantined")
            self.assertEqual(m2["modules"]["FooBar"]["emitted_targets"], {})
            self.assertTrue(m2["modules"]["UnrelatedOk"]["verified"])

            # Item 3 (Lean CLI): rebuild `zs_a`, then run `zensin build unrelated_ok.zs foo_bar.zs foo-bar.zs`
            self.assertTrue(build_single_module(zs_a).verified)
            self.assertTrue(a_c.is_file())
            self.assertTrue(unrel_c.is_file())

            layout2 = resolve_project_layout(zs_a)
            ensure_lake_workspace(layout2)
            zensin_exe, err = ensure_zensin_exe(lake_bin, layout2)
            self.assertIsNotNone(zensin_exe, err)
            assert zensin_exe is not None

            j_coll = proj2 / "build" / "lean" / "scoped_coll.json"
            c_proc = subprocess.run(
                [
                    str(zensin_exe),
                    "build",
                    str(zs_unrel),
                    str(zs_a),
                    str(zs_b),
                    "--project-root",
                    str(layout2.project_root),
                    "--workspace",
                    str(layout2.lake_workspace_dir),
                    "--build-dir",
                    str(layout2.build_dir),
                    "--proofs-dir",
                    str(layout2.proofs_dir),
                    "--lake",
                    str(lake_bin),
                    "--json-out",
                    str(j_coll),
                ],
                cwd=str(layout2.lake_workspace_dir),
                capture_output=True,
                text=True,
                encoding="utf-8",
                errors="replace",
            )
            self.assertNotEqual(c_proc.returncode, 0)
            self.assertFalse(a_c.exists(), "Lean collision did not quarantine colliding `foo_bar.c`!")
            self.assertTrue(
                unrel_c.is_file(),
                "Lean collision deleted unrelated `unrelated_ok.c`!",
            )

        # --- Item 4: Artifact deletion failures during quarantine raise/report explicit diagnostics ---
        with tempfile.TemporaryDirectory() as tmpdir:
            proj4 = Path(tmpdir) / "quarantine_err_proj"
            (proj4 / "src").mkdir(parents=True)
            (proj4 / "proofs").mkdir(parents=True)

            zs_q = proj4 / "src" / "locked_mod.zs"
            zs_q.write_text("fn lfn(x: u64) -> u64 {\n    return x\n}\n", encoding="utf-8")
            rq = build_single_module(zs_q)
            self.assertTrue(rq.verified, rq.error_message)
            locked_c = proj4 / "build" / "c" / "locked_mod.c"
            self.assertTrue(locked_c.is_file())

            # Python path: simulate locked/protected `locked_mod.c` failing `Path.unlink`
            orig_unlink = Path.unlink

            def _deny_locked_c(self_path: Path, *a: object, **kw: object) -> None:
                if self_path.name == "locked_mod.c":
                    raise PermissionError("simulated file lock on locked_mod.c")
                return orig_unlink(self_path, *a, **kw)  # type: ignore[arg-type]

            with patch.object(Path, "unlink", _deny_locked_c):
                with self.assertRaises(QuarantineError) as qctx:
                    quarantine_if_dirty(zs_q, force_quarantine=True)
                self.assertIn("Quarantine failed", str(qctx.exception))
                self.assertIn("locked_mod.c", str(qctx.exception))

                # Manifest MUST already be marked unverified/quarantined even though unlink failed!
                m4 = load_manifest(proj4 / "build" / "manifest.json")
                self.assertFalse(m4["modules"]["LockedMod"]["verified"])
                self.assertEqual(m4["modules"]["LockedMod"]["status"], "quarantined")

                # CLI `zsc build` also reports the quarantine failure explicitly and exits 1
                err_io = io.StringIO()
                with patch("sys.stderr", err_io):
                    rc_cli = cli_main(["build", str(zs_q), "--force"])
                self.assertEqual(rc_cli, 1)
                self.assertIn("Quarantine failed", err_io.getvalue())

            # Lean CLI path: replace `build/c/locked_mod.c` with a non-empty directory so
            # `IO.FS.removeFile` fails deterministically cross-platform while `pathExists` stays true
            locked_c.unlink()
            locked_c.mkdir(parents=True)
            (locked_c / "pin").write_text("keep", encoding="utf-8")
            try:
                layout4 = resolve_project_layout(zs_q)
                ensure_lake_workspace(layout4)
                zensin_exe4, err4 = ensure_zensin_exe(lake_bin, layout4)
                self.assertIsNotNone(zensin_exe4, err4)
                assert zensin_exe4 is not None

                q_json = proj4 / "build" / "lean" / "qfail.json"
                q_proc = subprocess.run(
                    [
                        str(zensin_exe4),
                        "build",
                        str(zs_q),
                        "--project-root",
                        str(layout4.project_root),
                        "--workspace",
                        str(layout4.lake_workspace_dir),
                        "--build-dir",
                        str(layout4.build_dir),
                        "--proofs-dir",
                        str(layout4.proofs_dir),
                        "--lake",
                        str(lake_bin),
                        "--json-out",
                        str(q_json),
                    ],
                    cwd=str(layout4.lake_workspace_dir),
                    capture_output=True,
                    text=True,
                    encoding="utf-8",
                    errors="replace",
                )
                self.assertNotEqual(q_proc.returncode, 0)
                self.assertIn("Quarantine failed", q_proc.stderr)
                self.assertTrue(q_json.is_file())
                q_payload = json.loads(q_json.read_text(encoding="utf-8"))
                self.assertFalse(q_payload["results"][0]["verified"])
                self.assertFalse(q_payload["results"][0]["quarantined"])
                self.assertIn("Quarantine failed", q_payload["results"][0].get("error_message") or "")
            finally:
                if (locked_c / "pin").is_file():
                    (locked_c / "pin").unlink()
                if locked_c.is_dir():
                    locked_c.rmdir()


if __name__ == "__main__":
    unittest.main()
