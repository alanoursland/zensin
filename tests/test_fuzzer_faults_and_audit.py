"""Tests for property fuzzing counterexamples, exhaustive 256-bit hardware SEU
fault-injection coverage, Audit Surface spec-gaming detection, and Lean proof gates.
"""

from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch
from zsc.audit import generate_audit_report
from zsc.cli import main as cli_main
from zsc.fuzzer import fuzz_program, run_single_bit_fault_campaign
from zsc.parser import parse
from zsc.sema import analyze


EXAMPLES_DIR = Path(__file__).resolve().parent.parent / "examples"
LEAN_GEN_DIR = Path(__file__).resolve().parent.parent / "lean" / "Zensin" / "Generated"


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
        clean_proofs = LEAN_GEN_DIR / "PageAlignProofs.lean"

        with tempfile.TemporaryDirectory() as tmpdir:
            tmp = Path(tmpdir)
            out_c = tmp / "page_align.c"

            # 1. Without `--proofs`, C compilation gate refuses to emit C (exit code 2)
            rc_locked = cli_main(["emit-c", str(zs_path), "-o", str(out_c)])
            self.assertEqual(rc_locked, 2)
            self.assertFalse(out_c.exists())

            # 2. With a tampered proof file containing `sorry`, Lean 4 kernel gate rejects (`sorryAx`)!
            bad_proofs = tmp / "TamperedProofs.lean"
            clean_src = clean_proofs.read_text(encoding="utf-8")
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
                rc_no_lean = cli_main(["emit-c", str(zs_path), "--proofs", str(clean_proofs), "-o", str(out_c)])
                self.assertEqual(rc_no_lean, 2)
                self.assertFalse(out_c.exists())

            # 5. Stale proofs MUST NOT unlock compilation when `.zs` source changes!
            #    Reproduces the exact audit scenario: break `align_down_4k` in `.zs` while
            #    supplying the previously valid `PageAlignProofs.lean`.
            broken_zs = tmp / "broken_page_align.zs"
            orig_zs = zs_path.read_text(encoding="utf-8")
            mutated_zs = orig_zs.replace("let res = addr & (~PAGE_MASK)", "let res = addr", 1)
            self.assertNotEqual(orig_zs, mutated_zs)
            broken_zs.write_text(mutated_zs, encoding="utf-8")

            stale_rep = generate_audit_report(
                analyze(parse(mutated_zs)), str(broken_zs), proof_file=clean_proofs
            )
            self.assertIsNotNone(stale_rep.lean_audit)
            assert stale_rep.lean_audit is not None
            self.assertFalse(stale_rep.lean_audit.passed)
            self.assertTrue(stale_rep.lean_audit.stale_spec)
            self.assertIn("STALE SPECIFICATION", stale_rep.lean_audit.kernel_error or "")

            rc_stale = cli_main(
                ["emit-c", str(broken_zs), "--proofs", str(clean_proofs), "-o", str(out_c)]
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
                "import Zensin.Generated.PageAlign\n\n"
                "namespace PageAlignProofs\n"
                "open PageAlign\n"
                "open Zensin.Tactics\n\n"
                "run_cmd Lean.Elab.Command.liftCoreM do\n"
                "  let d := Lean.Declaration.axiomDecl {\n"
                "    name := `PageAlignProofs.align_down_4k_ob_0_proof._native.bv_decide.ax_1_5\n"
                "    levelParams := []\n"
                "    type := Lean.mkConst ``PageAlign.align_down_4k_ob_0_Prop\n"
                "    isUnsafe := false\n"
                "  }\n"
                "  Lean.addDecl d\n\n"
            )
            spoof_body = clean_src.split("open Zensin.Tactics\n", 1)[1].replace(
                "theorem align_down_4k_ob_0_proof : align_down_4k_ob_0_Prop := by\n  zs_discharge",
                "theorem align_down_4k_ob_0_proof : align_down_4k_ob_0_Prop :=\n"
                "  align_down_4k_ob_0_proof._native.bv_decide.ax_1_5",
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

            # 7. With clean companion `PageAlignProofs.lean` matching unmodified `page_align.zs`,
            #    real Lean 4 kernel + `Zensin.AxiomAudit` LRAT verification unlocks C!
            rc_ok = cli_main(["emit-c", str(zs_path), "--proofs", str(clean_proofs), "-o", str(out_c)])
            self.assertEqual(rc_ok, 0)
            self.assertTrue(out_c.exists())
            self.assertIn("uint64_t align_up_4k", out_c.read_text(encoding="utf-8"))


if __name__ == "__main__":
    unittest.main()
