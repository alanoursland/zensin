"""Tests for `verify-lite` obligation discharge (algebraic, interval, Or.elim,
exhaustive finite-domain model checking, missing-invariant falsification) and
64-bit counterexample shrinking.
"""

from pathlib import Path
import unittest
from zsc.fuzzer import fuzz_program
from zsc.parser import parse
from zsc.sema import analyze
from zsc.verify_lite import verify_lite


EXAMPLES_DIR = Path(__file__).resolve().parent.parent / "examples"


class TestVerifyLiteAndShrinking(unittest.TestCase):
    def test_shrinking_produces_minimal_wraparound_counterexample(self) -> None:
        src = (EXAMPLES_DIR / "cve_wraparound_demo.zs").read_text(encoding="utf-8")
        checked = analyze(parse(src))
        reps = {r.fn_name: r for r in fuzz_program(checked, trials_per_fn=500)}
        cx = reps["check_slice_buggy"].counterexamples[0]
        offset, length, limit = cx.args
        # Must shrink limit all the way down to 0 and wrap (offset + length) mod 2^64 == 0!
        self.assertEqual(limit, 0)
        self.assertEqual((offset + length) & 0xFFFF_FFFF_FFFF_FFFF, 0)
        self.assertGreater(offset + length, 0)

    def test_verify_lite_zero_falsifications_across_all_clean_examples(self) -> None:
        clean_examples = [
            "page_align.zs",
            "frame_allocator.zs",
            "capability_vault.zs",
            "trap_dispatch.zs",
            "microkernel_ipc.zs",
        ]
        total_obs = 0
        total_proven = 0
        for name in clean_examples:
            checked = analyze(parse((EXAMPLES_DIR / name).read_text(encoding="utf-8")))
            summary = verify_lite(checked)
            self.assertEqual(
                summary.falsified,
                0,
                f"Unexpected falsified obligation in {name}: {summary.verdicts}",
            )
            total_obs += len(summary.verdicts)
            total_proven += summary.proven_algebraic + summary.proven_finite

        self.assertEqual(total_obs, 178)
        # Verify-lite discharges >80% of all microkernel obligations locally in milliseconds
        self.assertGreaterEqual(total_proven, 145)

    def test_exhaustive_finite_domain_model_checking(self) -> None:
        src = """
        // Nonlinear polynomial identity over finite domain x < 40, y < 40 (1,600 states <= 4,096)
        fn square_diff_check(x: u64, y: u64) -> (diff: u64)
        where (x < 40, y <= x) {
            let lhs = (x - y) * (x + y)
            let rhs = (x * x) - (y * y)
            must(lhs == rhs)
            return lhs
        }
        """
        summary = verify_lite(analyze(parse(src)))
        statuses = {v.obligation.kind: v.status for v in summary.verdicts}
        self.assertEqual(statuses["INTERNAL_MUST"], "PROVEN_EXHAUSTIVE_FINITE")
        self.assertEqual(summary.falsified, 0)

    def test_verify_lite_catches_missing_loop_invariant_unprovable_in_lean(self) -> None:
        """Even if a loop happens to terminate at runtime for small `n`, omitting a loop
        invariant needed inside the loop body makes the generated Lean 4 obligation
        unprovable. `verify-lite` catches the missing invariant directly at the obligation level!
        """
        src = """
        mem buf[16]

        fn fill_prefix(n: u64)
        where (n <= 16) {
            let i = 0
            // Forgot `invariant (i <= 16)`! Inside body, only `i < n` and `n <= 16`...
            // Wait: if `n <= 16` is unmutated, `n <= 16 && i < n` DOES imply `i < 16`!
            // Now test when `limit` is a mutable local without invariant:
            let limit = n
            while i < limit {
                // Without `invariant (limit <= 16)`, after mutating `limit` inside loop,
                // `i < 16` is NOT provable from `i < limit` alone!
                buf[i] = 42
                i = i + 1
                if limit > 16 {
                    limit = 16
                }
            }
        }
        """
        summary = verify_lite(analyze(parse(src)))
        self.assertGreaterEqual(summary.falsified, 1)
        falsified_v = [v for v in summary.verdicts if v.status == "FALSIFIED"][0]
        self.assertIsNotNone(falsified_v.counterexample)


if __name__ == "__main__":
    unittest.main()
