"""Verification of Voltage-Glitch / Branch-Skip Control-Flow Signature Hardening
(`examples/cfi_glitch_guard.zs`) across Python, GCC Freestanding C11, and
`rustc` Bare-Metal `#![no_std]`.
"""

from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest
from zsc.codegen_c import emit_c
from zsc.codegen_py import load_python_module
from zsc.codegen_rust import emit_rust
from zsc.fuzzer import fuzz_program
from zsc.parser import parse
from zsc.sema import analyze


CFI_ZS_PATH = Path(__file__).resolve().parent.parent / "examples" / "cfi_glitch_guard.zs"
GCC_BIN = shutil.which("gcc")
RUSTC_BIN = shutil.which("rustc")


C_GLITCH_HARNESS = """
int main(void) {
    /* 1. Authorized request -> AUTH_GRANTED_TOKEN (0xA5C3F0965A3C0F69) */
    uint64_t ok1 = authorize_privileged_op(7ULL, 7ULL, 7ULL, 3ULL, 42ULL, 42ULL);
    uint64_t ok2 = authorize_under_triple_branch_skip_glitch(7ULL, 7ULL, 7ULL, 3ULL, 42ULL, 42ULL);

    /* 2. Unauthorized requests under TRIPLE branch-skip voltage glitch:
     *    - Wrong domain (7 vs 8)
     *    - Excess rights (req=4 EXEC when held=3 READ|WRITE)
     *    - Revoked epoch (41 vs 42)
     *    - Simultaneous 3-way mismatch (attempting XOR cancellation!) */
    uint64_t g_dom    = authorize_under_triple_branch_skip_glitch(7ULL, 8ULL, 7ULL, 3ULL, 42ULL, 42ULL);
    uint64_t g_rights = authorize_under_triple_branch_skip_glitch(7ULL, 7ULL, 3ULL, 7ULL, 42ULL, 42ULL);
    uint64_t g_epoch  = authorize_under_triple_branch_skip_glitch(7ULL, 7ULL, 7ULL, 3ULL, 41ULL, 42ULL);
    uint64_t g_all3   = authorize_under_triple_branch_skip_glitch(1ULL, 5ULL, 1ULL, 5ULL, 1ULL, 5ULL);

    printf("%016" PRIx64 " %016" PRIx64 " | %04" PRIx64 " %04" PRIx64 " %04" PRIx64 " %04" PRIx64 " traps=%" PRIu64 "\\n",
           ok1, ok2, g_dom, g_rights, g_epoch, g_all3, glitch_trap_counter[0]);
    return 0;
}
"""


class TestCfiVoltageGlitchHardening(unittest.TestCase):
    def test_1500_random_trials_cannot_bypass_triple_branch_skip_cfi_gate(self) -> None:
        checked = analyze(parse(CFI_ZS_PATH.read_text(encoding="utf-8")))
        reports = {r.fn_name: r for r in fuzz_program(checked, trials_per_fn=1500)}
        self.assertEqual(len(reports["authorize_privileged_op"].counterexamples), 0)
        self.assertEqual(len(reports["authorize_under_triple_branch_skip_glitch"].counterexamples), 0)
        self.assertGreater(reports["authorize_under_triple_branch_skip_glitch"].valid_inputs_tested, 800)

    @unittest.skipIf(GCC_BIN is None or RUSTC_BIN is None, "gcc or rustc missing")
    def test_three_way_glitch_containment_python_c_nostd_rust(self) -> None:
        checked = analyze(parse(CFI_ZS_PATH.read_text(encoding="utf-8")))
        mod = load_python_module(checked)
        mod.reset_all_mem()

        ok1 = mod.authorize_privileged_op(7, 7, 7, 3, 42, 42)
        ok2 = mod.authorize_under_triple_branch_skip_glitch(7, 7, 7, 3, 42, 42)
        g_dom = mod.authorize_under_triple_branch_skip_glitch(7, 8, 7, 3, 42, 42)
        g_rights = mod.authorize_under_triple_branch_skip_glitch(7, 7, 3, 7, 42, 42)
        g_epoch = mod.authorize_under_triple_branch_skip_glitch(7, 7, 7, 3, 41, 42)
        g_all3 = mod.authorize_under_triple_branch_skip_glitch(1, 5, 1, 5, 1, 5)

        self.assertEqual(ok1, 0xA5C3_F096_5A3C_0F69)
        self.assertEqual(ok2, 0xA5C3_F096_5A3C_0F69)
        self.assertEqual((g_dom, g_rights, g_epoch, g_all3), (0xDEAD, 0xDEAD, 0xDEAD, 0xDEAD))
        self.assertEqual(mod.glitch_trap_counter[0], 4)

        expected = (
            f"{ok1:016x} {ok2:016x} | {g_dom:04x} {g_rights:04x} {g_epoch:04x} {g_all3:04x} "
            f"traps={mod.glitch_trap_counter[0]}"
        )

        with tempfile.TemporaryDirectory() as tmpdir:
            tmp = Path(tmpdir)
            cf = tmp / "cfi.c"
            ce = tmp / "cfi_c.exe"
            cf.write_text(emit_c(checked) + "\n#include <stdio.h>\n#include <inttypes.h>\n" + C_GLITCH_HARNESS, encoding="utf-8")
            subprocess.run(
                [GCC_BIN, "-std=c11", "-Wall", "-Wextra", "-Werror", "-pedantic", "-O2", str(cf), "-o", str(ce)],
                check=True,
                capture_output=True,
            )
            c_out = subprocess.run([str(ce)], check=True, capture_output=True, text=True).stdout.strip()

            rf = tmp / "cfi.rs"
            ro = tmp / "cfi.o"
            rd = tmp / "drv.c"
            rexe = tmp / "cfi_rs.exe"
            rf.write_text(emit_rust(checked, include_no_std_attr=True, extern_c_abi=True), encoding="utf-8")
            rd.write_text(
                """
                #include <stdint.h>
                #include <stdio.h>
                #include <inttypes.h>
                extern uint64_t glitch_trap_counter[1];
                extern uint64_t authorize_privileged_op(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
                extern uint64_t authorize_under_triple_branch_skip_glitch(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
                """
                + C_GLITCH_HARNESS,
                encoding="utf-8",
            )
            subprocess.run(
                [RUSTC_BIN, "--edition=2021", "--crate-type=lib", "--emit=obj", "-C", "panic=abort", "-D", "warnings", "-O", str(rf), "-o", str(ro)],
                check=True,
                capture_output=True,
            )
            subprocess.run([GCC_BIN, "-std=c11", "-O2", str(rd), str(ro), "-o", str(rexe)], check=True, capture_output=True)
            rs_out = subprocess.run([str(rexe)], check=True, capture_output=True, text=True).stdout.strip()

        self.assertEqual(expected, c_out)
        self.assertEqual(expected, rs_out)


if __name__ == "__main__":
    unittest.main()
