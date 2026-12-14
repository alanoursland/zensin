"""Exhaustive Single-Bit Self-Healing (64/64) and Double-Bit Fault Trapping (2,016/2,016)
Verification for `examples/secded_ecc.zs` across Python, GCC Freestanding C11, and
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
from zsc.parser import parse
from zsc.sema import analyze
from zsc.verify_lite import verify_lite


SECDED_PATH = Path(__file__).resolve().parent.parent / "examples" / "secded_ecc.zs"
GCC_BIN = shutil.which("gcc")
RUSTC_BIN = shutil.which("rustc")


C_EXHAUSTIVE_SECDED_HARNESS = """
int main(void) {
    const uint64_t payload = 0x01A5B6C7D8E9F31ULL; /* 57-bit capability payload */
    uint64_t out_val = 0;

    /* 1. Clean read */
    vault_store_cap(0ULL, payload);
    uint64_t clean_st = vault_read_and_heal(0ULL, &out_val);
    if (clean_st != 0ULL || out_val != payload) {
        printf("CLEAN_FAIL\\n");
        return 1;
    }

    /* 2. Exhaustive 64 single-bit flips + sequential scrub resilience! */
    uint64_t healed_ok = 0;
    for (uint64_t b = 0; b < 64ULL; ++b) {
        vault_store_cap(2ULL, payload);
        ecc_vault[2] ^= (1ULL << b);
        out_val = 0;
        uint64_t st = vault_read_and_heal(2ULL, &out_val);
        /* Also inject a SECOND single-bit flip AFTER scrubbing to prove RAM was healed! */
        ecc_vault[2] ^= (1ULL << ((b + 17ULL) & 63ULL));
        uint64_t out_val2 = 0;
        uint64_t st2 = vault_read_and_heal(2ULL, &out_val2);
        if (st == 1ULL && out_val == payload && st2 == 1ULL && out_val2 == payload) {
            healed_ok++;
        }
    }

    /* 3. Exhaustive C(64, 2) = 2,016 double-bit flips! */
    uint64_t trapped_2bit = 0;
    for (uint64_t i = 0; i < 64ULL; ++i) {
        for (uint64_t j = i + 1ULL; j < 64ULL; ++j) {
            vault_store_cap(5ULL, payload);
            ecc_vault[5] ^= ((1ULL << i) | (1ULL << j));
            out_val = 999ULL;
            uint64_t st = vault_read_and_heal(5ULL, &out_val);
            if (st == 0xDEADULL && out_val == 0ULL) {
                trapped_2bit++;
            }
        }
    }

    printf("healed=%" PRIu64 "/64 trapped2=%" PRIu64 "/2016 stats=%" PRIu64 ",%" PRIu64 ",%" PRIu64 "\\n",
           healed_ok, trapped_2bit, ecc_stats[0], ecc_stats[1], ecc_stats[2]);
    return 0;
}
"""


class TestSecdedSelfHealingCapabilities(unittest.TestCase):
    def test_verify_lite_discharges_all_43_secded_obligations(self) -> None:
        checked = analyze(parse(SECDED_PATH.read_text(encoding="utf-8")))
        summary = verify_lite(checked)
        self.assertEqual(len(summary.verdicts), 43)
        self.assertEqual(summary.proven_algebraic, 43)
        self.assertEqual(summary.falsified, 0)

    def test_exhaustive_python_64_single_and_2016_double_bit_faults(self) -> None:
        checked = analyze(parse(SECDED_PATH.read_text(encoding="utf-8")))
        mod = load_python_module(checked)
        mod.reset_all_mem()

        payload = 0x01A5_B6C7_D8E9_F31
        out_cell = mod._Cell(0)
        out_ref = mod.ZsVarRef(out_cell, "out")

        mod.vault_store_cap(0, payload)
        self.assertEqual(mod.vault_read_and_heal(0, out_ref), 0)
        self.assertEqual(out_cell.val, payload)

        # All 64 single-bit flips + post-scrub second single-bit flip!
        for b in range(64):
            mod.vault_store_cap(2, payload)
            mod.ecc_vault[2] ^= (1 << b)
            out_cell.val = 0
            st1 = mod.vault_read_and_heal(2, out_ref)
            self.assertEqual(st1, 1, f"Failed to self-heal bit {b}")
            self.assertEqual(out_cell.val, payload, f"Wrong healed payload on bit {b}")

            # Because RAM was scrubbed in-place, a subsequent SEU on another bit also heals!
            mod.ecc_vault[2] ^= (1 << ((b + 17) & 63))
            out_cell.val = 0
            st2 = mod.vault_read_and_heal(2, out_ref)
            self.assertEqual(st2, 1)
            self.assertEqual(out_cell.val, payload)

        # All C(64, 2) = 2,016 double-bit flips!
        trapped = 0
        for i in range(64):
            for j in range(i + 1, 64):
                mod.vault_store_cap(5, payload)
                mod.ecc_vault[5] ^= (1 << i) | (1 << j)
                out_cell.val = 999
                st = mod.vault_read_and_heal(5, out_ref)
                self.assertEqual(st, 0xDEAD, f"Double-bit ({i}, {j}) escaped trap!")
                self.assertEqual(out_cell.val, 0)
                trapped += 1
        self.assertEqual(trapped, 2016)
        self.assertEqual(mod.ecc_stats, [1, 128, 2016])

    @unittest.skipIf(GCC_BIN is None or RUSTC_BIN is None, "gcc or rustc missing")
    def test_exhaustive_native_c_and_nostd_rust_2080_fault_trials(self) -> None:
        checked = analyze(parse(SECDED_PATH.read_text(encoding="utf-8")))
        expected = "healed=64/64 trapped2=2016/2016 stats=1,128,2016"

        with tempfile.TemporaryDirectory() as tmpdir:
            tmp = Path(tmpdir)

            # 1. Freestanding C11 (`gcc -O2 -Werror`)
            c_file = tmp / "secded.c"
            c_exe = tmp / "secded_c.exe"
            c_file.write_text(
                emit_c(checked) + "\n#include <stdio.h>\n#include <inttypes.h>\n" + C_EXHAUSTIVE_SECDED_HARNESS,
                encoding="utf-8",
            )
            subprocess.run(
                [GCC_BIN, "-std=c11", "-Wall", "-Wextra", "-Werror", "-pedantic", "-O2", str(c_file), "-o", str(c_exe)],
                check=True,
                capture_output=True,
            )
            c_out = subprocess.run([str(c_exe)], check=True, capture_output=True, text=True).stdout.strip()

            # 2. Bare-Metal `#![no_std]` Rust (`rustc --emit=obj -C panic=abort -O`)
            rs_file = tmp / "secded.rs"
            rs_obj = tmp / "secded.o"
            rs_drv = tmp / "drv.c"
            rs_exe = tmp / "secded_rs.exe"
            rs_file.write_text(emit_rust(checked, include_no_std_attr=True, extern_c_abi=True), encoding="utf-8")
            rs_drv.write_text(
                """
                #include <stdint.h>
                #include <stdio.h>
                #include <inttypes.h>
                extern uint64_t ecc_vault[16];
                extern uint64_t ecc_stats[3];
                extern void vault_store_cap(uint64_t, uint64_t);
                extern uint64_t vault_read_and_heal(uint64_t, uint64_t *);
                """
                + C_EXHAUSTIVE_SECDED_HARNESS,
                encoding="utf-8",
            )
            subprocess.run(
                [
                    RUSTC_BIN,
                    "--edition=2021",
                    "--crate-type=lib",
                    "--emit=obj",
                    "-C",
                    "panic=abort",
                    "-D",
                    "warnings",
                    "-O",
                    str(rs_file),
                    "-o",
                    str(rs_obj),
                ],
                check=True,
                capture_output=True,
            )
            subprocess.run([GCC_BIN, "-std=c11", "-O2", str(rs_drv), str(rs_obj), "-o", str(rs_exe)], check=True)
            rs_out = subprocess.run([str(rs_exe)], check=True, capture_output=True, text=True).stdout.strip()

        self.assertEqual(expected, c_out)
        self.assertEqual(expected, rs_out)


if __name__ == "__main__":
    unittest.main()
