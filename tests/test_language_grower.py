"""Tests for the Guy Steele / IDL-capture language grower (`zsc/grow.py`):
- Bitfield range & overlap validation
- Predicate encapsulation on grown `table` columns (`_ref_<col>` omitted for refined columns!)
- 100% algebraic discharge (`48 / 48` obligations) on `sv39_mmu_grown.zs`
- Bitfield non-interference & round-trip lens laws across Python, GCC C11, and `#![no_std]` Rust
"""

from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest
from zsc.codegen_c import emit_c
from zsc.codegen_py import load_python_module
from zsc.codegen_rust import emit_rust
from zsc.grow import GrowError, grow_source
from zsc.parser import parse
from zsc.sema import analyze
from zsc.verify_lite import verify_lite


EXAMPLES_DIR = Path(__file__).resolve().parent.parent / "examples"
GCC_BIN = shutil.which("gcc")
RUSTC_BIN = shutil.which("rustc")


class TestLanguageGrower(unittest.TestCase):
    def test_overlapping_and_out_of_range_bitfields_rejected(self) -> None:
        with self.assertRaises(GrowError):
            grow_source(
                """
                bitfield BadOverlap {
                    low: 0..8
                    mid: 7..16
                }
                """
            )
        with self.assertRaises(GrowError):
            grow_source(
                """
                bitfield TooWide {
                    all: 0..65
                }
                """
            )

    def test_sv39_mmu_grown_100_percent_algebraic_proof_and_encapsulation(self) -> None:
        zsg_text = (EXAMPLES_DIR / "sv39_mmu_grown.zsg").read_text(encoding="utf-8")
        grown_zs = grow_source(zsg_text)
        self.assertEqual(grown_zs.strip(), (EXAMPLES_DIR / "sv39_mmu_grown.zs").read_text(encoding="utf-8").strip())
        checked = analyze(parse(grown_zs))

        # Encapsulation check: `root_pt_pa` has predicate `PageAligned4K`, so
        # `AsidTable_ref_root_pt_pa` must NOT exist (preventing raw pointer bypass!),
        # whereas `tlb_flushes: u64` DOES get `AsidTable_ref_tlb_flushes`!
        self.assertNotIn("AsidTable_ref_root_pt_pa", checked.fn_contracts)
        self.assertIn("AsidTable_ref_tlb_flushes", checked.fn_contracts)

        # Native row bounds and the refined store are included in the gate.
        summary = verify_lite(checked)
        self.assertIn("FIELD_PRED", {v.obligation.kind for v in summary.verdicts})
        self.assertEqual(len(summary.verdicts), 48)
        self.assertEqual(summary.proven_algebraic, 48)
        self.assertEqual(summary.falsified, 0)

    @unittest.skipIf(GCC_BIN is None or RUSTC_BIN is None, "gcc or rustc missing")
    def test_sv39_grown_three_way_execution_python_c_rust(self) -> None:
        grown_zs = (EXAMPLES_DIR / "sv39_mmu_grown.zs").read_text(encoding="utf-8")
        checked = analyze(parse(grown_zs))

        mod = load_python_module(checked)
        mod.reset_all_mem()
        satp = mod.register_address_space(5, 0x8020_4000)
        ppn = mod.SatpCsr_get_ppn(satp)
        asid = mod.SatpCsr_get_asid(satp)
        mode = mod.SatpCsr_get_mode(satp)
        c1 = mod.record_tlb_shootdown(5)
        c2 = mod.record_tlb_shootdown(5)
        pa_read = mod.AsidTable_get_root_pt_pa(5)

        self.assertEqual((ppn, asid, mode, c1, c2, pa_read), (0x80204, 5, 8, 1, 2, 0x8020_4000))
        expected = f"{satp:016x} {ppn:x} {asid} {mode} {c1} {c2} {pa_read:x}"

        c_main = """
        int main(void) {
            uint64_t satp = register_address_space(5ULL, 0x80204000ULL);
            uint64_t ppn = SatpCsr_get_ppn(satp);
            uint64_t asid = SatpCsr_get_asid(satp);
            uint64_t mode = SatpCsr_get_mode(satp);
            uint64_t c1 = record_tlb_shootdown(5ULL);
            uint64_t c2 = record_tlb_shootdown(5ULL);
            uint64_t pa = AsidTable_get_root_pt_pa(5ULL);
            printf("%016" PRIx64 " %" PRIx64 " %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIx64 "\\n",
                   satp, ppn, asid, mode, c1, c2, pa);
            return 0;
        }
        """
        with tempfile.TemporaryDirectory() as tmpdir:
            tmp = Path(tmpdir)
            c_file = tmp / "sv39.c"
            c_exe = tmp / "sv39_c.exe"
            c_file.write_text(
                emit_c(checked) + "\n#include <stdio.h>\n#include <inttypes.h>\n" + c_main,
                encoding="utf-8",
            )
            subprocess.run(
                [GCC_BIN, "-std=c11", "-Wall", "-Wextra", "-Werror", "-pedantic", "-O2", str(c_file), "-o", str(c_exe)],
                check=True,
                capture_output=True,
            )
            c_out = subprocess.run([str(c_exe)], check=True, capture_output=True, text=True).stdout.strip()

            rs_file = tmp / "sv39.rs"
            rs_obj = tmp / "sv39.o"
            rs_drv = tmp / "drv.c"
            rs_exe = tmp / "sv39_rs.exe"
            rs_file.write_text(emit_rust(checked, include_no_std_attr=True, extern_c_abi=True), encoding="utf-8")
            rs_drv.write_text(
                """
                #include <stdint.h>
                #include <stdio.h>
                #include <inttypes.h>
                extern uint64_t register_address_space(uint64_t, uint64_t);
                extern uint64_t SatpCsr_get_ppn(uint64_t);
                extern uint64_t SatpCsr_get_asid(uint64_t);
                extern uint64_t SatpCsr_get_mode(uint64_t);
                extern uint64_t record_tlb_shootdown(uint64_t);
                extern uint64_t AsidTable_get_root_pt_pa(uint64_t);
                """
                + c_main,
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
