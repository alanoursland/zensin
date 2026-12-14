"""Csmith-style Random AST Fuzzing Tests for Zs-0:
1. Tests `parse(print_program(ast)) == ast` across 300 deeply nested random programs
   to verify 100% parser/pretty-printer invertibility across all operator precedences.
2. Compiles a 25-function randomly generated stateful `.zs` program (with `#` references,
   `@` dereferences, `#fn` indirect calls, shifts, divisions, bitwise math, branches, and
   loops) across Python, GCC Freestanding C11 (`-O2 -Werror`), and `rustc` `#![no_std]` (`-O`),
   asserting 100% bit-for-bit identical results and final memory contents across 500 calls!
"""

from pathlib import Path
import random
import shutil
import subprocess
import tempfile
import unittest
from zsc.ast_fuzzer import RandomZsGenerator
from zsc.codegen_c import emit_c
from zsc.codegen_py import load_python_module
from zsc.codegen_rust import emit_rust
from zsc.parser import parse
from zsc.printer import print_program
from zsc.sema import analyze


GCC_BIN = shutil.which("gcc")
RUSTC_BIN = shutil.which("rustc")


class TestRandomAstCompilerFuzzing(unittest.TestCase):
    def test_300_random_programs_invertible_parse_print_roundtrip(self) -> None:
        for seed in range(300):
            gen = RandomZsGenerator(seed=10_000 + seed)
            prog = gen.gen_differential_program(num_fns=3)
            printed = print_program(prog)
            reparsed = parse(printed)
            self.assertEqual(
                prog,
                reparsed,
                f"Invertibility round-trip mismatch on seed={seed}:\n{printed}",
            )
            # Also ensure static semantic analyzer accepts every generated program!
            analyze(reparsed)

    def test_short_circuit_and_or_path_assumptions_for_ub_safety(self) -> None:
        """Verifies `(b != 0) && ((a / b) > 5)` passes `b != 0` into `UB_DIV` assumptions!"""
        from zsc.verify_lite import verify_lite

        src = """
        fn guarded_div(a: u64, b: u64) -> bool {
            return (b != 0) && ((a / b) > 5)
        }

        fn guarded_or_div(a: u64, b: u64) -> bool {
            return (b == 0) || ((a / b) > 5)
        }
        """
        summary = verify_lite(analyze(parse(src)))
        self.assertEqual(len(summary.verdicts), 2)
        self.assertEqual(summary.falsified, 0)
        self.assertEqual(summary.proven_algebraic, 2)

    @unittest.skipIf(GCC_BIN is None or RUSTC_BIN is None, "gcc or rustc missing")
    def test_csmith_style_three_way_equivalence_500_random_executions(self) -> None:
        gen = RandomZsGenerator(seed=0xC517_2026)
        prog = gen.gen_differential_program(num_fns=25)
        src = print_program(prog)
        checked = analyze(parse(src))

        rng = random.Random(0xABCD_9999)
        test_vectors = []
        for i in range(25):
            fn_name = f"rand_fn_{i}"
            for _ in range(20):
                x = rng.getrandbits(64)
                y = rng.getrandbits(64)
                test_vectors.append((fn_name, x, y))

        # 1. Run all 500 calls sequentially in Python (accumulating `scratch_mem` state!)
        py_mod = load_python_module(checked)
        py_mod.reset_all_mem()
        py_lines = []
        for fn_name, x, y in test_vectors:
            res = getattr(py_mod, fn_name)(x, y)
            py_lines.append(f"{res:016x}")
        py_lines.append("MEM:" + " ".join(f"{w:016x}" for w in py_mod.scratch_mem))
        expected_output = "\n".join(py_lines)

        # Build shared C driver body calling the exact same 500 calls
        call_lines = []
        for fn_name, x, y in test_vectors:
            call_lines.append(f'    printf("%016" PRIx64 "\\n", {fn_name}({hex(x)}ULL, {hex(y)}ULL));')
        call_lines.append('    printf("MEM:");')
        call_lines.append(
            '    for (int i = 0; i < 16; ++i) printf("%s%016" PRIx64, (i ? " " : ""), scratch_mem[i]);'
        )
        call_lines.append('    printf("\\n");')
        main_body = "int main(void) {\n" + "\n".join(call_lines) + "\n    return 0;\n}\n"

        with tempfile.TemporaryDirectory() as tmpdir:
            tmp = Path(tmpdir)

            # 2. Compile & run Freestanding C11 (`gcc -O2 -Werror`)
            c_full = emit_c(checked) + "\n#include <stdio.h>\n#include <inttypes.h>\n" + main_body
            c_file = tmp / "fuzz_c.c"
            c_exe = tmp / "fuzz_c.exe"
            c_file.write_text(c_full, encoding="utf-8")
            p_c = subprocess.run(
                [
                    GCC_BIN,
                    "-std=c11",
                    "-Wall",
                    "-Wextra",
                    "-Werror",
                    "-Wno-tautological-compare",
                    "-pedantic",
                    "-O2",
                    str(c_file),
                    "-o",
                    str(c_exe),
                ],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(p_c.returncode, 0, p_c.stderr)
            c_out = subprocess.run([str(c_exe)], capture_output=True, text=True, check=True).stdout.strip()

            # 3. Compile & run Bare-Metal `#![no_std]` Rust (`rustc --emit=obj -C panic=abort -D warnings -O`)
            rs_code = emit_rust(checked, include_no_std_attr=True, extern_c_abi=True)
            rs_file = tmp / "fuzz_rs.rs"
            rs_obj = tmp / "fuzz_rs.o"
            rs_drv = tmp / "fuzz_drv.c"
            rs_exe = tmp / "fuzz_rs.exe"
            rs_file.write_text(rs_code, encoding="utf-8")

            externs = [
                "#include <stdint.h>",
                "#include <stdio.h>",
                "#include <inttypes.h>",
                "extern uint64_t scratch_mem[16];",
            ]
            for i in range(25):
                externs.append(f"extern uint64_t rand_fn_{i}(uint64_t, uint64_t);")
            rs_drv.write_text("\n".join(externs) + "\n" + main_body, encoding="utf-8")

            p_rs = subprocess.run(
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
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(p_rs.returncode, 0, p_rs.stderr)
            p_link = subprocess.run(
                [GCC_BIN, "-std=c11", "-O2", str(rs_drv), str(rs_obj), "-o", str(rs_exe)],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(p_link.returncode, 0, p_link.stderr)
            rs_out = subprocess.run([str(rs_exe)], capture_output=True, text=True, check=True).stdout.strip()

        self.assertEqual(expected_output, c_out)
        self.assertEqual(expected_output, rs_out)


if __name__ == "__main__":
    unittest.main()
