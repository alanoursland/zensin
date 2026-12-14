"""Three-way differential & C-FFI interop tests verifying `#![no_std]` Rust
(`rustc --crate-type=lib --emit=obj -C panic=abort -D warnings -O` linked into native x86-64 binaries)
against the Zs-0 Python simulator across all microkernel example modules.
"""

from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest
from zsc.codegen_py import load_python_module
from zsc.codegen_rust import emit_rust
from zsc.parser import parse
from zsc.sema import analyze


EXAMPLES_DIR = Path(__file__).resolve().parent.parent / "examples"
RUSTC_BIN = shutil.which("rustc")
GCC_BIN = shutil.which("gcc")


@unittest.skipIf(RUSTC_BIN is None, "rustc not found in PATH")
class TestRustNoStdAndDifferential(unittest.TestCase):
    def test_all_examples_compile_strict_no_std_rlib(self) -> None:
        """Verifies every emitted `.rs` module compiles standalone under `#![no_std]`
        with `rustc --edition=2021 --crate-type=rlib -D warnings -O`.
        """
        for zs_file in sorted(EXAMPLES_DIR.glob("*.zs")):
            if zs_file.name == "cve_wraparound_demo.zs":
                continue
            with self.subTest(module=zs_file.name):
                checked = analyze(parse(zs_file.read_text(encoding="utf-8")))
                rs_code = emit_rust(checked, include_no_std_attr=True)
                self.assertIn("#![no_std]", rs_code)
                for pred_name in checked.preds:
                    self.assertNotIn(f"fn {pred_name}(", rs_code)

                with tempfile.TemporaryDirectory() as tmpdir:
                    tmp = Path(tmpdir)
                    rs_path = tmp / "mod_no_std.rs"
                    rlib_path = tmp / "libmod_no_std.rlib"
                    rs_path.write_text(rs_code, encoding="utf-8")

                    proc = subprocess.run(
                        [
                            RUSTC_BIN,
                            "--edition=2021",
                            "--crate-type=rlib",
                            "-D",
                            "warnings",
                            "-O",
                            str(rs_path),
                            "-o",
                            str(rlib_path),
                        ],
                        capture_output=True,
                        text=True,
                        check=False,
                    )
                    self.assertEqual(
                        proc.returncode,
                        0,
                        f"rustc #![no_std] failed for {zs_file.name}:\n{proc.stderr}\nCODE:\n{rs_code}",
                    )

    def _compile_no_std_rust_obj_and_run_via_c_ffi(self, zs_source: str, c_driver: str) -> str:
        """Compiles Zs-0 to `#![no_std]` Rust (`extern "C"` ABI), builds a freestanding COFF `.o`
        via `rustc --emit=obj -C panic=abort -D warnings -O`, links with `gcc`, and runs native code!
        """
        assert GCC_BIN is not None
        checked = analyze(parse(zs_source))
        rs_mod = emit_rust(checked, include_no_std_attr=True, extern_c_abi=True)

        with tempfile.TemporaryDirectory() as tmpdir:
            tmp = Path(tmpdir)
            rs_path = tmp / "zs_nostd.rs"
            obj_path = tmp / "zs_nostd.o"
            c_path = tmp / "driver.c"
            exe_path = tmp / "run.exe"
            rs_path.write_text(rs_mod, encoding="utf-8")
            c_path.write_text(c_driver, encoding="utf-8")

            rs_proc = subprocess.run(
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
                    str(rs_path),
                    "-o",
                    str(obj_path),
                ],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(
                rs_proc.returncode,
                0,
                f"rustc #![no_std] object build failed:\n{rs_proc.stderr}\nCODE:\n{rs_mod}",
            )

            gcc_proc = subprocess.run(
                [GCC_BIN, "-std=c11", "-O2", str(c_path), str(obj_path), "-o", str(exe_path)],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(
                gcc_proc.returncode,
                0,
                f"GCC link against rustc #![no_std] .o failed:\n{gcc_proc.stderr}",
            )

            run_proc = subprocess.run([str(exe_path)], capture_output=True, text=True, check=True)
            return run_proc.stdout.strip()

    @unittest.skipIf(GCC_BIN is None, "gcc not found for C-FFI linking")
    def test_three_way_no_std_rust_execution_and_c_ffi_interop(self) -> None:
        # 1. Frame allocator (`#![no_std]` Rust object linked to C driver)
        fa_src = (EXAMPLES_DIR / "frame_allocator.zs").read_text(encoding="utf-8")
        fa_mod = load_python_module(analyze(parse(fa_src)))
        fa_mod.reset_all_mem()
        py_seq = [
            fa_mod.alloc_first_free(),
            fa_mod.alloc_specific_frame(65),
            1 if fa_mod.is_frame_allocated(65) else 0,
            1 if fa_mod.free_frame(0x80000000) else 0,
            1 if fa_mod.free_frame(0x80000000) else 0,
            fa_mod.alloc_first_free(),
        ]
        fa_rs_out = self._compile_no_std_rust_obj_and_run_via_c_ffi(
            fa_src,
            """
            #include <stdint.h>
            #include <stdbool.h>
            #include <stdio.h>
            #include <inttypes.h>

            extern uint64_t alloc_first_free(void);
            extern uint64_t alloc_specific_frame(uint64_t);
            extern bool is_frame_allocated(uint64_t);
            extern bool free_frame(uint64_t);

            int main(void) {
                uint64_t r0 = alloc_first_free();
                uint64_t r1 = alloc_specific_frame(65ULL);
                uint64_t r2 = is_frame_allocated(65ULL) ? 1ULL : 0ULL;
                uint64_t r3 = free_frame(0x80000000ULL) ? 1ULL : 0ULL;
                uint64_t r4 = free_frame(0x80000000ULL) ? 1ULL : 0ULL;
                uint64_t r5 = alloc_first_free();
                printf("%" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 "\\n",
                       r0, r1, r2, r3, r4, r5);
                return 0;
            }
            """,
        )
        self.assertEqual(" ".join(str(x) for x in py_seq), fa_rs_out)

        # 2. Capability vault + 1-bit fault injection across C-to-Rust `cap_table` static!
        cap_src = (EXAMPLES_DIR / "capability_vault.zs").read_text(encoding="utf-8")
        cap_mod = load_python_module(analyze(parse(cap_src)))
        cap_mod.reset_all_mem()
        cap_mod.mint_root_cap(0, 0x40000, 0x10000, 7)
        a1 = cap_mod.attenuate_cap(0, 3, 0x1000, 0x2000, 3)
        a2 = cap_mod.check_cap_access(3, 0x41000, 0x1000, 2)
        cap_mod.cap_table[3 * 4 + 0] ^= (1 << 41)  # Flip bit 41 of `base`
        a3 = cap_mod.check_cap_access(3, 0x41000, 0x1000, 2)

        cap_rs_out = self._compile_no_std_rust_obj_and_run_via_c_ffi(
            cap_src,
            """
            #include <stdint.h>
            #include <stdio.h>
            #include <inttypes.h>

            extern uint64_t cap_table[64];
            extern void mint_root_cap(uint64_t, uint64_t, uint64_t, uint64_t);
            extern uint64_t attenuate_cap(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
            extern uint64_t check_cap_access(uint64_t, uint64_t, uint64_t, uint64_t);

            int main(void) {
                mint_root_cap(0ULL, 0x40000ULL, 0x10000ULL, 7ULL);
                uint64_t a1 = attenuate_cap(0ULL, 3ULL, 0x1000ULL, 0x2000ULL, 3ULL);
                uint64_t a2 = check_cap_access(3ULL, 0x41000ULL, 0x1000ULL, 2ULL);
                cap_table[12] ^= (1ULL << 41);
                uint64_t a3 = check_cap_access(3ULL, 0x41000ULL, 0x1000ULL, 2ULL);
                printf("%" PRIu64 " %" PRIu64 " %" PRIu64 "\\n", a1, a2, a3);
                return 0;
            }
            """,
        )
        self.assertEqual(f"{a1} {a2} {a3}", cap_rs_out)
        self.assertEqual(a3, 0xDEAD)

        # 3. Trap dispatch (#fn function references & (@handler) indirect calls & #local_var)
        tr_src = (EXAMPLES_DIR / "trap_dispatch.zs").read_text(encoding="utf-8")
        tr_mod = load_python_module(analyze(parse(tr_src)))
        tr_mod.reset_all_mem()
        v0 = trap_v0 = tr_mod.dispatch_syscall(0, 100, 23)
        v1 = trap_v1 = tr_mod.dispatch_syscall(1, 0xAAAA, 0x5555)
        v2 = trap_v2 = tr_mod.dispatch_syscall(2, 5, 99)

        tr_rs_out = self._compile_no_std_rust_obj_and_run_via_c_ffi(
            tr_src,
            """
            #include <stdint.h>
            #include <stdio.h>
            #include <inttypes.h>

            extern uint64_t syscall_stats[4];
            extern uint64_t dispatch_syscall(uint64_t, uint64_t, uint64_t);

            int main(void) {
                uint64_t v0 = dispatch_syscall(0ULL, 100ULL, 23ULL);
                uint64_t v1 = dispatch_syscall(1ULL, 0xAAAAULL, 0x5555ULL);
                uint64_t v2 = dispatch_syscall(2ULL, 5ULL, 99ULL);
                printf("%" PRIu64 " %" PRIu64 " %" PRIu64 " | %" PRIu64 " %" PRIu64 " %" PRIu64 "\\n",
                       v0, v1, v2, syscall_stats[0], syscall_stats[1], syscall_stats[2]);
                return 0;
            }
            """,
        )
        st = tr_mod.syscall_stats
        self.assertEqual(f"{trap_v0} {trap_v1} {trap_v2} | {st[0]} {st[1]} {st[2]}", tr_rs_out)


if __name__ == "__main__":
    unittest.main()
