"""Differential equivalence tests between the Zs-0 Python simulation backend
and GCC-compiled Freestanding C11 native binaries (`gcc -std=c11 -Wall -Wextra -Werror -pedantic -O2`).
"""

from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest
from zsc.codegen_c import emit_c
from zsc.codegen_py import load_python_module
from zsc.parser import parse
from zsc.sema import analyze


EXAMPLES_DIR = Path(__file__).resolve().parent.parent / "examples"
GCC_BIN = shutil.which("gcc")


@unittest.skipIf(GCC_BIN is None, "gcc not found in PATH")
class TestFreestandingCDifferentialWithGCC(unittest.TestCase):
    def _compile_and_run_c(self, zs_source: str, c_main_harness: str) -> str:
        checked = analyze(parse(zs_source))
        c_code = emit_c(checked)

        # Verify all predicates and `must` gates erased from C output
        self.assertNotIn("ZsMustError", c_code)
        for pred_name in checked.preds:
            self.assertNotIn(f" {pred_name}(", c_code)

        full_c = c_code + "\n#include <stdio.h>\n#include <inttypes.h>\n" + c_main_harness
        with tempfile.TemporaryDirectory() as tmpdir:
            tmp = Path(tmpdir)
            c_file = tmp / "prog.c"
            exe_file = tmp / "prog.exe"
            c_file.write_text(full_c, encoding="utf-8")

            cmd = [
                GCC_BIN,
                "-std=c11",
                "-Wall",
                "-Wextra",
                "-Werror",
                "-pedantic",
                "-O2",
                str(c_file),
                "-o",
                str(exe_file),
            ]
            proc = subprocess.run(cmd, capture_output=True, text=True, check=False)
            self.assertEqual(
                proc.returncode,
                0,
                f"GCC compilation failed:\nSTDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}\nCODE:\n{full_c}",
            )

            run_proc = subprocess.run([str(exe_file)], capture_output=True, text=True, check=True)
            return run_proc.stdout.strip()

    def test_page_align_differential_py_vs_c(self) -> None:
        src = (EXAMPLES_DIR / "page_align.zs").read_text(encoding="utf-8")
        checked = analyze(parse(src))
        mod = load_python_module(checked)

        test_addrs = [0x1000, 0x1001, 0x1FFF, 0x2000, 0x8000_0123, 0xFFFF_FFFF_FFFF_E001]
        py_lines = []
        for a in test_addrs:
            d = mod.align_down_4k(a)
            u = mod.align_up_4k(a)
            if (u >> 56) == 0:
                pte = mod.encode_sv39_pte(u, 2 | 8)  # R | X (valid under W^X!)
                dec = mod.decode_sv39_phys(pte)
            else:
                dec = 0
            py_lines.append(f"{d:016x} {u:016x} {dec:016x}")
        for tier in (0, 1, 2):
            py_lines.append(f"tier={mod.classify_access_tier(tier)}")

        c_addrs = ", ".join(f"{hex(a)}ULL" for a in test_addrs)
        harness = f"""
        int main(void) {{
            uint64_t addrs[] = {{ {c_addrs} }};
            for (size_t i = 0; i < {len(test_addrs)}; ++i) {{
                uint64_t a = addrs[i];
                uint64_t d = align_down_4k(a);
                uint64_t u = align_up_4k(a);
                uint64_t dec = 0ULL;
                if ((u >> 56ULL) == 0ULL) {{
                    uint64_t pte = encode_sv39_pte(u, 10ULL);
                    dec = decode_sv39_phys(pte);
                }}
                printf("%016" PRIx64 " %016" PRIx64 " %016" PRIx64 "\\n", d, u, dec);
            }}
            for (uint64_t t = 0; t < 3; ++t) {{
                printf("tier=%" PRIu64 "\\n", classify_access_tier(t));
            }}
            return 0;
        }}
        """
        c_out = self._compile_and_run_c(src, harness)
        self.assertEqual("\n".join(py_lines), c_out)

    def test_frame_allocator_stateful_differential_py_vs_c(self) -> None:
        src = (EXAMPLES_DIR / "frame_allocator.zs").read_text(encoding="utf-8")
        checked = analyze(parse(src))
        mod = load_python_module(checked)
        mod.reset_all_mem()

        py_results = [
            mod.alloc_first_free(),
            mod.alloc_first_free(),
            mod.alloc_specific_frame(130),
            mod.alloc_specific_frame(130),  # already allocated -> 0
            1 if mod.is_frame_allocated(130) else 0,
            1 if mod.free_frame(0x80000000) else 0,
            1 if mod.free_frame(0x80000000) else 0,  # double-free -> false (0)
            mod.alloc_first_free(),  # re-allocates frame 0!
        ]
        py_bitmap = list(mod.frame_bitmap)

        harness = """
        int main(void) {
            uint64_t r0 = alloc_first_free();
            uint64_t r1 = alloc_first_free();
            uint64_t r2 = alloc_specific_frame(130ULL);
            uint64_t r3 = alloc_specific_frame(130ULL);
            uint64_t r4 = is_frame_allocated(130ULL) ? 1ULL : 0ULL;
            uint64_t r5 = free_frame(0x80000000ULL) ? 1ULL : 0ULL;
            uint64_t r6 = free_frame(0x80000000ULL) ? 1ULL : 0ULL;
            uint64_t r7 = alloc_first_free();
            printf("%" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 "\\n",
                   r0, r1, r2, r3, r4, r5, r6, r7);
            printf("%016" PRIx64 " %016" PRIx64 " %016" PRIx64 " %016" PRIx64 "\\n",
                   frame_bitmap[0], frame_bitmap[1], frame_bitmap[2], frame_bitmap[3]);
            return 0;
        }
        """
        c_out = self._compile_and_run_c(src, harness)
        expected = (
            " ".join(str(x) for x in py_results)
            + "\n"
            + " ".join(f"{w:016x}" for w in py_bitmap)
        )
        self.assertEqual(expected, c_out)

    def test_capability_vault_and_trap_dispatch_differential_py_vs_c(self) -> None:
        # 1. Capability Vault
        cap_src = (EXAMPLES_DIR / "capability_vault.zs").read_text(encoding="utf-8")
        cap_checked = analyze(parse(cap_src))
        cap_mod = load_python_module(cap_checked)
        cap_mod.reset_all_mem()

        cap_mod.mint_root_cap(0, 0x10000, 0x8000, 7)  # R|W|X
        s1 = cap_mod.attenuate_cap(0, 1, 0x2000, 0x4000, 3)  # R|W
        s2 = cap_mod.check_cap_access(1, 0x13000, 0x1000, 2)  # W ok -> 1
        s3 = cap_mod.check_cap_access(1, 0x13000, 0x1000, 4)  # X denied -> 0
        s4 = cap_mod.attenuate_cap(1, 2, 0xFFFF_FFFF_FFFF_F000, 0x2000, 1)  # wraparound denied -> 0
        # Inject 1-bit hardware corruption into slot 1's perms word!
        cap_mod.cap_table[1 * 4 + 2] ^= 4  # Attacker tries to flip EXEC bit via Rowhammer!
        s5 = cap_mod.check_cap_access(1, 0x13000, 0x100, 1)  # Must return 0xDEAD!

        cap_harness = """
        int main(void) {
            mint_root_cap(0ULL, 0x10000ULL, 0x8000ULL, 7ULL);
            uint64_t s1 = attenuate_cap(0ULL, 1ULL, 0x2000ULL, 0x4000ULL, 3ULL);
            uint64_t s2 = check_cap_access(1ULL, 0x13000ULL, 0x1000ULL, 2ULL);
            uint64_t s3 = check_cap_access(1ULL, 0x13000ULL, 0x1000ULL, 4ULL);
            uint64_t s4 = attenuate_cap(1ULL, 2ULL, 0xFFFFFFFFFFFFF000ULL, 0x2000ULL, 1ULL);
            cap_table[1 * 4 + 2] ^= 4ULL;
            uint64_t s5 = check_cap_access(1ULL, 0x13000ULL, 0x100ULL, 1ULL);
            printf("%" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 "\\n", s1, s2, s3, s4, s5);
            return 0;
        }
        """
        c_cap_out = self._compile_and_run_c(cap_src, cap_harness)
        self.assertEqual(f"{s1} {s2} {s3} {s4} {s5}", c_cap_out)
        self.assertEqual(s5, 0xDEAD)

        # 2. Trap Dispatch (#fn hashes & (@handler) indirect calls)
        trap_src = (EXAMPLES_DIR / "trap_dispatch.zs").read_text(encoding="utf-8")
        trap_checked = analyze(parse(trap_src))
        trap_mod = load_python_module(trap_checked)
        trap_mod.reset_all_mem()

        t0 = trap_mod.dispatch_syscall(0, 40, 2)
        t1 = trap_mod.dispatch_syscall(1, 0xFF00, 0x0FF0)
        t2 = trap_mod.dispatch_syscall(2, 10, 25)
        t3 = trap_mod.dispatch_syscall(99, 1, 2)

        trap_harness = """
        int main(void) {
            uint64_t t0 = dispatch_syscall(0ULL, 40ULL, 2ULL);
            uint64_t t1 = dispatch_syscall(1ULL, 0xFF00ULL, 0x0FF0ULL);
            uint64_t t2 = dispatch_syscall(2ULL, 10ULL, 25ULL);
            uint64_t t3 = dispatch_syscall(99ULL, 1ULL, 2ULL);
            printf("%" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 " | %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 "\\n",
                   t0, t1, t2, t3,
                   syscall_stats[0], syscall_stats[1], syscall_stats[2], syscall_stats[3]);
            return 0;
        }
        """
        c_trap_out = self._compile_and_run_c(trap_src, trap_harness)
        st = trap_mod.syscall_stats
        self.assertEqual(f"{t0} {t1} {t2} {t3} | {st[0]} {st[1]} {st[2]} {st[3]}", c_trap_out)


if __name__ == "__main__":
    unittest.main()
