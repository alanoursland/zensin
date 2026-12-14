"""Three-Way Hardware-in-the-Loop Tests for `examples/riscv_trap_kernel.zs`:
1. Verifies `ext fn` hardware CSR & NS16550A UART hooks execute identically across
   Python (`register_ext`), GCC Freestanding C11 (`extern`), and Bare-Metal `#![no_std]`
   Rust (`extern "C"` linked against C CSR register mocks).
2. Verifies Python simulation catches buggy hardware mocks that violate an `ext fn`
   architectural postcondition (`EvenInstAddr` on `hw_read_sepc`).
3. Verifies 16 / 16 proof obligations discharge algebraically via `verify-lite`.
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


KERNEL_ZS_PATH = Path(__file__).resolve().parent.parent / "examples" / "riscv_trap_kernel.zs"
GCC_BIN = shutil.which("gcc")
RUSTC_BIN = shutil.which("rustc")


C_MOCK_RISCV_HW_AND_MAIN = """
static uint64_t mock_stvec = 0;
static uint64_t mock_satp = 0;
static uint64_t mock_scause = 0;
static uint64_t mock_sepc = 0;
static uint64_t mock_sfence_count = 0;
static char mock_uart_buf[64];
static size_t mock_uart_len = 0;

void hw_uart_putc(uint64_t byte) {
    if (mock_uart_len < 63) {
        mock_uart_buf[mock_uart_len++] = (char)(byte & 0x7FULL);
        mock_uart_buf[mock_uart_len] = '\\0';
    }
}
void hw_write_stvec(uint64_t vec_addr) { mock_stvec = vec_addr; }
void hw_write_satp(uint64_t satp_val) { mock_satp = satp_val; }
void hw_sfence_vma(void) { mock_sfence_count++; }
uint64_t hw_read_scause(void) { return mock_scause; }
uint64_t hw_read_sepc(void) { return mock_sepc; }
void hw_write_sepc(uint64_t next_epc) { mock_sepc = next_epc; }

int main(void) {
    kernel_boot_init(0x80200100ULL, 0x80400000ULL);

    /* Trap 1: U-mode ECALL (scause=8) at sepc=0x10040 with a0=1 (echo '.') */
    mock_scause = 8ULL;
    mock_sepc = 0x10040ULL;
    uint64_t act1 = kernel_trap_handler(1ULL, 0ULL);
    uint64_t epc_after_ecall = mock_sepc;

    /* Trap 2: Supervisor Timer Interrupt (scause=0x8000000000000005) at sepc=0x10080 */
    mock_scause = 0x8000000000000005ULL;
    mock_sepc = 0x10080ULL;
    uint64_t act2 = kernel_trap_handler(0ULL, 0ULL);
    uint64_t epc_after_timer = mock_sepc;

    /* Trap 3: Store Page Fault (scause=15) at sepc=0x100A4 */
    mock_scause = 15ULL;
    mock_sepc = 0x100A4ULL;
    uint64_t act3 = kernel_trap_handler(0ULL, 0ULL);

    printf("stvec=%016" PRIx64 " satp=%016" PRIx64 " sfence=%" PRIu64 "\\n",
           mock_stvec, mock_satp, mock_sfence_count);
    printf("acts=%" PRIu64 ",%" PRIu64 ",%" PRIu64 " epcs=%016" PRIx64 ",%016" PRIx64 "\\n",
           act1, act2, act3, epc_after_ecall, epc_after_timer);
    printf("cnts=%" PRIu64 ",%" PRIu64 ",%" PRIu64 ",%" PRIu64 " uart=[%s]\\n",
           kernel_counters[0], kernel_counters[1], kernel_counters[2], kernel_counters[3],
           mock_uart_buf);
    return 0;
}
"""


class TestRiscvExtHardwareBoundary(unittest.TestCase):
    def _bind_python_hw_mock(self, mod):
        hw = {
            "stvec": 0,
            "satp": 0,
            "scause": 0,
            "sepc": 0,
            "sfence": 0,
            "uart": [],
        }
        mod.register_ext("hw_uart_putc", lambda b: hw["uart"].append(chr(b)))
        mod.register_ext("hw_write_stvec", lambda a: hw.__setitem__("stvec", a))
        mod.register_ext("hw_write_satp", lambda s: hw.__setitem__("satp", s))
        mod.register_ext("hw_sfence_vma", lambda: hw.__setitem__("sfence", hw["sfence"] + 1))
        mod.register_ext("hw_read_scause", lambda: hw["scause"])
        mod.register_ext("hw_read_sepc", lambda: hw["sepc"])
        mod.register_ext("hw_write_sepc", lambda p: hw.__setitem__("sepc", p))
        return hw

    def test_verify_lite_proves_100_percent_of_riscv_trap_kernel(self) -> None:
        checked = analyze(parse(KERNEL_ZS_PATH.read_text(encoding="utf-8")))
        summary = verify_lite(checked)
        self.assertEqual(len(summary.verdicts), 16)
        self.assertEqual(summary.proven_algebraic, 16)
        self.assertEqual(summary.falsified, 0)

    def test_ext_postcondition_catches_misaligned_sepc_from_hardware_mock(self) -> None:
        checked = analyze(parse(KERNEL_ZS_PATH.read_text(encoding="utf-8")))
        mod = load_python_module(checked)
        hw = self._bind_python_hw_mock(mod)
        hw["scause"] = 8
        hw["sepc"] = 0x10041  # Odd PC violates RISC-V IALIGN=16 (`EvenInstAddr`)!
        with self.assertRaises(mod.ZsMustError) as ctx:
            mod.kernel_trap_handler(0, 0)
        self.assertIn("Postcondition failed in ext 'hw_read_sepc'", str(ctx.exception))

    @unittest.skipIf(GCC_BIN is None or RUSTC_BIN is None, "gcc or rustc missing")
    def test_three_way_riscv_boot_and_trap_simulation_py_c_rust(self) -> None:
        checked = analyze(parse(KERNEL_ZS_PATH.read_text(encoding="utf-8")))
        mod = load_python_module(checked)
        mod.reset_all_mem()
        hw = self._bind_python_hw_mock(mod)

        mod.kernel_boot_init(0x8020_0100, 0x8040_0000)

        hw["scause"] = 8
        hw["sepc"] = 0x10040
        act1 = mod.kernel_trap_handler(1, 0)
        epc_after_ecall = hw["sepc"]

        hw["scause"] = 0x8000_0000_0000_0005
        hw["sepc"] = 0x10080
        act2 = mod.kernel_trap_handler(0, 0)
        epc_after_timer = hw["sepc"]

        hw["scause"] = 15
        hw["sepc"] = 0x100A4
        act3 = mod.kernel_trap_handler(0, 0)

        uart_str = "".join(hw["uart"])
        cnts = mod.kernel_counters
        py_summary = (
            f"stvec={hw['stvec']:016x} satp={hw['satp']:016x} sfence={hw['sfence']}\n"
            f"acts={act1},{act2},{act3} epcs={epc_after_ecall:016x},{epc_after_timer:016x}\n"
            f"cnts={cnts[0]},{cnts[1]},{cnts[2]},{cnts[3]} uart=[{uart_str}]"
        )
        # Verify expected UART output: "ZS0\n.!" -> clean newline + '.' + '!'
        self.assertEqual(uart_str, "ZS0\n.!")
        self.assertEqual(epc_after_ecall, 0x10044)
        self.assertEqual(epc_after_timer, 0x10080)

        with tempfile.TemporaryDirectory() as tmpdir:
            tmp = Path(tmpdir)

            # Freestanding C11 via GCC
            c_file = tmp / "rv_c.c"
            c_exe = tmp / "rv_c.exe"
            c_file.write_text(
                emit_c(checked) + "\n#include <stdio.h>\n#include <inttypes.h>\n" + C_MOCK_RISCV_HW_AND_MAIN,
                encoding="utf-8",
            )
            subprocess.run(
                [GCC_BIN, "-std=c11", "-Wall", "-Wextra", "-Werror", "-pedantic", "-O2", str(c_file), "-o", str(c_exe)],
                check=True,
                capture_output=True,
            )
            c_out = subprocess.run([str(c_exe)], check=True, capture_output=True, text=True).stdout.strip()

            # Bare-Metal `#![no_std]` Rust `.o` via `rustc --emit=obj`
            rs_file = tmp / "rv_rs.rs"
            rs_obj = tmp / "rv_rs.o"
            rs_drv = tmp / "drv.c"
            rs_exe = tmp / "rv_rs.exe"
            rs_file.write_text(emit_rust(checked, include_no_std_attr=True, extern_c_abi=True), encoding="utf-8")
            rs_drv.write_text(
                """
                #include <stdint.h>
                #include <stdio.h>
                #include <inttypes.h>
                extern uint64_t kernel_counters[4];
                extern void kernel_boot_init(uint64_t, uint64_t);
                extern uint64_t kernel_trap_handler(uint64_t, uint64_t);
                """
                + C_MOCK_RISCV_HW_AND_MAIN,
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

        self.assertEqual(py_summary, c_out)
        self.assertEqual(py_summary, rs_out)


if __name__ == "__main__":
    unittest.main()
