"""Host regressions for the RV64 image. CI also executes run.py on QEMU."""

from itertools import combinations
from pathlib import Path
import unittest

from baremetal.riscv64.run import UART, check_run
from zsc.codegen_py import load_python_module
from zsc.sema import analyze_file

ROOT = Path(__file__).resolve().parents[1]


class TestSealedDispatch(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.kernel = load_python_module(analyze_file(ROOT / "examples/rv64_kernel.zs"))
        cls.kernel.register_ext("hw_read_scause", lambda: 8)
        cls.kernel.register_ext("hw_read_sepc", lambda: 0x40000000)
        cls.kernel.register_ext("hw_write_sepc", lambda pc: None)
        cls.kernel.register_ext("hw_uart_putc", lambda c: None)

    def prepare(self):
        k = self.kernel
        k.reset_all_mem()
        k.spawn_thread(0, 1)
        k.spawn_thread(1, 2)
        k.mint_root_cap(0, 0x80002000, 4096, 3)
        k.establish_badged_ipc_channel(0, 1, 0, 0, 1, 0xA1)
        self.assertEqual(k.ipc_wait_recv(1, 0), k.IPC_OK)
        self.assertEqual(k.seal_send_cap(1), k.STATUS_OK)
        self.assertEqual(k.ep_caps[6], 0)
        return k

    def test_all_single_flips_restore_the_send_cap_before_delivery(self):
        for bit in range(64):
            with self.subTest(bit=bit):
                k = self.prepare()
                clean = k.ecc_vault[1]
                k.ecc_vault[1] ^= 1 << bit
                self.assertEqual(k.dispatch_sealed_ipc(0, 0, 0x80002FF8, 1, 0x1357), k.IPC_OK)
                self.assertEqual(k.ecc_vault[1], clean)
                self.assertEqual(k.ecc_stats, [0, 1, 0])
                self.assertEqual(k.ep_caps[6], 0)
                self.assertEqual((k.read_thread_msg(1), k.read_thread_badge(1)), (0x1357, 0xA1))

    def test_all_double_flips_leave_the_waiter_blocked_without_entering_dispatch(self):
        k = self.prepare()
        clean = k.ecc_vault[1]
        for i, j in combinations(range(64), 2):
            k.ecc_vault[1] = clean ^ (1 << i) ^ (1 << j)
            self.assertEqual(k.dispatch_sealed_ipc(0, 0, 0x80002FF8, 1, 99), k.STATUS_CORRUPT_FAULT)
            self.assertEqual(k.ep_caps[6], 0)
        self.assertEqual(k.ecc_stats, [0, 0, 2016])
        self.assertEqual(k.kernel_counters, [0] * 4)
        self.assertEqual(k.read_thread_state(1), k.THREAD_BLOCKED_RECV)
        self.assertEqual(k.read_thread_msg(1), 0)

    def test_wrong_owner_and_out_of_range_memory_cannot_wake_the_peer(self):
        k = self.prepare()
        k.mint_root_cap(1, 0x80004000, 4096, 3)
        self.assertEqual(k.dispatch_sealed_ipc(1, 1, 0x80004000, 1, 9), k.STATUS_DENIED)
        self.assertEqual(k.dispatch_sealed_ipc(0, 0, 0x80003000, 1, 9), k.STATUS_DENIED)
        self.assertEqual(k.read_thread_state(1), k.THREAD_BLOCKED_RECV)
        self.assertEqual(k.ep_caps[6], 0)


class TestQemuEvidence(unittest.TestCase):
    def test_reject_missing_or_incorrect_hardware_evidence(self):
        trace = "".join(
            f"riscv_cpu_do_interrupt: hart:0, async:0, cause:{cause:016x}, "
            f"epc:0x40000008, tval:0x{addr:016x}, desc=trap\n"
            for cause, addr in [(8, 0)] * 5 + [(13, 0x40001000), (13, 0x40002000)]
        )
        check_run(0, UART, trace)
        for invalid in ("", trace + trace, trace.replace("40001000", "40002000"),
                        trace.replace("40000008", "80200008"), trace.replace("0008,", "0009,")):
            with self.assertRaises(RuntimeError):
                check_run(0, UART, invalid)
        with self.assertRaises(RuntimeError):
            check_run(1, UART, trace)
        with self.assertRaises(RuntimeError):
            check_run(0, UART.replace("badge=b2", "badge=a1"), trace)
