"""End-to-end verification of the integrated `microkernel_ipc.zs` subsystem:
- Unforgeable seL4-style badged synchronous IPC & authority confinement
- Round-robin scheduler skipping blocked threads and waking receivers on rendezvous
- Exhaustive 512-bit hardware SEU fault-injection containment (256 cap bits + 256 endpoint bits)
- Three-way bit-for-bit execution equivalence: Python == Freestanding C11 (GCC) == #![no_std] Rust (rustc)
"""

from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest
from zsc.codegen_c import emit_c
from zsc.codegen_py import load_python_module
from zsc.codegen_rust import emit_rust
from zsc.fuzzer import run_single_bit_fault_campaign
from zsc.parser import parse
from zsc.sema import analyze


IPC_ZS_PATH = Path(__file__).resolve().parent.parent / "examples" / "microkernel_ipc.zs"
GCC_BIN = shutil.which("gcc")
RUSTC_BIN = shutil.which("rustc")


C_IPC_SCENARIO_MAIN = """
int main(void) {
    init_endpoint(0ULL);
    spawn_thread(0ULL, 1ULL);  /* Server in Domain 1 */
    spawn_thread(3ULL, 2ULL);  /* Client A in Domain 2 */
    spawn_thread(4ULL, 3ULL);  /* Sub-delegate Client B in Domain 3 */

    /* Slot 0: Master unbadged R+S capability owned by Server (tid 0) */
    mint_ep_cap(0ULL, 0ULL, 0ULL, 3ULL, 0ULL);

    /* Slot 1: Server derives badged SEND-only cap (badge 0xCAFE) for Client A (tid 3) */
    uint64_t d1 = derive_ep_cap(0ULL, 1ULL, 3ULL, 1ULL, 0xCAFEULL);

    /* Slot 2: Client A attempts to re-derive cap to Client B (tid 4) with forged badge 0xBEEF!
     * Kernel MUST preserve parent badge 0xCAFE! */
    uint64_t d2 = derive_ep_cap(1ULL, 2ULL, 4ULL, 1ULL, 0xBEEFULL);

    /* Security check 1: Client A tries to WAIT/RECV using SEND-only cap slot 1 -> DENIED (0) */
    uint64_t hijack_recv = ipc_wait_recv(3ULL, 1ULL);

    /* Security check 2: Client A tries to steal Server's master cap slot 0 -> DENIED (0) */
    uint64_t steal_cap = ipc_wait_recv(3ULL, 0ULL);

    /* Server blocks waiting on endpoint 0 via master cap slot 0 -> OK (1) */
    uint64_t wait_ok = ipc_wait_recv(0ULL, 0ULL);
    uint64_t srv_state_blocked = read_thread_state(0ULL);

    /* Scheduler starting from tid 0 must skip blocked tid 0 and pick ready tid 3! */
    uint64_t next_ready = schedule_next_ready(0ULL);

    /* Client B (tid 4) sends message 0x123456789ABCDEF0 via derived cap slot 2 -> OK (1) */
    uint64_t send_ok = ipc_send_sync(4ULL, 2ULL, 0x123456789ABCDEF0ULL);

    /* Server must now be READY (1), holding msg 0x123456789ABCDEF0 and UNFORGED badge 0xCAFE! */
    uint64_t srv_state_woken = read_thread_state(0ULL);
    uint64_t srv_msg = read_thread_msg(0ULL);
    uint64_t srv_badge = read_thread_badge(0ULL);

    printf("%" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 " %016" PRIx64 " %04" PRIx64 "\\n",
           d1, d2, hijack_recv, steal_cap, wait_ok, srv_state_blocked, next_ready, send_ok, srv_state_woken, srv_msg, srv_badge);
    return 0;
}
"""


class TestMicrokernelIpcSubsystem(unittest.TestCase):
    def _run_python_scenario(self, checked) -> str:
        m = load_python_module(checked)
        m.reset_all_mem()
        m.init_endpoint(0)
        m.spawn_thread(0, 1)
        m.spawn_thread(3, 2)
        m.spawn_thread(4, 3)

        m.mint_ep_cap(0, 0, 0, 3, 0)
        d1 = m.derive_ep_cap(0, 1, 3, 1, 0xCAFE)
        d2 = m.derive_ep_cap(1, 2, 4, 1, 0xBEEF)

        hijack_recv = m.ipc_wait_recv(3, 1)
        steal_cap = m.ipc_wait_recv(3, 0)
        wait_ok = m.ipc_wait_recv(0, 0)
        srv_state_blocked = m.read_thread_state(0)
        next_ready = m.schedule_next_ready(0)
        send_ok = m.ipc_send_sync(4, 2, 0x123456789ABCDEF0)

        srv_state_woken = m.read_thread_state(0)
        srv_msg = m.read_thread_msg(0)
        srv_badge = m.read_thread_badge(0)

        # Verify security invariants explicitly
        self.assertEqual((d1, d2), (1, 1))
        self.assertEqual(hijack_recv, 0)
        self.assertEqual(steal_cap, 0)
        self.assertEqual(wait_ok, 1)
        self.assertEqual(srv_state_blocked, 2)  # THREAD_BLOCKED_RECV
        self.assertEqual(next_ready, 3)         # Skipped blocked thread 0!
        self.assertEqual(send_ok, 1)
        self.assertEqual(srv_state_woken, 1)    # THREAD_READY
        self.assertEqual(srv_msg, 0x123456789ABCDEF0)
        self.assertEqual(srv_badge, 0xCAFE)     # Forged 0xBEEF rejected; 0xCAFE preserved!

        return (
            f"{d1} {d2} {hijack_recv} {steal_cap} {wait_ok} {srv_state_blocked} "
            f"{next_ready} {send_ok} {srv_state_woken} {srv_msg:016x} {srv_badge:04x}"
        )

    @unittest.skipIf(GCC_BIN is None or RUSTC_BIN is None, "gcc or rustc missing")
    def test_three_way_ipc_scenario_python_vs_c_vs_nostd_rust(self) -> None:
        src = IPC_ZS_PATH.read_text(encoding="utf-8")
        checked = analyze(parse(src))

        py_out = self._run_python_scenario(checked)

        with tempfile.TemporaryDirectory() as tmpdir:
            tmp = Path(tmpdir)

            # 1. Freestanding C11 via GCC
            c_src = emit_c(checked) + "\n#include <stdio.h>\n#include <inttypes.h>\n" + C_IPC_SCENARIO_MAIN
            c_path = tmp / "ipc_c.c"
            c_exe = tmp / "ipc_c.exe"
            c_path.write_text(c_src, encoding="utf-8")
            p_c = subprocess.run(
                [GCC_BIN, "-std=c11", "-Wall", "-Wextra", "-Werror", "-pedantic", "-O2", str(c_path), "-o", str(c_exe)],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(p_c.returncode, 0, p_c.stderr)
            c_out = subprocess.run([str(c_exe)], capture_output=True, text=True, check=True).stdout.strip()

            # 2. Bare-metal `#![no_std]` Rust `.o` linked across C FFI
            rs_src = emit_rust(checked, include_no_std_attr=True, extern_c_abi=True)
            rs_path = tmp / "ipc_rs.rs"
            rs_obj = tmp / "ipc_rs.o"
            rs_driver = tmp / "driver.c"
            rs_exe = tmp / "ipc_rs.exe"
            rs_path.write_text(rs_src, encoding="utf-8")
            extern_header = """
            #include <stdint.h>
            #include <stdio.h>
            #include <inttypes.h>
            extern void init_endpoint(uint64_t);
            extern void spawn_thread(uint64_t, uint64_t);
            extern void mint_ep_cap(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
            extern uint64_t derive_ep_cap(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
            extern uint64_t ipc_wait_recv(uint64_t, uint64_t);
            extern uint64_t ipc_send_sync(uint64_t, uint64_t, uint64_t);
            extern uint64_t read_thread_state(uint64_t);
            extern uint64_t read_thread_msg(uint64_t);
            extern uint64_t read_thread_badge(uint64_t);
            extern uint64_t schedule_next_ready(uint64_t);
            """
            rs_driver.write_text(extern_header + C_IPC_SCENARIO_MAIN, encoding="utf-8")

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
                    str(rs_path),
                    "-o",
                    str(rs_obj),
                ],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(p_rs.returncode, 0, p_rs.stderr)
            p_link = subprocess.run(
                [GCC_BIN, "-std=c11", "-O2", str(rs_driver), str(rs_obj), "-o", str(rs_exe)],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(p_link.returncode, 0, p_link.stderr)
            rs_out = subprocess.run([str(rs_exe)], capture_output=True, text=True, check=True).stdout.strip()

        self.assertEqual(py_out, c_out)
        self.assertEqual(py_out, rs_out)

    def test_exhaustive_512_bit_hardware_fault_containment_on_ipc(self) -> None:
        """Exhaustively flips every single bit across an active endpoint capability (256 bits)
        and an active endpoint kernel object (256 bits) = 512 hardware bit-flips, verifying
        100% deterministic `IPC_ERR_CORRUPT` (`0xDEAD`) containment!
        """
        # Wrapper snippet setting up ready sender/receiver + waiting endpoint in one setup call
        wrapper = (
            IPC_ZS_PATH.read_text(encoding="utf-8")
            + """
fn setup_live_rendezvous(dummy: u64) {
    init_endpoint(0)
    spawn_thread(0, 1)
    spawn_thread(1, 2)
    mint_ep_cap(0, 0, 0, 2, 0)
    mint_ep_cap(1, 1, 0, 1, 0xABCD)
    let st = ipc_wait_recv(0, 0)
    must(st == IPC_OK)
}
"""
        )
        checked = analyze(parse(wrapper))

        # 1. All 256 bits of client SEND capability at slot 1 (words 4..7 of `ep_caps`)
        cap_faults = run_single_bit_fault_campaign(
            checked=checked,
            mem_name="ep_caps",
            setup_fn_name="setup_live_rendezvous",
            setup_args=(0,),
            check_fn_name="ipc_send_sync",
            check_args=(1, 1, 0x9999),
            expected_clean_result=1,
            error_sentinel=0xDEAD,
            word_Indices=(4, 5, 6, 7),
        )
        self.assertEqual(cap_faults.total_faults_injected, 256)
        self.assertEqual(cap_faults.detected_cleanly, 256)
        self.assertEqual(cap_faults.silent_corruption_escapes, 0)

        # 2. All 256 bits of kernel endpoint 0 (words 0..3 of `endpoints`)
        ep_faults = run_single_bit_fault_campaign(
            checked=checked,
            mem_name="endpoints",
            setup_fn_name="setup_live_rendezvous",
            setup_args=(0,),
            check_fn_name="ipc_send_sync",
            check_args=(1, 1, 0x9999),
            expected_clean_result=1,
            error_sentinel=0xDEAD,
            word_Indices=(0, 1, 2, 3),
        )
        self.assertEqual(ep_faults.total_faults_injected, 256)
        self.assertEqual(ep_faults.detected_cleanly, 256)
        self.assertEqual(ep_faults.silent_corruption_escapes, 0)


if __name__ == "__main__":
    unittest.main()
