// Composed Multi-File RISC-V Microkernel Integration Module (`import`)
// Unifies all 5 verified Zensin kernel subsystems into one cohesive program
// without copy-pasting any `const`, `mem`, `pred`, `ext fn`, or `fn` definitions:
//   1. `frame_allocator`   — Physical 4 KiB page-frame bitmap allocator
//   2. `capability_vault`  — 1-bit SEU-detecting memory capability table
//   3. `sv39_mmu_grown`    — RISC-V SV39 `satp` / PTE bitfields & ASID table
//   4. `microkernel_ipc`   — seL4-style badged synchronous IPC & TCB scheduler
//   5. `riscv_trap_kernel` — Supervisor-mode `ext fn` CSR/UART hardware boundary

import frame_allocator
import capability_vault
import sv39_mmu_grown
import microkernel_ipc
import riscv_trap_kernel

const PAGE_SIZE_4K: u64 = 0x1000
const BOOT_ERR_OOM: u64 = 0

fn boot_partition_domain(
    pt_frame_idx: ValidFrameIndex,
    mem_frame_idx: ValidFrameIndex,
    asid_slot: AsidTable_Row,
    trap_vec: AlignedTrapVec,
    cap_slot: ValidSlot,
    perms: ValidPerms,
    tid: ValidTid,
    domain_id: NonZeroDomain
) -> (satp_out: u64)
where (pt_frame_idx != mem_frame_idx) {
    let root_pt_pa = alloc_specific_frame(pt_frame_idx)
    if (root_pt_pa == ALLOC_OOM) || ((root_pt_pa >> 56) != 0) {
        return BOOT_ERR_OOM
    }

    let mem_pa = alloc_specific_frame(mem_frame_idx)
    if (mem_pa == ALLOC_OOM) || (mem_pa > (0xFFFFFFFFFFFFFFFF - PAGE_SIZE_4K)) {
        // Transactional rollback: release `root_pt_pa` if second frame allocation fails
        let rolled_back = free_frame(root_pt_pa)
        let unused_rb = rolled_back
        return BOOT_ERR_OOM
    }

    let satp_val = register_address_space(asid_slot, root_pt_pa)
    kernel_boot_init(trap_vec, root_pt_pa)
    mint_root_cap(cap_slot, mem_pa, PAGE_SIZE_4K, perms)
    spawn_thread(tid, domain_id)
    return satp_val
}

fn establish_badged_ipc_channel(
    ep: ValidEp,
    recv_tid: ValidTid,
    send_tid: ValidTid,
    recv_cslot: ValidCapSlot,
    send_cslot: ValidCapSlot,
    badge: ValidBadge32
)
where (
    recv_tid != send_tid,
    recv_cslot != send_cslot
) {
    init_endpoint(ep)
    mint_ep_cap(recv_cslot, recv_tid, ep, RIGHT_RECV, 0)
    mint_ep_cap(send_cslot, send_tid, ep, RIGHT_SEND, badge)
}

fn dispatch_verified_syscall_ipc(
    caller_tid: ValidTid,
    cap_slot: ValidSlot,
    req_addr: u64,
    req_perms: ValidPerms,
    send_cslot: ValidCapSlot,
    payload: u64
) -> (status: u64)
where (req_perms != 0) {
    let trap_action = kernel_trap_handler(1, payload)
    if trap_action != TRAP_ACTION_RESUME {
        return STATUS_DENIED
    }

    let cap_status = check_cap_access(cap_slot, req_addr, 8, req_perms)
    if cap_status != STATUS_OK {
        return cap_status
    }

    return ipc_send_sync(caller_tid, send_cslot, payload)
}
