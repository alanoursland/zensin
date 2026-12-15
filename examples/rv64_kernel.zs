// RV64 image composition. Only the kernel chooses the caller and memory capability.
import microkernel_boot
import secded_ecc

// Keep the actual packed badge and rights in SECDED storage between sends.
// The tagged endpoint table retains owner, endpoint and the original tag.
fn seal_send_cap(slot: ValidCapSlot) -> u64 {
    let word = slot * CAP_STRIDE + 2
    let packed = ep_caps[word]
    if (packed > MAX_DATA57) || ((packed & RIGHT_SEND) == 0) {
        return STATUS_DENIED
    }
    vault_store_cap(slot, packed)
    ep_caps[word] = 0
    return STATUS_OK
}

// Single-hart synchronous traps run with interrupts disabled. Decode only for
// the duration of the existing authenticated dispatch, including denied sends.
fn dispatch_sealed_ipc(
    caller: ValidTid, mem_slot: ValidSlot, addr: u64,
    slot: ValidCapSlot, payload: u64
) -> u64 {
    let word = slot * CAP_STRIDE + 2
    if ep_caps[word] != 0 {
        return STATUS_DENIED
    }
    let ecc = vault_read_and_heal(slot, #ep_caps[word])
    if ecc == ECC_FAULT_2BIT {
        return STATUS_CORRUPT_FAULT
    }
    let result = dispatch_verified_syscall_ipc(caller, mem_slot, addr, 1, slot, payload)
    ep_caps[word] = 0
    return result
}
