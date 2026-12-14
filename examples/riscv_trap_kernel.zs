// RISC-V 64 Supervisor-Mode Boot & Trap-Handling Microkernel Core (`ext fn` Boundary)
// Demonstrates how Zensin wraps privileged hardware CSRs and MMIO (`ext fn`) in formal
// contracts (`Requires from Zs` -> `Hardware Axiom`), audited in 30 seconds via `zsc audit`
// and linkable directly against `baremetal/riscv64/entry.S`!

const SCAUSE_INTERRUPT_BIT: u64 = 0x8000000000000000
const SCAUSE_S_TIMER_IRQ: u64 = 0x8000000000000005
const SCAUSE_ECALL_UMODE: u64 = 8
const SCAUSE_INST_PAGE_FAULT: u64 = 12
const SCAUSE_LOAD_PAGE_FAULT: u64 = 13
const SCAUSE_STORE_PAGE_FAULT: u64 = 15

const SV39_SATP_MODE_SHIFT: u64 = 60
const SV39_MODE_8: u64 = 8

const TRAP_ACTION_RESUME: u64 = 1
const TRAP_ACTION_TIMER_TICK: u64 = 2
const TRAP_ACTION_KILL_TASK: u64 = 3
const TRAP_ACTION_UNHANDLED: u64 = 0xFF

// [0] = syscalls_handled, [1] = timer_irqs, [2] = page_faults, [3] = unknown_traps
mem kernel_counters[4]

pred ValidAscii7(b: u64) {
    b <= 127
}

pred AlignedTrapVec(addr: u64) {
    (addr != 0) && ((addr & 3) == 0)
}

pred EvenInstAddr(pc: u64) {
    (pc & 1) == 0
}

pred PageAligned4K(pa: u64) {
    (pa != 0) && ((pa & 0xFFF) == 0) && ((pa >> 56) == 0)
}

// ============================================================================
// Privileged Hardware / Assembly Trust Boundary (`ext fn`)
// Every contract below appears verbatim in `zsc audit`!
// ============================================================================
ext fn hw_uart_putc(byte: ValidAscii7)
ext fn hw_write_stvec(vec_addr: AlignedTrapVec)
ext fn hw_write_satp(satp_val: u64)
ext fn hw_sfence_vma()
ext fn hw_read_scause() -> (cause: u64)
ext fn hw_read_sepc() -> (epc: EvenInstAddr)
ext fn hw_write_sepc(next_epc: EvenInstAddr)

fn bump_stat(ptr: u64#) {
    @ptr = @ptr + 1
}

fn kernel_boot_init(trap_vec_addr: AlignedTrapVec, root_pt_pa: PageAligned4K) {
    // 1. Install 4-byte aligned supervisor trap vector (`stvec`, Direct mode = low 2 bits 0)
    hw_write_stvec(trap_vec_addr)

    // 2. Program Sv39 root page table into `satp` and flush TLB
    let ppn = root_pt_pa >> 12
    let satp = (SV39_MODE_8 << SV39_SATP_MODE_SHIFT) | ppn
    hw_write_satp(satp)
    hw_sfence_vma()

    // 3. Emit boot banner "ZS0\n" (90='Z', 83='S', 48='0', 10='\n') over NS16550A UART
    hw_uart_putc(90)
    hw_uart_putc(83)
    hw_uart_putc(48)
    hw_uart_putc(10)
}

fn kernel_trap_handler(a0: u64, a1: u64) -> (action: u64) {
    let cause = hw_read_scause()
    let epc: EvenInstAddr = hw_read_sepc()

    if cause == SCAUSE_ECALL_UMODE {
        // Advance `sepc` past 4-byte `ecall` instruction.
        // Because `epc` satisfies `(epc & 1) == 0` (from `hw_read_sepc` postcondition!)
        // and `(4 & 1) == 0`, `next_epc` automatically satisfies `EvenInstAddr`!
        let next_epc = epc + 4
        hw_write_sepc(next_epc)
        bump_stat(#kernel_counters[0])
        // Echo '.' (46) for audited syscall trace if a0 == 1
        if a0 == 1 {
            hw_uart_putc(46)
        }
        let unused_a1 = a1
        return TRAP_ACTION_RESUME
    }

    if cause == SCAUSE_S_TIMER_IRQ {
        // Asynchronous timer interrupt: resume at interrupted `epc` unchanged
        bump_stat(#kernel_counters[1])
        return TRAP_ACTION_TIMER_TICK
    }

    if (cause == SCAUSE_INST_PAGE_FAULT) || (cause == SCAUSE_LOAD_PAGE_FAULT) || (cause == SCAUSE_STORE_PAGE_FAULT) {
        bump_stat(#kernel_counters[2])
        // Emit '!' (33) on contained user page fault
        hw_uart_putc(33)
        return TRAP_ACTION_KILL_TASK
    }

    bump_stat(#kernel_counters[3])
    hw_uart_putc(63)
    return TRAP_ACTION_UNHANDLED
}
