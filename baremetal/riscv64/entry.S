/* Minimal RISC-V 64 Supervisor Bare-Metal Entry & CSR/UART Stubs for Zensin (`Zs-0`)
 * Target: QEMU `qemu-system-riscv64 -machine virt -bios default -nographic -kernel kernel.elf`
 * Bridges physical RISC-V CSRs & NS16550A UART (`0x10000000`) to `examples/riscv_trap_kernel.zs`.
 */

.section .text.boot
.global _start
_start:
    /* Set up 16KB initial supervisor boot stack */
    la      sp, __stack_top

    /* Zero .bss so Zensin `mem` regions start deterministically at 0 */
    la      t0, __bss_start
    la      t1, __bss_end
1:
    bgeu    t0, t1, 2f
    sd      zero, 0(t0)
    addi    t0, t0, 8
    j       1b
2:
    /* Call Zensin `kernel_boot_init(s_trap_entry, __root_page_table)` */
    la      a0, s_trap_entry
    la      a1, __root_page_table
    call    kernel_boot_init

3:
    wfi
    j       3b

/* 4-byte aligned Supervisor Trap Entry (`stvec` Direct Mode -> low 2 bits == 0) */
.balign 4
.global s_trap_entry
s_trap_entry:
    addi    sp, sp, -128
    sd      ra,  0(sp)
    sd      t0,  8(sp)
    sd      t1, 16(sp)
    sd      t2, 24(sp)
    sd      a0, 32(sp)
    sd      a1, 40(sp)
    sd      a2, 48(sp)
    sd      a3, 56(sp)
    sd      a4, 64(sp)
    sd      a5, 72(sp)
    sd      a6, 80(sp)
    sd      a7, 88(sp)

    call    kernel_trap_handler

    ld      ra,  0(sp)
    ld      t0,  8(sp)
    ld      t1, 16(sp)
    ld      t2, 24(sp)
    ld      a0, 32(sp)
    ld      a1, 40(sp)
    ld      a2, 48(sp)
    ld      a3, 56(sp)
    ld      a4, 64(sp)
    ld      a5, 72(sp)
    ld      a6, 80(sp)
    ld      a7, 88(sp)
    addi    sp, sp, 128
    sret

/* =========================================================================
 * `ext fn` Hardware Hooks Audited by `zsc audit examples/riscv_trap_kernel.zs`
 * ========================================================================= */

.global hw_uart_putc
hw_uart_putc:
    li      t0, 0x10000000      /* QEMU `virt` NS16550A THR register */
    sb      a0, 0(t0)
    ret

.global hw_write_stvec
hw_write_stvec:
    csrw    stvec, a0
    ret

.global hw_write_satp
hw_write_satp:
    csrw    satp, a0
    ret

.global hw_sfence_vma
hw_sfence_vma:
    sfence.vma zero, zero
    ret

.global hw_read_scause
hw_read_scause:
    csrr    a0, scause
    ret

.global hw_read_sepc
hw_read_sepc:
    csrr    a0, sepc
    ret

.global hw_write_sepc
hw_write_sepc:
    csrw    sepc, a0
    ret
