/* QEMU virt, one hart, -bios none. Reserve allocator frame zero for reset. */
.option norelax
.section .text.reset, "ax"
.global _start
_start:
    la      t0, fatal
    csrw    mtvec, t0
    csrw    mie, zero
    csrw    satp, zero
    li      t0, -1
    csrw    pmpaddr0, t0
    li      t0, 15                  /* TOR, RWX. Sv39 restricts U-mode. */
    csrw    pmpcfg0, t0
    li      t0, 0xb100              /* U ecall and instruction/load/store page faults */
    csrw    medeleg, t0
    li      t0, 0x800               /* MPP = supervisor */
    csrw    mstatus, t0
    la      t0, supervisor_start
    csrw    mepc, t0
    mret

.section .text.boot, "ax"
supervisor_start:
    csrw    sscratch, zero
    la      sp, __stack_top
    la      t0, __bss_start
    la      t1, __bss_end
1:  bgeu    t0, t1, 2f
    sd      zero, 0(t0)
    addi    t0, t0, 8
    j       1b
2:  call    boot
.balign 4
fatal:
    li      t0, 0x100000
    li      t1, 0x13333
    sw      t1, 0(t0)
3:  wfi
    j       3b

/* x2 is exchanged through sscratch. All other integer registers use their
 * architectural index in the supervisor-owned frame, including gp and tp. */
.macro regs op
    \op ra, 8(sp)
    .irp n,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31
        \op x\n, (8 * \n)(sp)
    .endr
.endm

.balign 4
.global s_trap_entry
s_trap_entry:
    csrrw   sp, sscratch, sp
    beqz    sp, fatal              /* nested supervisor fault */
    regs    sd
    csrrw   t0, sscratch, zero
    sd      t0, 16(sp)
    mv      a0, sp
    la      sp, __stack_top
    call    handle_trap
    j       fatal

.global enter_user
enter_user:
    mv      sp, a0
    csrw    sstatus, zero          /* SPP=U, no SUM, no interrupts */
    csrw    sscratch, sp
    regs    ld
    ld      sp, 16(sp)
    sret

.global hw_uart_putc
hw_uart_putc:
    li      t0, 0x10000000
1:  lbu     t1, 5(t0)
    andi    t1, t1, 32
    beqz    t1, 1b
    sb      a0, 0(t0)
    ret

.macro csr_hook name, op
.global hw_\name
hw_\name:
    \op
    ret
.endm
csr_hook write_stvec, "csrw stvec, a0"
csr_hook write_satp,  "csrw satp, a0"
csr_hook write_sepc,  "csrw sepc, a0"
csr_hook read_scause, "csrr a0, scause"
csr_hook read_sepc,   "csrr a0, sepc"
csr_hook sfence_vma,  "sfence.vma zero, zero"
