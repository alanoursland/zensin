#include "abi.h"

/* a0 = operation, a1 = endpoint capability, a2 = payload.
 * SEND returns a status. A blocked RECV resumes with (payload, badge). */
.option norelax
.section .user.a, "ax"
.global user_a, probe_a
user_a:
    li      s0, REQUEST
    sd      s0, -8(sp)
    li      a0, SEND
    li      a1, B_SEND             /* valid capability, wrong owner */
    li      a2, 0xdead
    ecall
    bnez    a0, 1f
    li      a0, SEND
    li      a1, A_SEND
    ld      a2, -8(sp)
    ecall
    li      t0, 1
    bne     a0, t0, 1f
    li      a0, RECV
    li      a1, A_RECV
    ecall
    ld      t0, -8(sp)
    bne     s0, t0, 1f
    addi    t0, t0, 1
    bne     a0, t0, 1f
    li      t0, BADGE_B
    bne     a1, t0, 1f
    sd      a0, -16(sp)
    li      t0, B_DATA
probe_a:
    ld      t1, 0(t0)              /* must fault on B's private page */
1:  li      a0, -1
    ecall
    j       1b

.section .user.b, "ax"
.global user_b, probe_b
user_b:
    li      a0, RECV
    li      a1, B_RECV
    ecall
    li      t0, REQUEST
    bne     a0, t0, 1f
    li      t0, BADGE_A
    bne     a1, t0, 1f
    sd      a0, -8(sp)
    addi    a2, a0, 1
    li      a0, SEND
    li      a1, B_SEND
    ecall
    li      t0, 1
    bne     a0, t0, 1f
    li      t0, A_DATA
probe_b:
    ld      t1, 0(t0)              /* must fault on A's private page */
1:  li      a0, -1
    ecall
    j       1b
