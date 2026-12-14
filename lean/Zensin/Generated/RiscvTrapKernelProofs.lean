/- Companion Lean 4 Proof Suite for `RiscvTrapKernel`.
   Fill or refine tactic proofs below; `zsc audit` rejects `sorry` and unauthorized axioms. -/
import Zensin.Generated.RiscvTrapKernel

namespace RiscvTrapKernelProofs
open RiscvTrapKernel

/-- Discharges [CALL_PRECOND] (58:19): Precondition 'AlignedTrapVec(vec_addr)' for call to 'hw_write_stvec' -/
theorem kernel_boot_init_ob_0_proof : kernel_boot_init_ob_0_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_SHIFT] (61:26): Shift amount < 64 in 'root_pt_pa >> 12' -/
theorem kernel_boot_init_ob_1_proof : kernel_boot_init_ob_1_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_SHIFT] (62:29): Shift amount < 64 in 'SV39_MODE_8 << SV39_SATP_MODE_SHIFT' -/
theorem kernel_boot_init_ob_2_proof : kernel_boot_init_ob_2_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [CALL_PRECOND] (67:17): Precondition 'ValidAscii7(byte)' for call to 'hw_uart_putc' -/
theorem kernel_boot_init_ob_3_proof : kernel_boot_init_ob_3_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [CALL_PRECOND] (68:17): Precondition 'ValidAscii7(byte)' for call to 'hw_uart_putc' -/
theorem kernel_boot_init_ob_4_proof : kernel_boot_init_ob_4_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [CALL_PRECOND] (69:17): Precondition 'ValidAscii7(byte)' for call to 'hw_uart_putc' -/
theorem kernel_boot_init_ob_5_proof : kernel_boot_init_ob_5_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [CALL_PRECOND] (70:17): Precondition 'ValidAscii7(byte)' for call to 'hw_uart_putc' -/
theorem kernel_boot_init_ob_6_proof : kernel_boot_init_ob_6_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [INTERNAL_MUST] (75:5): Type predicate on 'let epc: EvenInstAddr' -/
theorem kernel_trap_handler_ob_0_proof : kernel_trap_handler_ob_0_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [CALL_PRECOND] (82:22): Precondition 'EvenInstAddr(next_epc)' for call to 'hw_write_sepc' -/
theorem kernel_trap_handler_ob_1_proof : kernel_trap_handler_ob_1_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_BOUNDS] (83:35): Index in bounds '0 < 4' for 'kernel_counters' -/
theorem kernel_trap_handler_ob_2_proof : kernel_trap_handler_ob_2_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [CALL_PRECOND] (86:25): Precondition 'ValidAscii7(byte)' for call to 'hw_uart_putc' -/
theorem kernel_trap_handler_ob_3_proof : kernel_trap_handler_ob_3_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_BOUNDS] (94:35): Index in bounds '1 < 4' for 'kernel_counters' -/
theorem kernel_trap_handler_ob_4_proof : kernel_trap_handler_ob_4_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_BOUNDS] (99:35): Index in bounds '2 < 4' for 'kernel_counters' -/
theorem kernel_trap_handler_ob_5_proof : kernel_trap_handler_ob_5_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [CALL_PRECOND] (101:21): Precondition 'ValidAscii7(byte)' for call to 'hw_uart_putc' -/
theorem kernel_trap_handler_ob_6_proof : kernel_trap_handler_ob_6_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_BOUNDS] (105:31): Index in bounds '3 < 4' for 'kernel_counters' -/
theorem kernel_trap_handler_ob_7_proof : kernel_trap_handler_ob_7_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [CALL_PRECOND] (106:17): Precondition 'ValidAscii7(byte)' for call to 'hw_uart_putc' -/
theorem kernel_trap_handler_ob_8_proof : kernel_trap_handler_ob_8_Prop := by
  intros
  first | bv_decide | simp_all

theorem verified_module : RiscvTrapKernel.ProofSuite where
  kernel_boot_init_ob_0_holds := kernel_boot_init_ob_0_proof
  kernel_boot_init_ob_1_holds := kernel_boot_init_ob_1_proof
  kernel_boot_init_ob_2_holds := kernel_boot_init_ob_2_proof
  kernel_boot_init_ob_3_holds := kernel_boot_init_ob_3_proof
  kernel_boot_init_ob_4_holds := kernel_boot_init_ob_4_proof
  kernel_boot_init_ob_5_holds := kernel_boot_init_ob_5_proof
  kernel_boot_init_ob_6_holds := kernel_boot_init_ob_6_proof
  kernel_trap_handler_ob_0_holds := kernel_trap_handler_ob_0_proof
  kernel_trap_handler_ob_1_holds := kernel_trap_handler_ob_1_proof
  kernel_trap_handler_ob_2_holds := kernel_trap_handler_ob_2_proof
  kernel_trap_handler_ob_3_holds := kernel_trap_handler_ob_3_proof
  kernel_trap_handler_ob_4_holds := kernel_trap_handler_ob_4_proof
  kernel_trap_handler_ob_5_holds := kernel_trap_handler_ob_5_proof
  kernel_trap_handler_ob_6_holds := kernel_trap_handler_ob_6_proof
  kernel_trap_handler_ob_7_holds := kernel_trap_handler_ob_7_proof
  kernel_trap_handler_ob_8_holds := kernel_trap_handler_ob_8_proof

end RiscvTrapKernelProofs
