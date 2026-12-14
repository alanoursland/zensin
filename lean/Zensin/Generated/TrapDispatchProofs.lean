/- Companion Lean 4 Proof Suite for `TrapDispatch`.
   Fill or refine tactic proofs below; `zsc audit` rejects `sorry` and unauthorized axioms. -/
import Zensin.Generated.TrapDispatch

namespace TrapDispatchProofs
open TrapDispatch

/-- Discharges [RETURN_POSTCOND] (22:9): Postcondition 'res <= a' at return -/
theorem sys_clamp_sub_ob_0_proof : sys_clamp_sub_ob_0_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [RETURN_POSTCOND] (24:9): Postcondition 'res <= a' at return -/
theorem sys_clamp_sub_ob_1_proof : sys_clamp_sub_ob_1_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_BOUNDS] (42:36): Index in bounds '0 < 4' for 'syscall_stats' -/
theorem dispatch_syscall_ob_0_proof : dispatch_syscall_ob_0_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_BOUNDS] (45:36): Index in bounds '1 < 4' for 'syscall_stats' -/
theorem dispatch_syscall_ob_1_proof : dispatch_syscall_ob_1_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_BOUNDS] (48:36): Index in bounds '2 < 4' for 'syscall_stats' -/
theorem dispatch_syscall_ob_2_proof : dispatch_syscall_ob_2_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_BOUNDS] (50:36): Index in bounds '3 < 4' for 'syscall_stats' -/
theorem dispatch_syscall_ob_3_proof : dispatch_syscall_ob_3_Prop := by
  intros
  first | bv_decide | simp_all

theorem verified_module : TrapDispatch.ProofSuite where
  sys_clamp_sub_ob_0_holds := sys_clamp_sub_ob_0_proof
  sys_clamp_sub_ob_1_holds := sys_clamp_sub_ob_1_proof
  dispatch_syscall_ob_0_holds := dispatch_syscall_ob_0_proof
  dispatch_syscall_ob_1_holds := dispatch_syscall_ob_1_proof
  dispatch_syscall_ob_2_holds := dispatch_syscall_ob_2_proof
  dispatch_syscall_ob_3_holds := dispatch_syscall_ob_3_proof

end TrapDispatchProofs
