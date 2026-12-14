/- Companion Lean 4 Proof Suite for `TrapDispatch`.
   Verified by the Lean 4 kernel (`lake build`) and `#print axioms` gate in `zsc audit`. -/
import Std.Tactic.BVDecide
import Zensin.Tactics
import Zensin.Generated.TrapDispatch

namespace TrapDispatchProofs
open TrapDispatch
open Zensin.Tactics

/-- Discharges [RETURN_POSTCOND] (22:9): Postcondition 'res <= a' at return -/
theorem sys_clamp_sub_ob_0_proof : sys_clamp_sub_ob_0_Prop := by
  zs_discharge

/-- Discharges [RETURN_POSTCOND] (24:9): Postcondition 'res <= a' at return -/
theorem sys_clamp_sub_ob_1_proof : sys_clamp_sub_ob_1_Prop := by
  zs_discharge

/-- Discharges [UB_BOUNDS] (42:36): Index in bounds '0 < 4' for 'syscall_stats' -/
theorem dispatch_syscall_ob_0_proof : dispatch_syscall_ob_0_Prop := by
  zs_discharge

/-- Discharges [UB_BOUNDS] (45:36): Index in bounds '1 < 4' for 'syscall_stats' -/
theorem dispatch_syscall_ob_1_proof : dispatch_syscall_ob_1_Prop := by
  zs_discharge

/-- Discharges [UB_BOUNDS] (48:36): Index in bounds '2 < 4' for 'syscall_stats' -/
theorem dispatch_syscall_ob_2_proof : dispatch_syscall_ob_2_Prop := by
  zs_discharge

/-- Discharges [UB_BOUNDS] (50:36): Index in bounds '3 < 4' for 'syscall_stats' -/
theorem dispatch_syscall_ob_3_proof : dispatch_syscall_ob_3_Prop := by
  zs_discharge

theorem verified_module : TrapDispatch.ProofSuite where
  sys_clamp_sub_ob_0_holds := sys_clamp_sub_ob_0_proof
  sys_clamp_sub_ob_1_holds := sys_clamp_sub_ob_1_proof
  dispatch_syscall_ob_0_holds := dispatch_syscall_ob_0_proof
  dispatch_syscall_ob_1_holds := dispatch_syscall_ob_1_proof
  dispatch_syscall_ob_2_holds := dispatch_syscall_ob_2_proof
  dispatch_syscall_ob_3_holds := dispatch_syscall_ob_3_proof

end TrapDispatchProofs
