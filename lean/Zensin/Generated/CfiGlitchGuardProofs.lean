/- Companion Lean 4 Proof Suite for `CfiGlitchGuard`.
   Verified by the Lean 4 kernel (`lake build`) and `#print axioms` gate in `zsc audit`. -/
import Std.Tactic.BVDecide
import Zensin.Tactics
import Zensin.Generated.CfiGlitchGuard

namespace CfiGlitchGuardProofs
open CfiGlitchGuard
open Zensin.Tactics

/-- Discharges [UB_SHIFT] (62:49): Shift amount < 64 in 'rights_err << 32' -/
theorem authorize_privileged_op_ob_0_proof : authorize_privileged_op_ob_0_Prop := by
  zs_discharge

/-- Discharges [UB_SHIFT] (69:47): Shift amount < 64 in 'epoch_err << 40' -/
theorem authorize_privileged_op_ob_1_proof : authorize_privileged_op_ob_1_Prop := by
  zs_discharge

/-- Discharges [UB_BOUNDS] (76:28): Index in bounds '0 < 1' for 'glitch_trap_counter' -/
theorem authorize_privileged_op_ob_2_proof : authorize_privileged_op_ob_2_Prop := by
  zs_discharge

/-- Discharges [UB_BOUNDS] (76:53): Index in bounds '0 < 1' for 'glitch_trap_counter' -/
theorem authorize_privileged_op_ob_3_proof : authorize_privileged_op_ob_3_Prop := by
  zs_discharge

/-- Discharges [INTERNAL_MUST] (80:5): Assertion 'must(caller_dom == target_dom)' -/
theorem authorize_privileged_op_ob_4_proof : authorize_privileged_op_ob_4_Prop := by
  zs_discharge

/-- Discharges [INTERNAL_MUST] (81:5): Assertion 'must(req_rights & ~held_rights == 0)' -/
theorem authorize_privileged_op_ob_5_proof : authorize_privileged_op_ob_5_Prop := by
  zs_discharge

/-- Discharges [INTERNAL_MUST] (82:5): Assertion 'must(cap_epoch == active_epoch)' -/
theorem authorize_privileged_op_ob_6_proof : authorize_privileged_op_ob_6_Prop := by
  zs_discharge

/-- Discharges [UB_SHIFT] (102:55): Shift amount < 64 in 'rights_err << 32' -/
theorem authorize_under_triple_branch_skip_glitch_ob_0_proof : authorize_under_triple_branch_skip_glitch_ob_0_Prop := by
  zs_discharge

/-- Discharges [UB_SHIFT] (105:58): Shift amount < 64 in 'epoch_err << 40' -/
theorem authorize_under_triple_branch_skip_glitch_ob_1_proof : authorize_under_triple_branch_skip_glitch_ob_1_Prop := by
  zs_discharge

/-- Discharges [UB_BOUNDS] (108:28): Index in bounds '0 < 1' for 'glitch_trap_counter' -/
theorem authorize_under_triple_branch_skip_glitch_ob_2_proof : authorize_under_triple_branch_skip_glitch_ob_2_Prop := by
  zs_discharge

/-- Discharges [UB_BOUNDS] (108:53): Index in bounds '0 < 1' for 'glitch_trap_counter' -/
theorem authorize_under_triple_branch_skip_glitch_ob_3_proof : authorize_under_triple_branch_skip_glitch_ob_3_Prop := by
  zs_discharge

/-- Discharges [INTERNAL_MUST] (113:5): Assertion 'must(caller_dom == target_dom)' -/
theorem authorize_under_triple_branch_skip_glitch_ob_4_proof : authorize_under_triple_branch_skip_glitch_ob_4_Prop := by
  zs_discharge

/-- Discharges [INTERNAL_MUST] (114:5): Assertion 'must(req_rights & ~held_rights == 0)' -/
theorem authorize_under_triple_branch_skip_glitch_ob_5_proof : authorize_under_triple_branch_skip_glitch_ob_5_Prop := by
  zs_discharge

/-- Discharges [INTERNAL_MUST] (115:5): Assertion 'must(cap_epoch == active_epoch)' -/
theorem authorize_under_triple_branch_skip_glitch_ob_6_proof : authorize_under_triple_branch_skip_glitch_ob_6_Prop := by
  zs_discharge

theorem verified_module : CfiGlitchGuard.ProofSuite where
  authorize_privileged_op_ob_0_holds := authorize_privileged_op_ob_0_proof
  authorize_privileged_op_ob_1_holds := authorize_privileged_op_ob_1_proof
  authorize_privileged_op_ob_2_holds := authorize_privileged_op_ob_2_proof
  authorize_privileged_op_ob_3_holds := authorize_privileged_op_ob_3_proof
  authorize_privileged_op_ob_4_holds := authorize_privileged_op_ob_4_proof
  authorize_privileged_op_ob_5_holds := authorize_privileged_op_ob_5_proof
  authorize_privileged_op_ob_6_holds := authorize_privileged_op_ob_6_proof
  authorize_under_triple_branch_skip_glitch_ob_0_holds := authorize_under_triple_branch_skip_glitch_ob_0_proof
  authorize_under_triple_branch_skip_glitch_ob_1_holds := authorize_under_triple_branch_skip_glitch_ob_1_proof
  authorize_under_triple_branch_skip_glitch_ob_2_holds := authorize_under_triple_branch_skip_glitch_ob_2_proof
  authorize_under_triple_branch_skip_glitch_ob_3_holds := authorize_under_triple_branch_skip_glitch_ob_3_proof
  authorize_under_triple_branch_skip_glitch_ob_4_holds := authorize_under_triple_branch_skip_glitch_ob_4_proof
  authorize_under_triple_branch_skip_glitch_ob_5_holds := authorize_under_triple_branch_skip_glitch_ob_5_proof
  authorize_under_triple_branch_skip_glitch_ob_6_holds := authorize_under_triple_branch_skip_glitch_ob_6_proof


end CfiGlitchGuardProofs
