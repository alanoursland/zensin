/- Companion Lean 4 Proof Suite for `SecdedEcc`.
   Verified by the Lean 4 kernel (`lake build`) and `#print axioms` gate in `zsc audit`. -/
import Std.Tactic.BVDecide
import Zensin.Tactics
import Zensin.Generated.SecdedEcc

namespace SecdedEccProofs
open SecdedEcc
open Zensin.Tactics

/-- Discharges [UB_SHIFT] (37:21): Shift amount < 64 in 'x >> 32' -/
theorem parity64_ob_0_proof : parity64_ob_0_Prop := by
  zs_discharge

/-- Discharges [UB_SHIFT] (38:23): Shift amount < 64 in 't0 >> 16' -/
theorem parity64_ob_1_proof : parity64_ob_1_Prop := by
  zs_discharge

/-- Discharges [UB_SHIFT] (39:23): Shift amount < 64 in 't1 >> 8' -/
theorem parity64_ob_2_proof : parity64_ob_2_Prop := by
  zs_discharge

/-- Discharges [UB_SHIFT] (40:23): Shift amount < 64 in 't2 >> 4' -/
theorem parity64_ob_3_proof : parity64_ob_3_Prop := by
  zs_discharge

/-- Discharges [UB_SHIFT] (41:23): Shift amount < 64 in 't3 >> 2' -/
theorem parity64_ob_4_proof : parity64_ob_4_Prop := by
  zs_discharge

/-- Discharges [UB_SHIFT] (42:23): Shift amount < 64 in 't4 >> 1' -/
theorem parity64_ob_5_proof : parity64_ob_5_Prop := by
  zs_discharge

/-- Discharges [RETURN_POSTCOND] (43:5): Postcondition 'p <= 1' at return -/
theorem parity64_ob_6_proof : parity64_ob_6_Prop := by
  zs_discharge

/-- Discharges [UB_SHIFT] (49:40): Shift amount < 64 in 'parity64(cw & SYN_MASK_1) << 1' -/
theorem secded_syndrome_ob_0_proof : secded_syndrome_ob_0_Prop := by
  zs_discharge

/-- Discharges [UB_SHIFT] (50:40): Shift amount < 64 in 'parity64(cw & SYN_MASK_2) << 2' -/
theorem secded_syndrome_ob_1_proof : secded_syndrome_ob_1_Prop := by
  zs_discharge

/-- Discharges [UB_SHIFT] (51:40): Shift amount < 64 in 'parity64(cw & SYN_MASK_3) << 3' -/
theorem secded_syndrome_ob_2_proof : secded_syndrome_ob_2_Prop := by
  zs_discharge

/-- Discharges [UB_SHIFT] (52:40): Shift amount < 64 in 'parity64(cw & SYN_MASK_4) << 4' -/
theorem secded_syndrome_ob_3_proof : secded_syndrome_ob_3_Prop := by
  zs_discharge

/-- Discharges [UB_SHIFT] (53:40): Shift amount < 64 in 'parity64(cw & SYN_MASK_5) << 5' -/
theorem secded_syndrome_ob_4_proof : secded_syndrome_ob_4_Prop := by
  zs_discharge

/-- Discharges [RETURN_POSTCOND] (55:5): Postcondition 'syn < 64' at return -/
theorem secded_syndrome_ob_5_proof : secded_syndrome_ob_5_Prop := by
  zs_discharge

/-- Discharges [UB_SHIFT] (59:24): Shift amount < 64 in '(d & 0x1) << 3' -/
theorem scatter_57_to_64_ob_0_proof : scatter_57_to_64_ob_0_Prop := by
  zs_discharge

/-- Discharges [UB_SHIFT] (60:24): Shift amount < 64 in '(d & 0xE) << 4' -/
theorem scatter_57_to_64_ob_1_proof : scatter_57_to_64_ob_1_Prop := by
  zs_discharge

/-- Discharges [UB_SHIFT] (61:26): Shift amount < 64 in '(d & 0x7F0) << 5' -/
theorem scatter_57_to_64_ob_2_proof : scatter_57_to_64_ob_2_Prop := by
  zs_discharge

/-- Discharges [UB_SHIFT] (62:30): Shift amount < 64 in '(d & 0x3FFF800) << 6' -/
theorem scatter_57_to_64_ob_3_proof : scatter_57_to_64_ob_3_Prop := by
  zs_discharge

/-- Discharges [UB_SHIFT] (63:39): Shift amount < 64 in '(d & 0x01FFFFFFFC000000) << 7' -/
theorem scatter_57_to_64_ob_4_proof : scatter_57_to_64_ob_4_Prop := by
  zs_discharge

/-- Discharges [UB_SHIFT] (68:18): Shift amount < 64 in 'cw >> 3' -/
theorem gather_64_to_57_ob_0_proof : gather_64_to_57_ob_0_Prop := by
  zs_discharge

/-- Discharges [UB_SHIFT] (69:18): Shift amount < 64 in 'cw >> 4' -/
theorem gather_64_to_57_ob_1_proof : gather_64_to_57_ob_1_Prop := by
  zs_discharge

/-- Discharges [UB_SHIFT] (70:18): Shift amount < 64 in 'cw >> 5' -/
theorem gather_64_to_57_ob_2_proof : gather_64_to_57_ob_2_Prop := by
  zs_discharge

/-- Discharges [UB_SHIFT] (71:18): Shift amount < 64 in 'cw >> 6' -/
theorem gather_64_to_57_ob_3_proof : gather_64_to_57_ob_3_Prop := by
  zs_discharge

/-- Discharges [UB_SHIFT] (72:18): Shift amount < 64 in 'cw >> 7' -/
theorem gather_64_to_57_ob_4_proof : gather_64_to_57_ob_4_Prop := by
  zs_discharge

/-- Discharges [RETURN_POSTCOND] (74:5): Postcondition 'ValidData57(d)' at return -/
theorem gather_64_to_57_ob_5_proof : gather_64_to_57_ob_5_Prop := by
  zs_discharge

/-- Discharges [CALL_PRECOND] (78:32): Precondition 'ValidData57(d)' for call to 'scatter_57_to_64' -/
theorem secded_encode_ob_0_proof : secded_encode_ob_0_Prop := by
  zs_discharge

/-- Discharges [UB_SHIFT] (79:42): Shift amount < 64 in 'parity64(base & SYN_MASK_0) << 1' -/
theorem secded_encode_ob_1_proof : secded_encode_ob_1_Prop := by
  zs_discharge

/-- Discharges [UB_SHIFT] (80:42): Shift amount < 64 in 'parity64(base & SYN_MASK_1) << 2' -/
theorem secded_encode_ob_2_proof : secded_encode_ob_2_Prop := by
  zs_discharge

/-- Discharges [UB_SHIFT] (81:42): Shift amount < 64 in 'parity64(base & SYN_MASK_2) << 4' -/
theorem secded_encode_ob_3_proof : secded_encode_ob_3_Prop := by
  zs_discharge

/-- Discharges [UB_SHIFT] (82:42): Shift amount < 64 in 'parity64(base & SYN_MASK_3) << 8' -/
theorem secded_encode_ob_4_proof : secded_encode_ob_4_Prop := by
  zs_discharge

/-- Discharges [UB_SHIFT] (83:43): Shift amount < 64 in 'parity64(base & SYN_MASK_4) << 16' -/
theorem secded_encode_ob_5_proof : secded_encode_ob_5_Prop := by
  zs_discharge

/-- Discharges [UB_SHIFT] (84:43): Shift amount < 64 in 'parity64(base & SYN_MASK_5) << 32' -/
theorem secded_encode_ob_6_proof : secded_encode_ob_6_Prop := by
  zs_discharge

/-- Discharges [UB_BOUNDS] (92:14): Index in bounds 'slot < 16' for 'ecc_vault' -/
theorem vault_store_cap_ob_0_proof : vault_store_cap_ob_0_Prop := by
  zs_discharge

/-- Discharges [CALL_PRECOND] (92:36): Precondition 'ValidData57(payload)' for call to 'secded_encode' -/
theorem vault_store_cap_ob_1_proof : vault_store_cap_ob_1_Prop := by
  zs_discharge

/-- Discharges [UB_BOUNDS] (96:23): Index in bounds 'slot < 16' for 'ecc_vault' -/
theorem vault_read_and_heal_ob_0_proof : vault_read_and_heal_ob_0_Prop := by
  zs_discharge

/-- Discharges [UB_BOUNDS] (102:18): Index in bounds '0 < 3' for 'ecc_stats' -/
theorem vault_read_and_heal_ob_1_proof : vault_read_and_heal_ob_1_Prop := by
  zs_discharge

/-- Discharges [UB_BOUNDS] (102:33): Index in bounds '0 < 3' for 'ecc_stats' -/
theorem vault_read_and_heal_ob_2_proof : vault_read_and_heal_ob_2_Prop := by
  zs_discharge

/-- Discharges [INTERNAL_MUST] (109:9): Assertion 'must(syn < 64)' -/
theorem vault_read_and_heal_ob_3_proof : vault_read_and_heal_ob_3_Prop := by
  zs_discharge

/-- Discharges [UB_SHIFT] (110:33): Shift amount < 64 in '1 << syn' -/
theorem vault_read_and_heal_ob_4_proof : vault_read_and_heal_ob_4_Prop := by
  zs_discharge

/-- Discharges [UB_BOUNDS] (111:18): Index in bounds 'slot < 16' for 'ecc_vault' -/
theorem vault_read_and_heal_ob_5_proof : vault_read_and_heal_ob_5_Prop := by
  zs_discharge

/-- Discharges [UB_BOUNDS] (113:18): Index in bounds '1 < 3' for 'ecc_stats' -/
theorem vault_read_and_heal_ob_6_proof : vault_read_and_heal_ob_6_Prop := by
  zs_discharge

/-- Discharges [UB_BOUNDS] (113:33): Index in bounds '1 < 3' for 'ecc_stats' -/
theorem vault_read_and_heal_ob_7_proof : vault_read_and_heal_ob_7_Prop := by
  zs_discharge

/-- Discharges [UB_BOUNDS] (119:14): Index in bounds '2 < 3' for 'ecc_stats' -/
theorem vault_read_and_heal_ob_8_proof : vault_read_and_heal_ob_8_Prop := by
  zs_discharge

/-- Discharges [UB_BOUNDS] (119:29): Index in bounds '2 < 3' for 'ecc_stats' -/
theorem vault_read_and_heal_ob_9_proof : vault_read_and_heal_ob_9_Prop := by
  zs_discharge

theorem verified_module : SecdedEcc.ProofSuite where
  parity64_ob_0_holds := parity64_ob_0_proof
  parity64_ob_1_holds := parity64_ob_1_proof
  parity64_ob_2_holds := parity64_ob_2_proof
  parity64_ob_3_holds := parity64_ob_3_proof
  parity64_ob_4_holds := parity64_ob_4_proof
  parity64_ob_5_holds := parity64_ob_5_proof
  parity64_ob_6_holds := parity64_ob_6_proof
  secded_syndrome_ob_0_holds := secded_syndrome_ob_0_proof
  secded_syndrome_ob_1_holds := secded_syndrome_ob_1_proof
  secded_syndrome_ob_2_holds := secded_syndrome_ob_2_proof
  secded_syndrome_ob_3_holds := secded_syndrome_ob_3_proof
  secded_syndrome_ob_4_holds := secded_syndrome_ob_4_proof
  secded_syndrome_ob_5_holds := secded_syndrome_ob_5_proof
  scatter_57_to_64_ob_0_holds := scatter_57_to_64_ob_0_proof
  scatter_57_to_64_ob_1_holds := scatter_57_to_64_ob_1_proof
  scatter_57_to_64_ob_2_holds := scatter_57_to_64_ob_2_proof
  scatter_57_to_64_ob_3_holds := scatter_57_to_64_ob_3_proof
  scatter_57_to_64_ob_4_holds := scatter_57_to_64_ob_4_proof
  gather_64_to_57_ob_0_holds := gather_64_to_57_ob_0_proof
  gather_64_to_57_ob_1_holds := gather_64_to_57_ob_1_proof
  gather_64_to_57_ob_2_holds := gather_64_to_57_ob_2_proof
  gather_64_to_57_ob_3_holds := gather_64_to_57_ob_3_proof
  gather_64_to_57_ob_4_holds := gather_64_to_57_ob_4_proof
  gather_64_to_57_ob_5_holds := gather_64_to_57_ob_5_proof
  secded_encode_ob_0_holds := secded_encode_ob_0_proof
  secded_encode_ob_1_holds := secded_encode_ob_1_proof
  secded_encode_ob_2_holds := secded_encode_ob_2_proof
  secded_encode_ob_3_holds := secded_encode_ob_3_proof
  secded_encode_ob_4_holds := secded_encode_ob_4_proof
  secded_encode_ob_5_holds := secded_encode_ob_5_proof
  secded_encode_ob_6_holds := secded_encode_ob_6_proof
  vault_store_cap_ob_0_holds := vault_store_cap_ob_0_proof
  vault_store_cap_ob_1_holds := vault_store_cap_ob_1_proof
  vault_read_and_heal_ob_0_holds := vault_read_and_heal_ob_0_proof
  vault_read_and_heal_ob_1_holds := vault_read_and_heal_ob_1_proof
  vault_read_and_heal_ob_2_holds := vault_read_and_heal_ob_2_proof
  vault_read_and_heal_ob_3_holds := vault_read_and_heal_ob_3_proof
  vault_read_and_heal_ob_4_holds := vault_read_and_heal_ob_4_proof
  vault_read_and_heal_ob_5_holds := vault_read_and_heal_ob_5_proof
  vault_read_and_heal_ob_6_holds := vault_read_and_heal_ob_6_proof
  vault_read_and_heal_ob_7_holds := vault_read_and_heal_ob_7_proof
  vault_read_and_heal_ob_8_holds := vault_read_and_heal_ob_8_proof
  vault_read_and_heal_ob_9_holds := vault_read_and_heal_ob_9_proof


end SecdedEccProofs
