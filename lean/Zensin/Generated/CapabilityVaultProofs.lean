/- Companion Lean 4 Proof Suite for `CapabilityVault`.
   Fill or refine tactic proofs below; `zsc audit` rejects `sorry` and unauthorized axioms. -/
import Zensin.Generated.CapabilityVault

namespace CapabilityVaultProofs
open CapabilityVault

/-- Discharges [UB_SHIFT] (33:30): Shift amount < 64 in 'base >> 17' -/
theorem compute_cap_tag_ob_0_proof : compute_cap_tag_ob_0_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_SHIFT] (34:23): Shift amount < 64 in 'size << 13' -/
theorem compute_cap_tag_ob_1_proof : compute_cap_tag_ob_1_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_SHIFT] (34:38): Shift amount < 64 in 'size >> 7' -/
theorem compute_cap_tag_ob_2_proof : compute_cap_tag_ob_2_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_SHIFT] (35:28): Shift amount < 64 in 'raw_perms << 29' -/
theorem compute_cap_tag_ob_3_proof : compute_cap_tag_ob_3_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [INTERNAL_MUST] (42:5): Assertion 'must(idx + 3 < 64)' -/
theorem mint_root_cap_ob_0_proof : mint_root_cap_ob_0_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_BOUNDS] (46:14): Index in bounds 'idx < 64' for 'cap_table' -/
theorem mint_root_cap_ob_1_proof : mint_root_cap_ob_1_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_BOUNDS] (47:14): Index in bounds 'idx + 1 < 64' for 'cap_table' -/
theorem mint_root_cap_ob_2_proof : mint_root_cap_ob_2_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_BOUNDS] (48:14): Index in bounds 'idx + 2 < 64' for 'cap_table' -/
theorem mint_root_cap_ob_3_proof : mint_root_cap_ob_3_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_BOUNDS] (49:14): Index in bounds 'idx + 3 < 64' for 'cap_table' -/
theorem mint_root_cap_ob_4_proof : mint_root_cap_ob_4_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [INTERNAL_MUST] (54:5): Assertion 'must(idx + 3 < 64)' -/
theorem revoke_cap_ob_0_proof : revoke_cap_ob_0_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_BOUNDS] (56:14): Index in bounds 'idx < 64' for 'cap_table' -/
theorem revoke_cap_ob_1_proof : revoke_cap_ob_1_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_BOUNDS] (57:14): Index in bounds 'idx + 1 < 64' for 'cap_table' -/
theorem revoke_cap_ob_2_proof : revoke_cap_ob_2_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_BOUNDS] (58:14): Index in bounds 'idx + 2 < 64' for 'cap_table' -/
theorem revoke_cap_ob_3_proof : revoke_cap_ob_3_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_BOUNDS] (59:14): Index in bounds 'idx + 3 < 64' for 'cap_table' -/
theorem revoke_cap_ob_4_proof : revoke_cap_ob_4_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [INTERNAL_MUST] (72:5): Assertion 'must(p_idx + 3 < 64)' -/
theorem attenuate_cap_ob_0_proof : attenuate_cap_ob_0_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [INTERNAL_MUST] (73:5): Assertion 'must(c_idx + 3 < 64)' -/
theorem attenuate_cap_ob_1_proof : attenuate_cap_ob_1_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_BOUNDS] (75:27): Index in bounds 'p_idx < 64' for 'cap_table' -/
theorem attenuate_cap_ob_2_proof : attenuate_cap_ob_2_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_BOUNDS] (76:27): Index in bounds 'p_idx + 1 < 64' for 'cap_table' -/
theorem attenuate_cap_ob_3_proof : attenuate_cap_ob_3_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_BOUNDS] (77:32): Index in bounds 'p_idx + 2 < 64' for 'cap_table' -/
theorem attenuate_cap_ob_4_proof : attenuate_cap_ob_4_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_BOUNDS] (78:26): Index in bounds 'p_idx + 3 < 64' for 'cap_table' -/
theorem attenuate_cap_ob_5_proof : attenuate_cap_ob_5_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [INTERNAL_MUST] (108:5): Assertion 'must(c_perms & ~p_perms == 0)' -/
theorem attenuate_cap_ob_6_proof : attenuate_cap_ob_6_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [INTERNAL_MUST] (110:5): Assertion 'must(c_base >= p_base)' -/
theorem attenuate_cap_ob_7_proof : attenuate_cap_ob_7_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [INTERNAL_MUST] (111:5): Assertion 'must(sub_size <= p_size - offset)' -/
theorem attenuate_cap_ob_8_proof : attenuate_cap_ob_8_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_BOUNDS] (116:14): Index in bounds 'c_idx < 64' for 'cap_table' -/
theorem attenuate_cap_ob_9_proof : attenuate_cap_ob_9_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_BOUNDS] (117:14): Index in bounds 'c_idx + 1 < 64' for 'cap_table' -/
theorem attenuate_cap_ob_10_proof : attenuate_cap_ob_10_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_BOUNDS] (118:14): Index in bounds 'c_idx + 2 < 64' for 'cap_table' -/
theorem attenuate_cap_ob_11_proof : attenuate_cap_ob_11_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_BOUNDS] (119:14): Index in bounds 'c_idx + 3 < 64' for 'cap_table' -/
theorem attenuate_cap_ob_12_proof : attenuate_cap_ob_12_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [INTERNAL_MUST] (131:5): Assertion 'must(idx + 3 < 64)' -/
theorem check_cap_access_ob_0_proof : check_cap_access_ob_0_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_BOUNDS] (133:25): Index in bounds 'idx < 64' for 'cap_table' -/
theorem check_cap_access_ob_1_proof : check_cap_access_ob_1_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_BOUNDS] (134:25): Index in bounds 'idx + 1 < 64' for 'cap_table' -/
theorem check_cap_access_ob_2_proof : check_cap_access_ob_2_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_BOUNDS] (135:30): Index in bounds 'idx + 2 < 64' for 'cap_table' -/
theorem check_cap_access_ob_3_proof : check_cap_access_ob_3_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_BOUNDS] (136:24): Index in bounds 'idx + 3 < 64' for 'cap_table' -/
theorem check_cap_access_ob_4_proof : check_cap_access_ob_4_Prop := by
  intros
  first | bv_decide | simp_all

theorem verified_module : CapabilityVault.ProofSuite where
  compute_cap_tag_ob_0_holds := compute_cap_tag_ob_0_proof
  compute_cap_tag_ob_1_holds := compute_cap_tag_ob_1_proof
  compute_cap_tag_ob_2_holds := compute_cap_tag_ob_2_proof
  compute_cap_tag_ob_3_holds := compute_cap_tag_ob_3_proof
  mint_root_cap_ob_0_holds := mint_root_cap_ob_0_proof
  mint_root_cap_ob_1_holds := mint_root_cap_ob_1_proof
  mint_root_cap_ob_2_holds := mint_root_cap_ob_2_proof
  mint_root_cap_ob_3_holds := mint_root_cap_ob_3_proof
  mint_root_cap_ob_4_holds := mint_root_cap_ob_4_proof
  revoke_cap_ob_0_holds := revoke_cap_ob_0_proof
  revoke_cap_ob_1_holds := revoke_cap_ob_1_proof
  revoke_cap_ob_2_holds := revoke_cap_ob_2_proof
  revoke_cap_ob_3_holds := revoke_cap_ob_3_proof
  revoke_cap_ob_4_holds := revoke_cap_ob_4_proof
  attenuate_cap_ob_0_holds := attenuate_cap_ob_0_proof
  attenuate_cap_ob_1_holds := attenuate_cap_ob_1_proof
  attenuate_cap_ob_2_holds := attenuate_cap_ob_2_proof
  attenuate_cap_ob_3_holds := attenuate_cap_ob_3_proof
  attenuate_cap_ob_4_holds := attenuate_cap_ob_4_proof
  attenuate_cap_ob_5_holds := attenuate_cap_ob_5_proof
  attenuate_cap_ob_6_holds := attenuate_cap_ob_6_proof
  attenuate_cap_ob_7_holds := attenuate_cap_ob_7_proof
  attenuate_cap_ob_8_holds := attenuate_cap_ob_8_proof
  attenuate_cap_ob_9_holds := attenuate_cap_ob_9_proof
  attenuate_cap_ob_10_holds := attenuate_cap_ob_10_proof
  attenuate_cap_ob_11_holds := attenuate_cap_ob_11_proof
  attenuate_cap_ob_12_holds := attenuate_cap_ob_12_proof
  check_cap_access_ob_0_holds := check_cap_access_ob_0_proof
  check_cap_access_ob_1_holds := check_cap_access_ob_1_proof
  check_cap_access_ob_2_holds := check_cap_access_ob_2_proof
  check_cap_access_ob_3_holds := check_cap_access_ob_3_proof
  check_cap_access_ob_4_holds := check_cap_access_ob_4_proof

end CapabilityVaultProofs
