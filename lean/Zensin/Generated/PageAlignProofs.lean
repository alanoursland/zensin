/- Companion Lean 4 Proof Suite for `PageAlign`.
   Fill or refine tactic proofs below; `zsc audit` rejects `sorry` and unauthorized axioms. -/
import Zensin.Generated.PageAlign

namespace PageAlignProofs
open PageAlign

/-- Discharges [INTERNAL_MUST] (38:5): Assertion 'must(PageAligned(res))' -/
theorem align_down_4k_ob_0_proof : align_down_4k_ob_0_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [RETURN_POSTCOND] (39:5): Postcondition 'PageAligned(aligned)' at return -/
theorem align_down_4k_ob_1_proof : align_down_4k_ob_1_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [RETURN_POSTCOND] (39:5): Postcondition 'aligned <= addr' at return -/
theorem align_down_4k_ob_2_proof : align_down_4k_ob_2_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [INTERNAL_MUST] (51:5): Assertion 'must(PageAligned(res))' -/
theorem align_up_4k_ob_0_proof : align_up_4k_ob_0_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [RETURN_POSTCOND] (52:5): Postcondition 'PageAligned(aligned)' at return -/
theorem align_up_4k_ob_1_proof : align_up_4k_ob_1_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [RETURN_POSTCOND] (52:5): Postcondition 'aligned >= addr' at return -/
theorem align_up_4k_ob_2_proof : align_up_4k_ob_2_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_SHIFT] (60:26): Shift amount < 64 in 'phys_frame >> 12' -/
theorem encode_sv39_pte_ob_0_proof : encode_sv39_pte_ob_0_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_SHIFT] (61:22): Shift amount < 64 in 'ppn << 10' -/
theorem encode_sv39_pte_ob_1_proof : encode_sv39_pte_ob_1_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [INTERNAL_MUST] (62:5): Assertion 'must(entry & PTE_VALID != 0)' -/
theorem encode_sv39_pte_ob_2_proof : encode_sv39_pte_ob_2_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [INTERNAL_MUST] (64:5): Assertion 'must(!(entry & PTE_WRITE != 0 && entry & PTE_EXEC != 0))' -/
theorem encode_sv39_pte_ob_3_proof : encode_sv39_pte_ob_3_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_SHIFT] (75:20): Shift amount < 64 in 'pte >> 10' -/
theorem decode_sv39_phys_ob_0_proof : decode_sv39_phys_ob_0_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_SHIFT] (76:20): Shift amount < 64 in 'ppn << 12' -/
theorem decode_sv39_phys_ob_1_proof : decode_sv39_phys_ob_1_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [INTERNAL_MUST] (77:5): Assertion 'must(PageAligned(addr))' -/
theorem decode_sv39_phys_ob_2_proof : decode_sv39_phys_ob_2_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [RETURN_POSTCOND] (78:5): Postcondition 'PageAligned(phys)' at return -/
theorem decode_sv39_phys_ob_3_proof : decode_sv39_phys_ob_3_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UNREACHABLE] (96:9): Dead-branch unreachability obligation 'must(false)' -/
theorem classify_access_tier_ob_0_proof : classify_access_tier_ob_0_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [RETURN_POSTCOND] (98:5): Postcondition 'mask <= 7' at return -/
theorem classify_access_tier_ob_1_proof : classify_access_tier_ob_1_Prop := by
  intros
  first | bv_decide | simp_all

theorem verified_module : PageAlign.ProofSuite where
  align_down_4k_ob_0_holds := align_down_4k_ob_0_proof
  align_down_4k_ob_1_holds := align_down_4k_ob_1_proof
  align_down_4k_ob_2_holds := align_down_4k_ob_2_proof
  align_up_4k_ob_0_holds := align_up_4k_ob_0_proof
  align_up_4k_ob_1_holds := align_up_4k_ob_1_proof
  align_up_4k_ob_2_holds := align_up_4k_ob_2_proof
  encode_sv39_pte_ob_0_holds := encode_sv39_pte_ob_0_proof
  encode_sv39_pte_ob_1_holds := encode_sv39_pte_ob_1_proof
  encode_sv39_pte_ob_2_holds := encode_sv39_pte_ob_2_proof
  encode_sv39_pte_ob_3_holds := encode_sv39_pte_ob_3_proof
  decode_sv39_phys_ob_0_holds := decode_sv39_phys_ob_0_proof
  decode_sv39_phys_ob_1_holds := decode_sv39_phys_ob_1_proof
  decode_sv39_phys_ob_2_holds := decode_sv39_phys_ob_2_proof
  decode_sv39_phys_ob_3_holds := decode_sv39_phys_ob_3_proof
  classify_access_tier_ob_0_holds := classify_access_tier_ob_0_proof
  classify_access_tier_ob_1_holds := classify_access_tier_ob_1_proof

end PageAlignProofs
