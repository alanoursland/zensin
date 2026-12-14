/- Companion Lean 4 Proof Suite for `Sv39MmuGrown`.
   Fill or refine tactic proofs below; `zsc audit` rejects `sorry` and unauthorized axioms. -/
import Zensin.Generated.Sv39MmuGrown

namespace Sv39MmuGrownProofs
open Sv39MmuGrown

/-- Discharges [RETURN_POSTCOND] (13:5): Postcondition 'SatpCsr_ppn_Fits(val)' at return -/
theorem SatpCsr_get_ppn_ob_0_proof : SatpCsr_get_ppn_ob_0_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_SHIFT] (27:26): Shift amount < 64 in 'word >> 44' -/
theorem SatpCsr_get_asid_ob_0_proof : SatpCsr_get_asid_ob_0_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [RETURN_POSTCOND] (28:5): Postcondition 'SatpCsr_asid_Fits(val)' at return -/
theorem SatpCsr_get_asid_ob_1_proof : SatpCsr_get_asid_ob_1_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_SHIFT] (33:32): Shift amount < 64 in 'val << 44' -/
theorem SatpCsr_set_asid_ob_0_proof : SatpCsr_set_asid_ob_0_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_SHIFT] (42:26): Shift amount < 64 in 'word >> 60' -/
theorem SatpCsr_get_mode_ob_0_proof : SatpCsr_get_mode_ob_0_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [RETURN_POSTCOND] (43:5): Postcondition 'SatpCsr_mode_Fits(val)' at return -/
theorem SatpCsr_get_mode_ob_1_proof : SatpCsr_get_mode_ob_1_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_SHIFT] (48:32): Shift amount < 64 in 'val << 60' -/
theorem SatpCsr_set_mode_ob_0_proof : SatpCsr_set_mode_ob_0_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [RETURN_POSTCOND] (58:5): Postcondition 'Sv39Leaf_valid_Fits(val)' at return -/
theorem Sv39Leaf_get_valid_ob_0_proof : Sv39Leaf_get_valid_ob_0_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_SHIFT] (72:26): Shift amount < 64 in 'word >> 1' -/
theorem Sv39Leaf_get_read_ob_0_proof : Sv39Leaf_get_read_ob_0_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [RETURN_POSTCOND] (73:5): Postcondition 'Sv39Leaf_read_Fits(val)' at return -/
theorem Sv39Leaf_get_read_ob_1_proof : Sv39Leaf_get_read_ob_1_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_SHIFT] (78:32): Shift amount < 64 in 'val << 1' -/
theorem Sv39Leaf_set_read_ob_0_proof : Sv39Leaf_set_read_ob_0_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_SHIFT] (87:26): Shift amount < 64 in 'word >> 2' -/
theorem Sv39Leaf_get_write_ob_0_proof : Sv39Leaf_get_write_ob_0_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [RETURN_POSTCOND] (88:5): Postcondition 'Sv39Leaf_write_Fits(val)' at return -/
theorem Sv39Leaf_get_write_ob_1_proof : Sv39Leaf_get_write_ob_1_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_SHIFT] (93:32): Shift amount < 64 in 'val << 2' -/
theorem Sv39Leaf_set_write_ob_0_proof : Sv39Leaf_set_write_ob_0_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_SHIFT] (102:26): Shift amount < 64 in 'word >> 3' -/
theorem Sv39Leaf_get_exec_ob_0_proof : Sv39Leaf_get_exec_ob_0_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [RETURN_POSTCOND] (103:5): Postcondition 'Sv39Leaf_exec_Fits(val)' at return -/
theorem Sv39Leaf_get_exec_ob_1_proof : Sv39Leaf_get_exec_ob_1_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_SHIFT] (108:32): Shift amount < 64 in 'val << 3' -/
theorem Sv39Leaf_set_exec_ob_0_proof : Sv39Leaf_set_exec_ob_0_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_SHIFT] (117:26): Shift amount < 64 in 'word >> 4' -/
theorem Sv39Leaf_get_user_ob_0_proof : Sv39Leaf_get_user_ob_0_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [RETURN_POSTCOND] (118:5): Postcondition 'Sv39Leaf_user_Fits(val)' at return -/
theorem Sv39Leaf_get_user_ob_1_proof : Sv39Leaf_get_user_ob_1_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_SHIFT] (123:32): Shift amount < 64 in 'val << 4' -/
theorem Sv39Leaf_set_user_ob_0_proof : Sv39Leaf_set_user_ob_0_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_SHIFT] (132:26): Shift amount < 64 in 'word >> 5' -/
theorem Sv39Leaf_get_global_ob_0_proof : Sv39Leaf_get_global_ob_0_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [RETURN_POSTCOND] (133:5): Postcondition 'Sv39Leaf_global_Fits(val)' at return -/
theorem Sv39Leaf_get_global_ob_1_proof : Sv39Leaf_get_global_ob_1_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_SHIFT] (138:32): Shift amount < 64 in 'val << 5' -/
theorem Sv39Leaf_set_global_ob_0_proof : Sv39Leaf_set_global_ob_0_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_SHIFT] (147:26): Shift amount < 64 in 'word >> 6' -/
theorem Sv39Leaf_get_accessed_ob_0_proof : Sv39Leaf_get_accessed_ob_0_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [RETURN_POSTCOND] (148:5): Postcondition 'Sv39Leaf_accessed_Fits(val)' at return -/
theorem Sv39Leaf_get_accessed_ob_1_proof : Sv39Leaf_get_accessed_ob_1_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_SHIFT] (153:32): Shift amount < 64 in 'val << 6' -/
theorem Sv39Leaf_set_accessed_ob_0_proof : Sv39Leaf_set_accessed_ob_0_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_SHIFT] (162:26): Shift amount < 64 in 'word >> 7' -/
theorem Sv39Leaf_get_dirty_ob_0_proof : Sv39Leaf_get_dirty_ob_0_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [RETURN_POSTCOND] (163:5): Postcondition 'Sv39Leaf_dirty_Fits(val)' at return -/
theorem Sv39Leaf_get_dirty_ob_1_proof : Sv39Leaf_get_dirty_ob_1_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_SHIFT] (168:32): Shift amount < 64 in 'val << 7' -/
theorem Sv39Leaf_set_dirty_ob_0_proof : Sv39Leaf_set_dirty_ob_0_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_SHIFT] (177:26): Shift amount < 64 in 'word >> 10' -/
theorem Sv39Leaf_get_ppn_ob_0_proof : Sv39Leaf_get_ppn_ob_0_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [RETURN_POSTCOND] (178:5): Postcondition 'Sv39Leaf_ppn_Fits(val)' at return -/
theorem Sv39Leaf_get_ppn_ob_1_proof : Sv39Leaf_get_ppn_ob_1_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_SHIFT] (183:32): Shift amount < 64 in 'val << 10' -/
theorem Sv39Leaf_set_ppn_ob_0_proof : Sv39Leaf_set_ppn_ob_0_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [INTERNAL_MUST] (199:5): Assertion 'must(slot < 64)' -/
theorem AsidTable_get_active_ob_0_proof : AsidTable_get_active_ob_0_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_BOUNDS] (200:25): Index in bounds 'slot < 64' for 'AsidTable_mem' -/
theorem AsidTable_get_active_ob_1_proof : AsidTable_get_active_ob_1_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [INTERNAL_MUST] (205:5): Assertion 'must(slot < 64)' -/
theorem AsidTable_set_active_ob_0_proof : AsidTable_set_active_ob_0_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_BOUNDS] (206:18): Index in bounds 'slot < 64' for 'AsidTable_mem' -/
theorem AsidTable_set_active_ob_1_proof : AsidTable_set_active_ob_1_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [INTERNAL_MUST] (211:5): Assertion 'must(slot < 64)' -/
theorem AsidTable_ref_active_ob_0_proof : AsidTable_ref_active_ob_0_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_BOUNDS] (212:26): Index in bounds 'slot < 64' for 'AsidTable_mem' -/
theorem AsidTable_ref_active_ob_1_proof : AsidTable_ref_active_ob_1_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [INTERNAL_MUST] (217:5): Assertion 'must(slot < 64)' -/
theorem AsidTable_get_root_pt_pa_ob_0_proof : AsidTable_get_root_pt_pa_ob_0_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_BOUNDS] (218:25): Index in bounds 'slot < 64' for 'AsidTable_mem' -/
theorem AsidTable_get_root_pt_pa_ob_1_proof : AsidTable_get_root_pt_pa_ob_1_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [INTERNAL_MUST] (223:5): Assertion 'must(slot < 64)' -/
theorem AsidTable_set_root_pt_pa_ob_0_proof : AsidTable_set_root_pt_pa_ob_0_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_BOUNDS] (224:18): Index in bounds 'slot < 64' for 'AsidTable_mem' -/
theorem AsidTable_set_root_pt_pa_ob_1_proof : AsidTable_set_root_pt_pa_ob_1_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [INTERNAL_MUST] (229:5): Assertion 'must(slot < 64)' -/
theorem AsidTable_get_satp_cached_ob_0_proof : AsidTable_get_satp_cached_ob_0_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_BOUNDS] (230:25): Index in bounds 'slot < 64' for 'AsidTable_mem' -/
theorem AsidTable_get_satp_cached_ob_1_proof : AsidTable_get_satp_cached_ob_1_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [INTERNAL_MUST] (235:5): Assertion 'must(slot < 64)' -/
theorem AsidTable_set_satp_cached_ob_0_proof : AsidTable_set_satp_cached_ob_0_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_BOUNDS] (236:18): Index in bounds 'slot < 64' for 'AsidTable_mem' -/
theorem AsidTable_set_satp_cached_ob_1_proof : AsidTable_set_satp_cached_ob_1_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [INTERNAL_MUST] (241:5): Assertion 'must(slot < 64)' -/
theorem AsidTable_ref_satp_cached_ob_0_proof : AsidTable_ref_satp_cached_ob_0_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_BOUNDS] (242:26): Index in bounds 'slot < 64' for 'AsidTable_mem' -/
theorem AsidTable_ref_satp_cached_ob_1_proof : AsidTable_ref_satp_cached_ob_1_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [INTERNAL_MUST] (247:5): Assertion 'must(slot < 64)' -/
theorem AsidTable_get_tlb_flushes_ob_0_proof : AsidTable_get_tlb_flushes_ob_0_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_BOUNDS] (248:25): Index in bounds 'slot < 64' for 'AsidTable_mem' -/
theorem AsidTable_get_tlb_flushes_ob_1_proof : AsidTable_get_tlb_flushes_ob_1_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [INTERNAL_MUST] (253:5): Assertion 'must(slot < 64)' -/
theorem AsidTable_set_tlb_flushes_ob_0_proof : AsidTable_set_tlb_flushes_ob_0_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_BOUNDS] (254:18): Index in bounds 'slot < 64' for 'AsidTable_mem' -/
theorem AsidTable_set_tlb_flushes_ob_1_proof : AsidTable_set_tlb_flushes_ob_1_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [INTERNAL_MUST] (259:5): Assertion 'must(slot < 64)' -/
theorem AsidTable_ref_tlb_flushes_ob_0_proof : AsidTable_ref_tlb_flushes_ob_0_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_BOUNDS] (260:26): Index in bounds 'slot < 64' for 'AsidTable_mem' -/
theorem AsidTable_ref_tlb_flushes_ob_1_proof : AsidTable_ref_tlb_flushes_ob_1_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_SHIFT] (264:28): Shift amount < 64 in 'root_pa >> 12' -/
theorem register_address_space_ob_0_proof : register_address_space_ob_0_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [INTERNAL_MUST] (265:5): Assertion 'must(SatpCsr_ppn_Fits(root_ppn))' -/
theorem register_address_space_ob_1_proof : register_address_space_ob_1_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [INTERNAL_MUST] (266:5): Assertion 'must(SatpCsr_asid_Fits(slot))' -/
theorem register_address_space_ob_2_proof : register_address_space_ob_2_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [CALL_PRECOND] (267:32): Precondition 'SatpCsr_ppn_Fits(val)' for call to 'SatpCsr_set_ppn' -/
theorem register_address_space_ob_3_proof : register_address_space_ob_3_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [CALL_PRECOND] (268:33): Precondition 'SatpCsr_asid_Fits(val)' for call to 'SatpCsr_set_asid' -/
theorem register_address_space_ob_4_proof : register_address_space_ob_4_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [CALL_PRECOND] (269:38): Precondition 'SatpCsr_mode_Fits(val)' for call to 'SatpCsr_set_mode' -/
theorem register_address_space_ob_5_proof : register_address_space_ob_5_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [CALL_PRECOND] (270:25): Precondition 'AsidTable_Row(row)' for call to 'AsidTable_set_active' -/
theorem register_address_space_ob_6_proof : register_address_space_ob_6_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [CALL_PRECOND] (271:29): Precondition 'AsidTable_Row(row)' for call to 'AsidTable_set_root_pt_pa' -/
theorem register_address_space_ob_7_proof : register_address_space_ob_7_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [CALL_PRECOND] (271:29): Precondition 'PageAligned4K(val)' for call to 'AsidTable_set_root_pt_pa' -/
theorem register_address_space_ob_8_proof : register_address_space_ob_8_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [CALL_PRECOND] (272:30): Precondition 'AsidTable_Row(row)' for call to 'AsidTable_set_satp_cached' -/
theorem register_address_space_ob_9_proof : register_address_space_ob_9_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [CALL_PRECOND] (277:50): Precondition 'AsidTable_Row(row)' for call to 'AsidTable_ref_tlb_flushes' -/
theorem record_tlb_shootdown_ob_0_proof : record_tlb_shootdown_ob_0_Prop := by
  intros
  first | bv_decide | simp_all

theorem verified_module : Sv39MmuGrown.ProofSuite where
  SatpCsr_get_ppn_ob_0_holds := SatpCsr_get_ppn_ob_0_proof
  SatpCsr_get_asid_ob_0_holds := SatpCsr_get_asid_ob_0_proof
  SatpCsr_get_asid_ob_1_holds := SatpCsr_get_asid_ob_1_proof
  SatpCsr_set_asid_ob_0_holds := SatpCsr_set_asid_ob_0_proof
  SatpCsr_get_mode_ob_0_holds := SatpCsr_get_mode_ob_0_proof
  SatpCsr_get_mode_ob_1_holds := SatpCsr_get_mode_ob_1_proof
  SatpCsr_set_mode_ob_0_holds := SatpCsr_set_mode_ob_0_proof
  Sv39Leaf_get_valid_ob_0_holds := Sv39Leaf_get_valid_ob_0_proof
  Sv39Leaf_get_read_ob_0_holds := Sv39Leaf_get_read_ob_0_proof
  Sv39Leaf_get_read_ob_1_holds := Sv39Leaf_get_read_ob_1_proof
  Sv39Leaf_set_read_ob_0_holds := Sv39Leaf_set_read_ob_0_proof
  Sv39Leaf_get_write_ob_0_holds := Sv39Leaf_get_write_ob_0_proof
  Sv39Leaf_get_write_ob_1_holds := Sv39Leaf_get_write_ob_1_proof
  Sv39Leaf_set_write_ob_0_holds := Sv39Leaf_set_write_ob_0_proof
  Sv39Leaf_get_exec_ob_0_holds := Sv39Leaf_get_exec_ob_0_proof
  Sv39Leaf_get_exec_ob_1_holds := Sv39Leaf_get_exec_ob_1_proof
  Sv39Leaf_set_exec_ob_0_holds := Sv39Leaf_set_exec_ob_0_proof
  Sv39Leaf_get_user_ob_0_holds := Sv39Leaf_get_user_ob_0_proof
  Sv39Leaf_get_user_ob_1_holds := Sv39Leaf_get_user_ob_1_proof
  Sv39Leaf_set_user_ob_0_holds := Sv39Leaf_set_user_ob_0_proof
  Sv39Leaf_get_global_ob_0_holds := Sv39Leaf_get_global_ob_0_proof
  Sv39Leaf_get_global_ob_1_holds := Sv39Leaf_get_global_ob_1_proof
  Sv39Leaf_set_global_ob_0_holds := Sv39Leaf_set_global_ob_0_proof
  Sv39Leaf_get_accessed_ob_0_holds := Sv39Leaf_get_accessed_ob_0_proof
  Sv39Leaf_get_accessed_ob_1_holds := Sv39Leaf_get_accessed_ob_1_proof
  Sv39Leaf_set_accessed_ob_0_holds := Sv39Leaf_set_accessed_ob_0_proof
  Sv39Leaf_get_dirty_ob_0_holds := Sv39Leaf_get_dirty_ob_0_proof
  Sv39Leaf_get_dirty_ob_1_holds := Sv39Leaf_get_dirty_ob_1_proof
  Sv39Leaf_set_dirty_ob_0_holds := Sv39Leaf_set_dirty_ob_0_proof
  Sv39Leaf_get_ppn_ob_0_holds := Sv39Leaf_get_ppn_ob_0_proof
  Sv39Leaf_get_ppn_ob_1_holds := Sv39Leaf_get_ppn_ob_1_proof
  Sv39Leaf_set_ppn_ob_0_holds := Sv39Leaf_set_ppn_ob_0_proof
  AsidTable_get_active_ob_0_holds := AsidTable_get_active_ob_0_proof
  AsidTable_get_active_ob_1_holds := AsidTable_get_active_ob_1_proof
  AsidTable_set_active_ob_0_holds := AsidTable_set_active_ob_0_proof
  AsidTable_set_active_ob_1_holds := AsidTable_set_active_ob_1_proof
  AsidTable_ref_active_ob_0_holds := AsidTable_ref_active_ob_0_proof
  AsidTable_ref_active_ob_1_holds := AsidTable_ref_active_ob_1_proof
  AsidTable_get_root_pt_pa_ob_0_holds := AsidTable_get_root_pt_pa_ob_0_proof
  AsidTable_get_root_pt_pa_ob_1_holds := AsidTable_get_root_pt_pa_ob_1_proof
  AsidTable_set_root_pt_pa_ob_0_holds := AsidTable_set_root_pt_pa_ob_0_proof
  AsidTable_set_root_pt_pa_ob_1_holds := AsidTable_set_root_pt_pa_ob_1_proof
  AsidTable_get_satp_cached_ob_0_holds := AsidTable_get_satp_cached_ob_0_proof
  AsidTable_get_satp_cached_ob_1_holds := AsidTable_get_satp_cached_ob_1_proof
  AsidTable_set_satp_cached_ob_0_holds := AsidTable_set_satp_cached_ob_0_proof
  AsidTable_set_satp_cached_ob_1_holds := AsidTable_set_satp_cached_ob_1_proof
  AsidTable_ref_satp_cached_ob_0_holds := AsidTable_ref_satp_cached_ob_0_proof
  AsidTable_ref_satp_cached_ob_1_holds := AsidTable_ref_satp_cached_ob_1_proof
  AsidTable_get_tlb_flushes_ob_0_holds := AsidTable_get_tlb_flushes_ob_0_proof
  AsidTable_get_tlb_flushes_ob_1_holds := AsidTable_get_tlb_flushes_ob_1_proof
  AsidTable_set_tlb_flushes_ob_0_holds := AsidTable_set_tlb_flushes_ob_0_proof
  AsidTable_set_tlb_flushes_ob_1_holds := AsidTable_set_tlb_flushes_ob_1_proof
  AsidTable_ref_tlb_flushes_ob_0_holds := AsidTable_ref_tlb_flushes_ob_0_proof
  AsidTable_ref_tlb_flushes_ob_1_holds := AsidTable_ref_tlb_flushes_ob_1_proof
  register_address_space_ob_0_holds := register_address_space_ob_0_proof
  register_address_space_ob_1_holds := register_address_space_ob_1_proof
  register_address_space_ob_2_holds := register_address_space_ob_2_proof
  register_address_space_ob_3_holds := register_address_space_ob_3_proof
  register_address_space_ob_4_holds := register_address_space_ob_4_proof
  register_address_space_ob_5_holds := register_address_space_ob_5_proof
  register_address_space_ob_6_holds := register_address_space_ob_6_proof
  register_address_space_ob_7_holds := register_address_space_ob_7_proof
  register_address_space_ob_8_holds := register_address_space_ob_8_proof
  register_address_space_ob_9_holds := register_address_space_ob_9_proof
  record_tlb_shootdown_ob_0_holds := record_tlb_shootdown_ob_0_proof

end Sv39MmuGrownProofs
