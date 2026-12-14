/- Companion Lean 4 Proof Suite for `FrameAllocator`.
   Fill or refine tactic proofs below; `zsc audit` rejects `sorry` and unauthorized axioms. -/
import Zensin.Generated.FrameAllocator

namespace FrameAllocatorProofs
open FrameAllocator

/-- Discharges [UB_SHIFT] (22:18): Shift amount < 64 in '1 << bit_pos' -/
theorem set_bit_via_ref_ob_0_proof : set_bit_via_ref_ob_0_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [INTERNAL_MUST] (24:5): Assertion 'must(@slot & mask != 0)' -/
theorem set_bit_via_ref_ob_1_proof : set_bit_via_ref_ob_1_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_SHIFT] (29:18): Shift amount < 64 in '1 << bit_pos' -/
theorem clear_bit_via_ref_ob_0_proof : clear_bit_via_ref_ob_0_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [INTERNAL_MUST] (31:5): Assertion 'must(@slot & mask == 0)' -/
theorem clear_bit_via_ref_ob_1_proof : clear_bit_via_ref_ob_1_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_SHIFT] (35:30): Shift amount < 64 in 'frame_idx >> 6' -/
theorem is_frame_allocated_ob_0_proof : is_frame_allocated_ob_0_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [INTERNAL_MUST] (37:5): Assertion 'must(word_idx < BITMAP_WORDS)' -/
theorem is_frame_allocated_ob_1_proof : is_frame_allocated_ob_1_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [INTERNAL_MUST] (38:5): Assertion 'must(bit_pos < 64)' -/
theorem is_frame_allocated_ob_2_proof : is_frame_allocated_ob_2_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_BOUNDS] (39:28): Index in bounds 'word_idx < 4' for 'frame_bitmap' -/
theorem is_frame_allocated_ob_3_proof : is_frame_allocated_ob_3_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_SHIFT] (40:19): Shift amount < 64 in 'word >> bit_pos' -/
theorem is_frame_allocated_ob_4_proof : is_frame_allocated_ob_4_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_SHIFT] (44:30): Shift amount < 64 in 'frame_idx >> 6' -/
theorem alloc_specific_frame_ob_0_proof : alloc_specific_frame_ob_0_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [INTERNAL_MUST] (46:5): Assertion 'must(word_idx < BITMAP_WORDS)' -/
theorem alloc_specific_frame_ob_1_proof : alloc_specific_frame_ob_1_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [INTERNAL_MUST] (47:5): Assertion 'must(bit_pos < 64)' -/
theorem alloc_specific_frame_ob_2_proof : alloc_specific_frame_ob_2_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_BOUNDS] (49:28): Index in bounds 'word_idx < 4' for 'frame_bitmap' -/
theorem alloc_specific_frame_ob_3_proof : alloc_specific_frame_ob_3_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_SHIFT] (50:15): Shift amount < 64 in 'word >> bit_pos' -/
theorem alloc_specific_frame_ob_4_proof : alloc_specific_frame_ob_4_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [RETURN_POSTCOND] (51:9): Postcondition 'PageAlignedOrNull(phys_addr)' at return -/
theorem alloc_specific_frame_ob_5_proof : alloc_specific_frame_ob_5_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_BOUNDS] (54:39): Index in bounds 'word_idx < 4' for 'frame_bitmap' -/
theorem alloc_specific_frame_ob_6_proof : alloc_specific_frame_ob_6_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [CALL_PRECOND] (55:20): Precondition 'bit_pos < 64' for call to 'set_bit_via_ref' -/
theorem alloc_specific_frame_ob_7_proof : alloc_specific_frame_ob_7_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_SHIFT] (57:38): Shift amount < 64 in 'frame_idx << 12' -/
theorem alloc_specific_frame_ob_8_proof : alloc_specific_frame_ob_8_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [INTERNAL_MUST] (58:5): Assertion 'must(addr >= RAM_BASE)' -/
theorem alloc_specific_frame_ob_9_proof : alloc_specific_frame_ob_9_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [INTERNAL_MUST] (59:5): Assertion 'must(addr & 0xFFF == 0)' -/
theorem alloc_specific_frame_ob_10_proof : alloc_specific_frame_ob_10_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [RETURN_POSTCOND] (60:5): Postcondition 'PageAlignedOrNull(phys_addr)' at return -/
theorem alloc_specific_frame_ob_11_proof : alloc_specific_frame_ob_11_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [LOOP_INV_INIT] (65:41): Loop invariant holds on entry: 'w <= BITMAP_WORDS' -/
theorem alloc_first_free_ob_0_proof : alloc_first_free_ob_0_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_BOUNDS] (66:32): Index in bounds 'w < 4' for 'frame_bitmap' -/
theorem alloc_first_free_ob_1_proof : alloc_first_free_ob_1_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [LOOP_INV_INIT] (69:39): Loop invariant holds on entry: 'b <= 64' -/
theorem alloc_first_free_ob_2_proof : alloc_first_free_ob_2_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [LOOP_INV_INIT] (69:48): Loop invariant holds on entry: 'w < BITMAP_WORDS' -/
theorem alloc_first_free_ob_3_proof : alloc_first_free_ob_3_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_SHIFT] (70:27): Shift amount < 64 in 'bits >> b' -/
theorem alloc_first_free_ob_4_proof : alloc_first_free_ob_4_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_BOUNDS] (71:49): Index in bounds 'w < 4' for 'frame_bitmap' -/
theorem alloc_first_free_ob_5_proof : alloc_first_free_ob_5_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [CALL_PRECOND] (72:36): Precondition 'bit_pos < 64' for call to 'set_bit_via_ref' -/
theorem alloc_first_free_ob_6_proof : alloc_first_free_ob_6_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_SHIFT] (73:40): Shift amount < 64 in 'w << 6' -/
theorem alloc_first_free_ob_7_proof : alloc_first_free_ob_7_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [INTERNAL_MUST] (74:21): Assertion 'must(frame_idx < TOTAL_FRAMES)' -/
theorem alloc_first_free_ob_8_proof : alloc_first_free_ob_8_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_SHIFT] (75:54): Shift amount < 64 in 'frame_idx << 12' -/
theorem alloc_first_free_ob_9_proof : alloc_first_free_ob_9_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [RETURN_POSTCOND] (76:21): Postcondition 'PageAlignedOrNull(phys_addr)' at return -/
theorem alloc_first_free_ob_10_proof : alloc_first_free_ob_10_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [RETURN_POSTCOND] (83:5): Postcondition 'PageAlignedOrNull(phys_addr)' at return -/
theorem alloc_first_free_ob_11_proof : alloc_first_free_ob_11_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_SHIFT] (92:28): Shift amount < 64 in 'offset >> 12' -/
theorem free_frame_ob_0_proof : free_frame_ob_0_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_SHIFT] (96:30): Shift amount < 64 in 'frame_idx >> 6' -/
theorem free_frame_ob_1_proof : free_frame_ob_1_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [INTERNAL_MUST] (98:5): Assertion 'must(word_idx < BITMAP_WORDS)' -/
theorem free_frame_ob_2_proof : free_frame_ob_2_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [INTERNAL_MUST] (99:5): Assertion 'must(bit_pos < 64)' -/
theorem free_frame_ob_3_proof : free_frame_ob_3_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_BOUNDS] (101:28): Index in bounds 'word_idx < 4' for 'frame_bitmap' -/
theorem free_frame_ob_4_proof : free_frame_ob_4_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_SHIFT] (103:15): Shift amount < 64 in 'word >> bit_pos' -/
theorem free_frame_ob_5_proof : free_frame_ob_5_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_BOUNDS] (107:33): Index in bounds 'word_idx < 4' for 'frame_bitmap' -/
theorem free_frame_ob_6_proof : free_frame_ob_6_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [CALL_PRECOND] (108:22): Precondition 'bit_pos < 64' for call to 'clear_bit_via_ref' -/
theorem free_frame_ob_7_proof : free_frame_ob_7_Prop := by
  intros
  first | bv_decide | simp_all

theorem verified_module : FrameAllocator.ProofSuite where
  set_bit_via_ref_ob_0_holds := set_bit_via_ref_ob_0_proof
  set_bit_via_ref_ob_1_holds := set_bit_via_ref_ob_1_proof
  clear_bit_via_ref_ob_0_holds := clear_bit_via_ref_ob_0_proof
  clear_bit_via_ref_ob_1_holds := clear_bit_via_ref_ob_1_proof
  is_frame_allocated_ob_0_holds := is_frame_allocated_ob_0_proof
  is_frame_allocated_ob_1_holds := is_frame_allocated_ob_1_proof
  is_frame_allocated_ob_2_holds := is_frame_allocated_ob_2_proof
  is_frame_allocated_ob_3_holds := is_frame_allocated_ob_3_proof
  is_frame_allocated_ob_4_holds := is_frame_allocated_ob_4_proof
  alloc_specific_frame_ob_0_holds := alloc_specific_frame_ob_0_proof
  alloc_specific_frame_ob_1_holds := alloc_specific_frame_ob_1_proof
  alloc_specific_frame_ob_2_holds := alloc_specific_frame_ob_2_proof
  alloc_specific_frame_ob_3_holds := alloc_specific_frame_ob_3_proof
  alloc_specific_frame_ob_4_holds := alloc_specific_frame_ob_4_proof
  alloc_specific_frame_ob_5_holds := alloc_specific_frame_ob_5_proof
  alloc_specific_frame_ob_6_holds := alloc_specific_frame_ob_6_proof
  alloc_specific_frame_ob_7_holds := alloc_specific_frame_ob_7_proof
  alloc_specific_frame_ob_8_holds := alloc_specific_frame_ob_8_proof
  alloc_specific_frame_ob_9_holds := alloc_specific_frame_ob_9_proof
  alloc_specific_frame_ob_10_holds := alloc_specific_frame_ob_10_proof
  alloc_specific_frame_ob_11_holds := alloc_specific_frame_ob_11_proof
  alloc_first_free_ob_0_holds := alloc_first_free_ob_0_proof
  alloc_first_free_ob_1_holds := alloc_first_free_ob_1_proof
  alloc_first_free_ob_2_holds := alloc_first_free_ob_2_proof
  alloc_first_free_ob_3_holds := alloc_first_free_ob_3_proof
  alloc_first_free_ob_4_holds := alloc_first_free_ob_4_proof
  alloc_first_free_ob_5_holds := alloc_first_free_ob_5_proof
  alloc_first_free_ob_6_holds := alloc_first_free_ob_6_proof
  alloc_first_free_ob_7_holds := alloc_first_free_ob_7_proof
  alloc_first_free_ob_8_holds := alloc_first_free_ob_8_proof
  alloc_first_free_ob_9_holds := alloc_first_free_ob_9_proof
  alloc_first_free_ob_10_holds := alloc_first_free_ob_10_proof
  alloc_first_free_ob_11_holds := alloc_first_free_ob_11_proof
  free_frame_ob_0_holds := free_frame_ob_0_proof
  free_frame_ob_1_holds := free_frame_ob_1_proof
  free_frame_ob_2_holds := free_frame_ob_2_proof
  free_frame_ob_3_holds := free_frame_ob_3_proof
  free_frame_ob_4_holds := free_frame_ob_4_proof
  free_frame_ob_5_holds := free_frame_ob_5_proof
  free_frame_ob_6_holds := free_frame_ob_6_proof
  free_frame_ob_7_holds := free_frame_ob_7_proof

end FrameAllocatorProofs
