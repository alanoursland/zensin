/- Machine-Checked Functional Correctness, Non-Interference, and Fault-Containment
   Theorems Over Generated Stateful `MemState` Transitions (`Option (Ret × MemState)`).

   Proves end-to-end properties directly over the executable `MemState` transition
   functions emitted in `Zensin.Generated.FrameAllocator` and `Zensin.Generated.CapabilityVault`
   with zero `sorry` and zero custom axioms. -/

import Std.Tactic.BVDecide
import Zensin.Generated.FrameAllocator
import Zensin.Generated.CapabilityVault
import Zensin.FaultResilience

namespace Zensin.StatefulProofs

/- =========================================================================
   Part I: Physical Frame Bitmap Allocator (`FrameAllocator.MemState`)
   ========================================================================= -/

section FrameAllocatorProofs
open FrameAllocator

private theorem valid_frame_bounds (idx : Word) (hv : ValidFrameIndex idx = true) :
    (idx >>> (6#64)) < BITMAP_WORDS ∧
    (idx &&& (0x3f#64)) < (0x40#64) ∧
    RAM_BASE <= (RAM_BASE + (idx <<< (12#64))) ∧
    ((RAM_BASE + (idx <<< (12#64))) &&& (0xfff#64)) = (0#64) ∧
    PageAlignedOrNull (RAM_BASE + (idx <<< (12#64))) = true ∧
    ((RAM_BASE + (idx <<< (12#64))) != ALLOC_OOM) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> bv_decide

private theorem bit_or_mask_nonzero (w idx : Word) :
    ¬ (((w ||| ((1#64) <<< (idx &&& (0x3f#64)))) &&& ((1#64) <<< (idx &&& (0x3f#64)))) = (0#64)) := by
  bv_decide

private theorem bit_set_reads_nonzero (w idx : Word) :
    ¬ ((((w ||| ((1#64) <<< (idx &&& (0x3f#64)))) >>> (idx &&& (0x3f#64))) &&& (1#64)) = (0#64)) := by
  bv_decide

private theorem bit_clear_mask_zero (w idx : Word) :
    ((w &&& (~~~((1#64) <<< (idx &&& (0x3f#64))))) &&& ((1#64) <<< (idx &&& (0x3f#64)))) = (0#64) := by
  bv_decide

private theorem bit_set_then_clear_id (w idx : Word)
    (h_free : ((w >>> (idx &&& (0x3f#64))) &&& (1#64)) = (0#64)) :
    ((w ||| ((1#64) <<< (idx &&& (0x3f#64)))) &&& (~~~((1#64) <<< (idx &&& (0x3f#64))))) = w := by
  bv_decide

private theorem addr_roundtrip_idx (idx : Word) (hv : ValidFrameIndex idx = true) :
    (((RAM_BASE + (idx <<< (12#64))) - RAM_BASE) >>> (12#64)) = idx ∧
    ¬ (TOTAL_FRAMES <= idx) := by
  constructor <;> bv_decide

private theorem same_word_other_bit_preserved (w idx other : Word)
    (hv1 : ValidFrameIndex idx = true)
    (hv2 : ValidFrameIndex other = true)
    (hne : (other != idx) = true)
    (h_same_w : (other >>> (6#64)) = (idx >>> (6#64))) :
    ((((w ||| ((1#64) <<< (idx &&& (0x3f#64)))) >>> (other &&& (0x3f#64))) &&& (1#64)) == (0#64)) =
    ((((w >>> (other &&& (0x3f#64))) &&& (1#64)) == (0#64))) := by
  bv_decide

/-- Allocating an already-allocated frame returns `(ALLOC_OOM, mem)` without modifying `MemState`. -/
theorem alloc_specific_frame_oom_when_taken
    (mem : FrameAllocator.MemState) (idx : Word)
    (hv : ValidFrameIndex idx = true)
    (h_taken : is_frame_allocated mem idx = some (true, mem)) :
    alloc_specific_frame mem idx = some (ALLOC_OOM, mem) := by
  have hbnds := valid_frame_bounds idx hv
  simp_all [is_frame_allocated, alloc_specific_frame]

/-- Functional correctness of `alloc_specific_frame`:
    Allocating a free valid frame transitions `mem → mem'`, returns a non-null 4KB-aligned
    physical address `RAM_BASE + (idx <<< 12)`, and marks `idx` allocated in `mem'`. -/
theorem alloc_specific_frame_correct
    (mem : FrameAllocator.MemState) (idx : Word)
    (hv : ValidFrameIndex idx = true)
    (h_free : is_frame_allocated mem idx = some (false, mem)) :
    ∃ mem' : FrameAllocator.MemState,
      alloc_specific_frame mem idx = some (RAM_BASE + (idx <<< (12#64)), mem') ∧
      PageAlignedOrNull (RAM_BASE + (idx <<< (12#64))) = true ∧
      ((RAM_BASE + (idx <<< (12#64))) != ALLOC_OOM) = true ∧
      is_frame_allocated mem' idx = some (true, mem') := by
  rcases valid_frame_bounds idx hv with ⟨hw, hb, hge, halign, hpage, hnonzero⟩
  have hmask := bit_or_mask_nonzero (mem.frame_bitmap (idx >>> (6#64))) idx
  have hset_read := bit_set_reads_nonzero (mem.frame_bitmap (idx >>> (6#64))) idx
  refine ⟨mem.set_frame_bitmap (idx >>> (6#64)) (mem.frame_bitmap (idx >>> (6#64)) ||| ((1#64) <<< (idx &&& (0x3f#64)))), ?_, hpage, hnonzero, ?_⟩
  · simp_all [is_frame_allocated, alloc_specific_frame, set_bit_via_ref]
  · simp_all [is_frame_allocated]

/-- Frame Bitmap Non-Interference across `alloc_specific_frame`:
    Allocating `idx` (whether it succeeds or hits OOM) leaves `is_frame_allocated`
    strictly invariant for every distinct frame `other != idx`. -/
theorem alloc_specific_frame_non_interference
    (mem mem' : FrameAllocator.MemState) (idx other addr : Word) (used : Bool)
    (hv_idx : ValidFrameIndex idx = true)
    (hv_other : ValidFrameIndex other = true)
    (hne : (other != idx) = true)
    (h_alloc : alloc_specific_frame mem idx = some (addr, mem'))
    (h_before : is_frame_allocated mem other = some (used, mem)) :
    is_frame_allocated mem' other = some (used, mem') := by
  rcases valid_frame_bounds idx hv_idx with ⟨hw_i, hb_i, hge_i, halign_i, _, _⟩
  rcases valid_frame_bounds other hv_other with ⟨hw_o, hb_o, _, _, _, _⟩
  have hmask := bit_or_mask_nonzero (mem.frame_bitmap (idx >>> (6#64))) idx
  by_cases h_bit_free : (((mem.frame_bitmap (idx >>> (6#64)) >>> (idx &&& (0x3f#64))) &&& (1#64)) = (0#64))
  · have h_mem_eq : mem' = mem.set_frame_bitmap (idx >>> (6#64))
                             (mem.frame_bitmap (idx >>> (6#64)) ||| ((1#64) <<< (idx &&& (0x3f#64)))) := by
      have ha := h_alloc
      simp_all [alloc_specific_frame, set_bit_via_ref]
    by_cases h_same_w : (other >>> (6#64)) = (idx >>> (6#64))
    · have h_pres := same_word_other_bit_preserved (mem.frame_bitmap (idx >>> (6#64))) idx other hv_idx hv_other hne h_same_w
      subst h_mem_eq
      dsimp only [is_frame_allocated, MemState.set_frame_bitmap] at h_before ⊢
      have h_same_beq : ((other >>> (6#64)) == (idx >>> (6#64))) = true := beq_iff_eq.mpr h_same_w
      rw [h_same_beq]
      have h_pres_ne :
          ((((mem.frame_bitmap (idx >>> (6#64)) ||| ((1#64) <<< (idx &&& (0x3f#64)))) >>> (other &&& (0x3f#64))) &&& (1#64)) != (0#64)) =
          ((((mem.frame_bitmap (idx >>> (6#64)) >>> (other &&& (0x3f#64))) &&& (1#64)) != (0#64))) := by
        simpa [bne] using congrArg Bool.not h_pres
      simp only [↓reduceIte]
      rw [h_pres_ne, ← h_same_w]
      simpa using h_before
    · subst h_mem_eq
      have h_diff_beq : ((other >>> (6#64)) == (idx >>> (6#64))) = false :=
        beq_eq_false_iff_ne.mpr h_same_w
      dsimp only [is_frame_allocated, MemState.set_frame_bitmap] at h_before ⊢
      rw [h_diff_beq]
      simpa using h_before
  · have h_mem_eq : mem' = mem := by
      have ha := h_alloc
      simp_all [alloc_specific_frame]
    subst h_mem_eq
    exact h_before

/-- Stateful Alloc-then-Free Roundtrip & Pointwise Memory Restoration:
    Allocating a free frame `idx` and freeing the returned address restores `idx`
    to unallocated AND restores `frame_bitmap` pointwise at every word `w`. -/
theorem alloc_then_free_roundtrip
    (mem : FrameAllocator.MemState) (idx : Word)
    (hv : ValidFrameIndex idx = true)
    (h_free : is_frame_allocated mem idx = some (false, mem)) :
    ∃ addr mem' mem'',
      alloc_specific_frame mem idx = some (addr, mem') ∧
      free_frame mem' addr = some (true, mem'') ∧
      is_frame_allocated mem'' idx = some (false, mem'') ∧
      (∀ w : Word, mem''.frame_bitmap w = mem.frame_bitmap w) := by
  rcases valid_frame_bounds idx hv with ⟨hw, hb, hge, halign, _, _⟩
  rcases addr_roundtrip_idx idx hv with ⟨h_idx_rt, h_not_oob⟩
  have h_bit_zero : ((mem.frame_bitmap (idx >>> (6#64)) >>> (idx &&& (0x3f#64))) &&& (1#64)) = (0#64) := by
    have hf := h_free
    simp_all [is_frame_allocated]
  have hmask := bit_or_mask_nonzero (mem.frame_bitmap (idx >>> (6#64))) idx
  have hset_nonzero := bit_set_reads_nonzero (mem.frame_bitmap (idx >>> (6#64))) idx
  have hclr_zero := bit_clear_mask_zero (mem.frame_bitmap (idx >>> (6#64)) ||| ((1#64) <<< (idx &&& (0x3f#64)))) idx
  have hrestore := bit_set_then_clear_id (mem.frame_bitmap (idx >>> (6#64))) idx h_bit_zero
  let mem' := mem.set_frame_bitmap (idx >>> (6#64)) (mem.frame_bitmap (idx >>> (6#64)) ||| ((1#64) <<< (idx &&& (0x3f#64))))
  let mem'' := mem'.set_frame_bitmap (idx >>> (6#64)) ((mem.frame_bitmap (idx >>> (6#64)) ||| ((1#64) <<< (idx &&& (0x3f#64)))) &&& (~~~((1#64) <<< (idx &&& (0x3f#64)))))
  refine ⟨RAM_BASE + (idx <<< (12#64)), mem', mem'', ?_, ?_, ?_, ?_⟩
  · dsimp only [mem']
    simp_all [is_frame_allocated, alloc_specific_frame, set_bit_via_ref]
  · dsimp only [mem'', mem']
    simp_all [free_frame, clear_bit_via_ref]
  · dsimp only [mem'', mem']
    rw [hrestore]
    simp_all [is_frame_allocated]
  · intro w
    dsimp only [mem'', mem', MemState.set_frame_bitmap]
    rw [hrestore]
    by_cases h_eq : (w == (idx >>> (6#64))) = true
    · have hw_eq : w = (idx >>> (6#64)) := beq_iff_eq.mp h_eq
      rw [h_eq, hw_eq]
      simp
    · have h_neq : (w == (idx >>> (6#64))) = false := Bool.eq_false_iff.mpr h_eq
      rw [h_neq]
      simp

end FrameAllocatorProofs

/- =========================================================================
   Part II: Fault-Resilient Capability Vault (`CapabilityVault.MemState`)
   ========================================================================= -/

section CapabilityVaultProofs
open CapabilityVault

private theorem valid_slot_bounds (slot : Word) (hv : ValidSlot slot = true) :
    ((slot * CAP_STRIDE) + (3#64)) < (0x40#64) := by
  bv_decide

private theorem slot_stride_disjoint
    (slot_a slot_b off : Word)
    (ha : ValidSlot slot_a = true)
    (hb : ValidSlot slot_b = true)
    (hne : (slot_a != slot_b) = true)
    (hoff : off < (4#64)) :
    ((slot_b * CAP_STRIDE) + off) ≠ (slot_a * CAP_STRIDE) ∧
    ((slot_b * CAP_STRIDE) + off) ≠ ((slot_a * CAP_STRIDE) + (1#64)) ∧
    ((slot_b * CAP_STRIDE) + off) ≠ ((slot_a * CAP_STRIDE) + (2#64)) ∧
    ((slot_b * CAP_STRIDE) + off) ≠ ((slot_a * CAP_STRIDE) + (3#64)) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> bv_decide

private theorem stride_offsets_distinct (idx : Word) :
    idx ≠ (idx + (1#64)) ∧
    idx ≠ (idx + (2#64)) ∧
    idx ≠ (idx + (3#64)) ∧
    (idx + (1#64)) ≠ (idx + (2#64)) ∧
    (idx + (1#64)) ≠ (idx + (3#64)) ∧
    (idx + (2#64)) ≠ (idx + (3#64)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> bv_decide

private def storeCapQuad (m : CapabilityVault.MemState) (idx w0 w1 w2 w3 : Word) : CapabilityVault.MemState :=
  (((m.set_cap_table idx w0).set_cap_table (idx + (1#64)) w1).set_cap_table (idx + (2#64)) w2).set_cap_table (idx + (3#64)) w3

private theorem read_quad_store (m : CapabilityVault.MemState) (idx w0 w1 w2 w3 : Word) :
    (storeCapQuad m idx w0 w1 w2 w3).cap_table idx = w0 ∧
    (storeCapQuad m idx w0 w1 w2 w3).cap_table (idx + (1#64)) = w1 ∧
    (storeCapQuad m idx w0 w1 w2 w3).cap_table (idx + (2#64)) = w2 ∧
    (storeCapQuad m idx w0 w1 w2 w3).cap_table (idx + (3#64)) = w3 := by
  have hd := stride_offsets_distinct idx
  have hs :
      (idx + (1#64)) ≠ idx ∧ (idx + (2#64)) ≠ idx ∧ (idx + (3#64)) ≠ idx ∧
      (idx + (2#64)) ≠ (idx + (1#64)) ∧ (idx + (3#64)) ≠ (idx + (1#64)) ∧
      (idx + (3#64)) ≠ (idx + (2#64)) :=
    ⟨hd.1.symm, hd.2.1.symm, hd.2.2.1.symm, hd.2.2.2.1.symm, hd.2.2.2.2.1.symm, hd.2.2.2.2.2.symm⟩
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp_all [storeCapQuad, MemState.set_cap_table]

/-- Capability Slot Non-Interference across `mint_root_cap`:
    Minting a capability in `slot_a` preserves all 4 words (`0..3`) of every distinct
    capability slot `slot_b != slot_a` in `MemState.cap_table`. -/
theorem mint_root_cap_slot_isolation
    (mem mem' : CapabilityVault.MemState)
    (slot_a slot_b base size perms off : Word)
    (ha : ValidSlot slot_a = true)
    (hb : ValidSlot slot_b = true)
    (hne : (slot_a != slot_b) = true)
    (hoff : off < (4#64))
    (h_mint : mint_root_cap mem slot_a base size perms = some ((), mem')) :
    mem'.cap_table ((slot_b * CAP_STRIDE) + off) = mem.cap_table ((slot_b * CAP_STRIDE) + off) := by
  have h_bounds := valid_slot_bounds slot_a ha
  have hd := slot_stride_disjoint slot_a slot_b off ha hb hne hoff
  simp [mint_root_cap, h_bounds] at h_mint
  rw [← h_mint]
  simp_all

/-- Capability Slot Non-Interference across `attenuate_cap`:
    Attenuating `parent_slot` into `child_slot` leaves every other slot `other_slot != child_slot`
    strictly unmodified across all 4 words (`0..3`) in `MemState.cap_table`. -/
theorem attenuate_cap_slot_isolation
    (mem mem' : CapabilityVault.MemState)
    (parent_slot child_slot other_slot offset sub_size perm_mask status off : Word)
    (hc : ValidSlot child_slot = true)
    (ho : ValidSlot other_slot = true)
    (hne : (child_slot != other_slot) = true)
    (hoff : off < (4#64))
    (h_att : attenuate_cap mem parent_slot child_slot offset sub_size perm_mask = some (status, mem')) :
    mem'.cap_table ((other_slot * CAP_STRIDE) + off) = mem.cap_table ((other_slot * CAP_STRIDE) + off) := by
  rcases slot_stride_disjoint child_slot other_slot off hc ho hne hoff with ⟨hd0, hd1, hd2, hd3⟩
  dsimp only [attenuate_cap] at h_att
  iterate 10 (
    split at h_att
    · cases h_att <;> rfl
  )
  cases h_att
  simp only [MemState.set_cap_table,
    beq_eq_false_iff_ne.mpr hd0, beq_eq_false_iff_ne.mpr hd1,
    beq_eq_false_iff_ne.mpr hd2, beq_eq_false_iff_ne.mpr hd3,
    Bool.false_eq_true, ↓reduceIte]

/-- Functional correctness of Stateful `mint_root_cap` followed by `check_cap_access`:
    Any in-bounds access request whose permissions are a subset of the minted capability's
    permissions deterministically succeeds with `STATUS_OK`. -/
theorem mint_then_check_access_ok
    (mem : CapabilityVault.MemState)
    (slot base size perms req_addr req_len req_perms : Word)
    (h_slot : ValidSlot slot = true)
    (h_perms : ValidPerms perms = true)
    (h_sub_p : ((perms &&& req_perms) == req_perms) = true)
    (h_ge_base : base <= req_addr)
    (h_off_le : (req_addr - base) <= size)
    (h_len_le : req_len <= (size - (req_addr - base))) :
    ∃ mem' : CapabilityVault.MemState,
      mint_root_cap mem slot base size perms = some ((), mem') ∧
      check_cap_access mem' slot req_addr req_len req_perms = some (STATUS_OK, mem') := by
  have h_bounds := valid_slot_bounds slot h_slot
  have h_act : ¬ (((perms ||| CAP_ACTIVE_BIT) &&& CAP_ACTIVE_BIT) = (0#64)) := by bv_decide
  have h_pcheck : (((perms ||| CAP_ACTIVE_BIT) &&& CAP_PERM_MASK) &&& req_perms) = req_perms := by bv_decide
  have h_nlt_base : ¬ (req_addr < base) := by bv_decide
  have h_nlt_off : ¬ (size < (req_addr - base)) := by bv_decide
  have h_nlt_len : ¬ ((size - (req_addr - base)) < req_len) := by bv_decide
  let mem' := storeCapQuad mem (slot * CAP_STRIDE) base size (perms ||| CAP_ACTIVE_BIT)
                (compute_cap_tag base size (perms ||| CAP_ACTIVE_BIT))
  rcases read_quad_store mem (slot * CAP_STRIDE) base size (perms ||| CAP_ACTIVE_BIT)
           (compute_cap_tag base size (perms ||| CAP_ACTIVE_BIT)) with ⟨hr0, hr1, hr2, hr3⟩
  refine ⟨mem', ?_, ?_⟩
  · simp [mint_root_cap, h_bounds, mem', storeCapQuad]
  · dsimp only [check_cap_access]
    rw [hr0, hr1, hr2, hr3]
    simp [h_bounds, h_act, h_pcheck, h_nlt_base, h_nlt_off, h_nlt_len]

/-- Temporal Revocation Safety over `MemState`:
    After `revoke_cap` executes on a valid `slot`, any `check_cap_access` on `slot`
    deterministically returns `(STATUS_DENIED, mem')`. -/
theorem revoke_then_check_access_denied
    (mem : CapabilityVault.MemState)
    (slot req_addr req_len req_perms : Word)
    (h_slot : ValidSlot slot = true) :
    ∃ mem' : CapabilityVault.MemState,
      revoke_cap mem slot = some ((), mem') ∧
      check_cap_access mem' slot req_addr req_len req_perms = some (STATUS_DENIED, mem') := by
  have h_bounds := valid_slot_bounds slot h_slot
  have h_inactive : ((0#64) &&& CAP_ACTIVE_BIT) = (0#64) := by bv_decide
  let mem' := storeCapQuad mem (slot * CAP_STRIDE) (0#64) (0#64) (0#64) (compute_cap_tag (0#64) (0#64) (0#64))
  rcases read_quad_store mem (slot * CAP_STRIDE) (0#64) (0#64) (0#64) (compute_cap_tag (0#64) (0#64) (0#64))
    with ⟨hr0, hr1, hr2, hr3⟩
  refine ⟨mem', ?_, ?_⟩
  · simp [revoke_cap, h_bounds, mem', storeCapQuad]
  · dsimp only [check_cap_access]
    rw [hr0, hr1, hr2, hr3]
    simp [h_bounds, h_inactive]

/-- Stateful Single-Event Upset (SEU) Fault-Containment Theorem over `MemState`:
    After `mint_root_cap` creates an active capability in `slot`, flipping ANY single bit
    `1 <<< bit_k` (`bit_k < 64`) in ANY of the 4 capability words (`base`, `size`, `perms`, or `tag`)
    causes `check_cap_access` to deterministically trap with `STATUS_CORRUPT_FAULT` (`0xDEAD`). -/
theorem mint_then_single_bit_corrupt_traps
    (mem mem' : CapabilityVault.MemState)
    (slot base size perms req_addr req_len req_perms word_off bit_k : Word)
    (h_slot : ValidSlot slot = true)
    (h_mint : mint_root_cap mem slot base size perms = some ((), mem'))
    (h_off : word_off = 0#64 ∨ word_off = 1#64 ∨ word_off = 2#64 ∨ word_off = 3#64)
    (h_bit : bit_k < (64#64)) :
    let target_idx := (slot * CAP_STRIDE) + word_off
    let mem_fault := mem'.set_cap_table target_idx (mem'.cap_table target_idx ^^^ ((1#64) <<< bit_k))
    check_cap_access mem_fault slot req_addr req_len req_perms = some (STATUS_CORRUPT_FAULT, mem_fault) := by
  have h_bounds := valid_slot_bounds slot h_slot
  have h_bit_prop : (bit_k < 64#64) = true := by simp [h_bit]
  have h_mint' := h_mint
  simp [mint_root_cap, h_bounds] at h_mint'
  have h_quad : mem' = storeCapQuad mem (slot * CAP_STRIDE) base size (perms ||| CAP_ACTIVE_BIT)
                         (compute_cap_tag base size (perms ||| CAP_ACTIVE_BIT)) := by
    simpa [storeCapQuad] using h_mint'.symm
  rcases read_quad_store mem (slot * CAP_STRIDE) base size (perms ||| CAP_ACTIVE_BIT)
           (compute_cap_tag base size (perms ||| CAP_ACTIVE_BIT)) with ⟨hr0, hr1, hr2, hr3⟩
  rw [← h_quad] at hr0 hr1 hr2 hr3
  have hd := stride_offsets_distinct (slot * CAP_STRIDE)
  have hs :
      ((slot * CAP_STRIDE) + (1#64)) ≠ (slot * CAP_STRIDE) ∧
      ((slot * CAP_STRIDE) + (2#64)) ≠ (slot * CAP_STRIDE) ∧
      ((slot * CAP_STRIDE) + (3#64)) ≠ (slot * CAP_STRIDE) ∧
      ((slot * CAP_STRIDE) + (2#64)) ≠ ((slot * CAP_STRIDE) + (1#64)) ∧
      ((slot * CAP_STRIDE) + (3#64)) ≠ ((slot * CAP_STRIDE) + (1#64)) ∧
      ((slot * CAP_STRIDE) + (3#64)) ≠ ((slot * CAP_STRIDE) + (2#64)) :=
    ⟨hd.1.symm, hd.2.1.symm, hd.2.2.1.symm, hd.2.2.2.1.symm, hd.2.2.2.2.1.symm, hd.2.2.2.2.2.symm⟩
  intro target_idx mem_fault
  rcases h_off with rfl | rfl | rfl | rfl
  · -- Word 0 (`base`) corrupted by `1 <<< bit_k`
    have hidx0 : (slot * CAP_STRIDE) + (0#64) = (slot * CAP_STRIDE) := by bv_decide
    have h_det := Zensin.FaultResilience.detect_1bit_flip_in_base base size (perms ||| CAP_ACTIVE_BIT) bit_k h_bit_prop
    have h_ne : compute_cap_tag base size (perms ||| CAP_ACTIVE_BIT) ≠
                compute_cap_tag (base ^^^ ((1#64) <<< bit_k)) size (perms ||| CAP_ACTIVE_BIT) :=
      Ne.symm (by simpa using h_det)
    dsimp only [check_cap_access, mem_fault, target_idx]
    rw [hidx0]
    simp_all [MemState.set_cap_table]
  · -- Word 1 (`size`) corrupted by `1 <<< bit_k`
    have h_det := Zensin.FaultResilience.detect_1bit_flip_in_size base size (perms ||| CAP_ACTIVE_BIT) bit_k h_bit_prop
    have h_ne : compute_cap_tag base size (perms ||| CAP_ACTIVE_BIT) ≠
                compute_cap_tag base (size ^^^ ((1#64) <<< bit_k)) (perms ||| CAP_ACTIVE_BIT) :=
      Ne.symm (by simpa using h_det)
    dsimp only [check_cap_access, mem_fault, target_idx]
    simp_all [MemState.set_cap_table]
  · -- Word 2 (`raw_perms`) corrupted by `1 <<< bit_k`
    have h_det := Zensin.FaultResilience.detect_1bit_flip_in_perms base size (perms ||| CAP_ACTIVE_BIT) bit_k h_bit_prop
    have h_ne : compute_cap_tag base size (perms ||| CAP_ACTIVE_BIT) ≠
                compute_cap_tag base size ((perms ||| CAP_ACTIVE_BIT) ^^^ ((1#64) <<< bit_k)) :=
      Ne.symm (by simpa using h_det)
    dsimp only [check_cap_access, mem_fault, target_idx]
    simp_all [MemState.set_cap_table]
  · -- Word 3 (`tag`) corrupted by `1 <<< bit_k`
    have h_det := Zensin.FaultResilience.detect_1bit_flip_in_tag base size (perms ||| CAP_ACTIVE_BIT) bit_k h_bit_prop
    have h_ne : (compute_cap_tag base size (perms ||| CAP_ACTIVE_BIT) ^^^ ((1#64) <<< bit_k)) ≠
                compute_cap_tag base size (perms ||| CAP_ACTIVE_BIT) := by
      simpa using h_det
    dsimp only [check_cap_access, mem_fault, target_idx]
    simp_all [MemState.set_cap_table]

end CapabilityVaultProofs

end Zensin.StatefulProofs
