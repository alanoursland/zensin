/- Authored Functional Correctness, Non-Interference, and Roundtrip Theorems
   for `examples/frame_allocator.zs` over `Gen.FrameAllocator.MemState`.
   Checked in under `proofs/`; routine `must` and UB obligations are auto-discharged
   in `build/lean/Gate/FrameAllocatorGate.lean` via `zs_discharge_or`. -/

import Std.Tactic.BVDecide
import Gen.FrameAllocator

namespace Proofs.FrameAllocator
open Gen.FrameAllocator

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
    (mem : Gen.FrameAllocator.MemState) (idx : Word)
    (hv : ValidFrameIndex idx = true)
    (h_taken : is_frame_allocated mem idx = some (true, mem)) :
    alloc_specific_frame mem idx = some (ALLOC_OOM, mem) := by
  have hbnds := valid_frame_bounds idx hv
  simp_all [is_frame_allocated, alloc_specific_frame]

/-- Functional correctness of `alloc_specific_frame`:
    Allocating a free valid frame transitions `mem → mem'`, returns a non-null 4KB-aligned
    physical address `RAM_BASE + (idx <<< 12)`, and marks `idx` allocated in `mem'`. -/
theorem alloc_specific_frame_correct
    (mem : Gen.FrameAllocator.MemState) (idx : Word)
    (hv : ValidFrameIndex idx = true)
    (h_free : is_frame_allocated mem idx = some (false, mem)) :
    ∃ mem' : Gen.FrameAllocator.MemState,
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
    (mem mem' : Gen.FrameAllocator.MemState) (idx other addr : Word) (used : Bool)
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
    (mem : Gen.FrameAllocator.MemState) (idx : Word)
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

end Proofs.FrameAllocator
