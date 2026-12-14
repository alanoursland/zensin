/- Authored Slot-Isolation, Temporal-Revocation, and Single-Event-Upset (SEU)
   Fault-Containment Theorems for `examples/capability_vault.zs`.
   Checked in under `proofs/`; routine `must` and UB obligations are auto-discharged
   in `build/lean/Gate/CapabilityVaultGate.lean` via `zs_discharge_or`. -/

import Std.Tactic.BVDecide
import Gen.CapabilityVault

namespace Proofs.CapabilityVault
open Gen.CapabilityVault

/- =========================================================================
   Part I: Pure 64-Bit Tag 1-Bit SEU Corruption Detection
   ========================================================================= -/

/-- Any single-bit flip `1 <<< k` (`k < 64`) in `base` breaks `compute_cap_tag` integrity. -/
theorem detect_1bit_flip_in_base :
    ∀ (base size raw_perms k : Word),
      (k < 64#64) = true →
      ((compute_cap_tag (base ^^^ (1#64 <<< k)) size raw_perms) !=
       (compute_cap_tag base size raw_perms)) = true := by
  intros
  bv_decide

/-- Any single-bit flip `1 <<< k` (`k < 64`) in `size` breaks `compute_cap_tag` integrity. -/
theorem detect_1bit_flip_in_size :
    ∀ (base size raw_perms k : Word),
      (k < 64#64) = true →
      ((compute_cap_tag base (size ^^^ (1#64 <<< k)) raw_perms) !=
       (compute_cap_tag base size raw_perms)) = true := by
  intros
  bv_decide

/-- Any single-bit flip `1 <<< k` (`k < 64`) in `raw_perms` (e.g. Rowhammer flipping W or X bit!)
    breaks `compute_cap_tag` integrity. -/
theorem detect_1bit_flip_in_perms :
    ∀ (base size raw_perms k : Word),
      (k < 64#64) = true →
      ((compute_cap_tag base size (raw_perms ^^^ (1#64 <<< k))) !=
       (compute_cap_tag base size raw_perms)) = true := by
  intros
  bv_decide

/-- Any single-bit flip `1 <<< k` (`k < 64`) in `tag` itself breaks integrity verification. -/
theorem detect_1bit_flip_in_tag :
    ∀ (base size raw_perms k : Word),
      (k < 64#64) = true →
      (((compute_cap_tag base size raw_perms) ^^^ (1#64 <<< k)) !=
       (compute_cap_tag base size raw_perms)) = true := by
  intros
  bv_decide

/- =========================================================================
   Part II: Stateful `MemState` Slot Isolation, Revocation & Fault Trapping
   ========================================================================= -/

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

private def storeCapQuad (m : Gen.CapabilityVault.MemState) (idx w0 w1 w2 w3 : Word) : Gen.CapabilityVault.MemState :=
  (((m.set_cap_table idx w0).set_cap_table (idx + (1#64)) w1).set_cap_table (idx + (2#64)) w2).set_cap_table (idx + (3#64)) w3

private theorem read_quad_store (m : Gen.CapabilityVault.MemState) (idx w0 w1 w2 w3 : Word) :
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
    (mem mem' : Gen.CapabilityVault.MemState)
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
    (mem mem' : Gen.CapabilityVault.MemState)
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
    (mem : Gen.CapabilityVault.MemState)
    (slot base size perms req_addr req_len req_perms : Word)
    (h_slot : ValidSlot slot = true)
    (h_perms : ValidPerms perms = true)
    (h_sub_p : ((perms &&& req_perms) == req_perms) = true)
    (h_ge_base : base <= req_addr)
    (h_off_le : (req_addr - base) <= size)
    (h_len_le : req_len <= (size - (req_addr - base))) :
    ∃ mem' : Gen.CapabilityVault.MemState,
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
    (mem : Gen.CapabilityVault.MemState)
    (slot req_addr req_len req_perms : Word)
    (h_slot : ValidSlot slot = true) :
    ∃ mem' : Gen.CapabilityVault.MemState,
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
    (mem mem' : Gen.CapabilityVault.MemState)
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
  · have hidx0 : (slot * CAP_STRIDE) + (0#64) = (slot * CAP_STRIDE) := by bv_decide
    have h_det := detect_1bit_flip_in_base base size (perms ||| CAP_ACTIVE_BIT) bit_k h_bit_prop
    have h_ne : compute_cap_tag base size (perms ||| CAP_ACTIVE_BIT) ≠
                compute_cap_tag (base ^^^ ((1#64) <<< bit_k)) size (perms ||| CAP_ACTIVE_BIT) :=
      Ne.symm (by simpa using h_det)
    dsimp only [check_cap_access, mem_fault, target_idx]
    rw [hidx0]
    simp_all [MemState.set_cap_table]
  · have h_det := detect_1bit_flip_in_size base size (perms ||| CAP_ACTIVE_BIT) bit_k h_bit_prop
    have h_ne : compute_cap_tag base size (perms ||| CAP_ACTIVE_BIT) ≠
                compute_cap_tag base (size ^^^ ((1#64) <<< bit_k)) (perms ||| CAP_ACTIVE_BIT) :=
      Ne.symm (by simpa using h_det)
    dsimp only [check_cap_access, mem_fault, target_idx]
    simp_all [MemState.set_cap_table]
  · have h_det := detect_1bit_flip_in_perms base size (perms ||| CAP_ACTIVE_BIT) bit_k h_bit_prop
    have h_ne : compute_cap_tag base size (perms ||| CAP_ACTIVE_BIT) ≠
                compute_cap_tag base size ((perms ||| CAP_ACTIVE_BIT) ^^^ ((1#64) <<< bit_k)) :=
      Ne.symm (by simpa using h_det)
    dsimp only [check_cap_access, mem_fault, target_idx]
    simp_all [MemState.set_cap_table]
  · have h_det := detect_1bit_flip_in_tag base size (perms ||| CAP_ACTIVE_BIT) bit_k h_bit_prop
    have h_ne : (compute_cap_tag base size (perms ||| CAP_ACTIVE_BIT) ^^^ ((1#64) <<< bit_k)) ≠
                compute_cap_tag base size (perms ||| CAP_ACTIVE_BIT) := by
      simpa using h_det
    dsimp only [check_cap_access, mem_fault, target_idx]
    simp_all [MemState.set_cap_table]

end Proofs.CapabilityVault
