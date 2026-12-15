/- Authored RISC-V SV39 `satp` / Leaf PTE Bitfield Lens Laws and ASID Address-Space
   Spatial Isolation Theorems for `examples/sv39_mmu_grown.zs` over `Gen.Sv39MmuGrown`.
   Checked in under `proofs/`; routine `must` and UB obligations are auto-discharged
   in `build/lean/Gate/Sv39MmuGrownGate.lean` via `zs_discharge_or`. -/

import Std.Tactic.BVDecide
import Gen.Sv39MmuGrown

namespace Proofs.Sv39MmuGrown
open Gen.Sv39MmuGrown

/-- `satp` Bitfield Lens Non-Interference & Roundtrip Law:
    Packing `(ppn, asid, SV39_MODE_VAL)` into a 64-bit RISC-V `satp` CSR word preserves all
    three bitfields orthogonally without cross-field bit bleed. -/
theorem satp_csr_pack_unpack_roundtrip (base ppn asid : Word)
    (hPpn : SatpCsr_ppn_Fits ppn = true)
    (hAsid : SatpCsr_asid_Fits asid = true) :
    let w := SatpCsr_set_mode (SatpCsr_set_asid (SatpCsr_set_ppn base ppn) asid) SV39_MODE_VAL
    SatpCsr_get_ppn w = ppn ∧
    SatpCsr_get_asid w = asid ∧
    SatpCsr_get_mode w = SV39_MODE_VAL := by
  dsimp only [SatpCsr_set_mode, SatpCsr_set_asid, SatpCsr_set_ppn,
    SatpCsr_get_ppn, SatpCsr_get_asid, SatpCsr_get_mode]
  refine ⟨?_, ?_, ?_⟩ <;> bv_decide

/-- SV39 Leaf PTE Permission & PPN Lens Orthogonality + W^X Preservation:
    Updating `ppn` and setting `valid = 1` on a leaf PTE preserves existing `read`, `write`,
    and `exec` bits untouched (never introducing a W+X violation) and roundtrips `ppn`. -/
theorem sv39_leaf_ppn_update_preserves_wx_and_perms (pte ppn : Word)
    (hPpn : Sv39Leaf_ppn_Fits ppn = true) :
    let pte' := Sv39Leaf_set_valid (Sv39Leaf_set_ppn pte ppn) (1#64)
    Sv39Leaf_get_valid pte' = (1#64) ∧
    Sv39Leaf_get_ppn pte' = ppn ∧
    Sv39Leaf_get_read pte' = Sv39Leaf_get_read pte ∧
    Sv39Leaf_get_write pte' = Sv39Leaf_get_write pte ∧
    Sv39Leaf_get_exec pte' = Sv39Leaf_get_exec pte := by
  dsimp only [Sv39Leaf_set_valid, Sv39Leaf_set_ppn,
    Sv39Leaf_get_valid, Sv39Leaf_get_ppn, Sv39Leaf_get_read,
    Sv39Leaf_get_write, Sv39Leaf_get_exec]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> bv_decide

private theorem asid_row_bounds_and_fits (slot root_pa : Word)
    (hRow : AsidTable_Row slot = true)
    (hPa : PageAligned4K root_pa = true) :
    SatpCsr_ppn_Fits (root_pa >>> (12#64)) = true ∧
    SatpCsr_asid_Fits slot = true ∧
    (slot * (4#64)) < (0x40#64) ∧
    ((slot * (4#64)) + (1#64)) < (0x40#64) ∧
    ((slot * (4#64)) + (2#64)) < (0x40#64) ∧
    ((slot * (4#64)) + (3#64)) < (0x40#64) ∧
    ((root_pa >>> (12#64)) <<< (12#64)) = root_pa := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> bv_decide

private theorem asid_row_offsets_ne (slot : Word) :
    (slot * (4#64)) ≠ ((slot * (4#64)) + (1#64)) ∧
    (slot * (4#64)) ≠ ((slot * (4#64)) + (2#64)) ∧
    ((slot * (4#64)) + (1#64)) ≠ ((slot * (4#64)) + (2#64)) := by
  refine ⟨?_, ?_, ?_⟩ <;> bv_decide

private theorem distinct_asid_rows_disjoint (slot other off : Word)
    (hSlot : AsidTable_Row slot = true)
    (hOther : AsidTable_Row other = true)
    (hNe : (other != slot) = true)
    (hOff : off < (4#64)) :
    let bS := slot * (4#64)
    let cellO := (other * (4#64)) + off
    cellO ≠ bS ∧
    cellO ≠ (bS + (1#64)) ∧
    cellO ≠ (bS + (2#64)) ∧
    cellO ≠ (bS + (3#64)) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩ <;> bv_decide

/-- Stateful Address-Space Registration & ASID Spatial Non-Interference Theorem:
    Registering `(slot, root_pa)` constructs an SV39 mode-8 `satp` value whose decoded PPN
    recovers `root_pa` bit-for-bit, marks `slot` active, caches `root_pa` and `satp`, and
    leaves every distinct ASID row `other != slot` strictly untouched. -/
theorem register_address_space_correct_and_isolated
    (mem : Gen.Sv39MmuGrown.MemState) (slot root_pa : Word)
    (hRow : AsidTable_Row slot = true)
    (hPa : PageAligned4K root_pa = true) :
    ∃ (satp : Word) (mem' : Gen.Sv39MmuGrown.MemState),
      register_address_space mem slot root_pa = some (satp, mem') ∧
      SatpCsr_get_mode satp = SV39_MODE_VAL ∧
      SatpCsr_get_asid satp = slot ∧
      (SatpCsr_get_ppn satp <<< (12#64)) = root_pa ∧
      AsidTable_get_active mem' slot = some (1#64, mem') ∧
      AsidTable_get_root_pt_pa mem' slot = some (root_pa, mem') ∧
      AsidTable_get_satp_cached mem' slot = some (satp, mem') ∧
      (∀ (other off : Word),
        AsidTable_Row other = true →
        (other != slot) = true →
        off < (4#64) →
        mem'.AsidTable_mem ((other * (4#64)) + off) =
          mem.AsidTable_mem ((other * (4#64)) + off)) := by
  rcases asid_row_bounds_and_fits slot root_pa hRow hPa with
    ⟨hPpnFits, hAsidFits, hB0, hB1, hB2, _, hPaRT⟩
  rcases asid_row_offsets_ne slot with ⟨h01, h02, h12⟩
  rcases satp_csr_pack_unpack_roundtrip (0#64) (root_pa >>> (12#64)) slot hPpnFits hAsidFits with
    ⟨hGetPpn, hGetAsid, hGetMode⟩
  dsimp only [register_address_space, AsidTable_set_active,
    AsidTable_set_root_pt_pa, AsidTable_set_satp_cached]
  simp only [hPpnFits, hAsidFits, hB0, hB1, hB2,
    decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  refine ⟨_, _, rfl, hGetMode, hGetAsid, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hGetPpn]; exact hPaRT
  · simp [AsidTable_get_active, hB0, h01, h02]
  · simp [AsidTable_get_root_pt_pa, hB1, h12]
  · simp [AsidTable_get_satp_cached, hB2]
  · intro other off hOther hNe hOff
    rcases distinct_asid_rows_disjoint slot other off hRow hOther hNe hOff with
      ⟨hD0, hD1, hD2, _⟩
    simp [MemState.set_AsidTable_mem, hD0, hD1, hD2]

/-- Stateful TLB Shootdown `MemRef` Lens Theorem:
    `record_tlb_shootdown` increments `tlb_flushes` for `slot` by `1` through its `#`/`@`
    `MemRef` lens while leaving all other columns of `slot` and all other ASID rows untouched. -/
theorem record_tlb_shootdown_increments_and_isolates
    (mem : Gen.Sv39MmuGrown.MemState) (slot : Word)
    (hRow : AsidTable_Row slot = true) :
    ∃ (cnt : Word) (mem' : Gen.Sv39MmuGrown.MemState),
      record_tlb_shootdown mem slot = some (cnt, mem') ∧
      cnt = mem.AsidTable_mem ((slot * (4#64)) + (3#64)) + (1#64) ∧
      AsidTable_get_tlb_flushes mem' slot = some (cnt, mem') ∧
      (∀ (other off : Word),
        AsidTable_Row other = true →
        (other != slot) = true →
        off < (4#64) →
        mem'.AsidTable_mem ((other * (4#64)) + off) =
          mem.AsidTable_mem ((other * (4#64)) + off)) := by
  have hB3 : ((slot * (4#64)) + (3#64)) < (0x40#64) := by revert hRow; bv_decide
  dsimp only [record_tlb_shootdown, AsidTable_ref_tlb_flushes]
  simp only [hB3, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    MemState.ref_AsidTable_mem]
  refine ⟨_, _, rfl, ?_, ?_, ?_⟩
  · simp
  · simp [AsidTable_get_tlb_flushes, hB3]
  · intro other off hOther hNe hOff
    rcases distinct_asid_rows_disjoint slot other off hRow hOther hNe hOff with
      ⟨_, _, _, hD3⟩
    simp [MemState.set_AsidTable_mem, hD3]

end Proofs.Sv39MmuGrown
