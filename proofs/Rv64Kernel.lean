import Gen.Rv64Kernel
import SecdedEcc

namespace Proofs.Rv64Kernel
open Gen.Rv64Kernel

/-- Any one flipped bit in the sealed badge/rights word is scrubbed before
    the ordinary authenticated dispatch. Its exact result is propagated and
    even a denied send leaves the plaintext field cleared. -/
theorem dispatch_after_single_flip (ext : ExtEnv) (m : MemState)
    (caller memSlot addr slot payload d b : Word)
    (hd : ValidData57 d = true) (hb : b < 64)
    (hsealed : m.ep_caps (slot * CAP_STRIDE + 2#64) = 0#64)
    (hflip : m.ecc_vault slot = secded_encode d ^^^ (1#64 <<< b)) :
    let idx := slot * CAP_STRIDE + 2#64
    let clean := (m.set_ecc_vault slot (secded_encode d)).set_ep_caps idx d
    let ready := clean.set_ecc_stats 1 (m.ecc_stats 1 + 1)
    dispatch_sealed_ipc ext m caller memSlot addr slot payload =
      match dispatch_verified_syscall_ipc ext ready caller memSlot addr 1 slot payload with
      | none => none
      | some (status, next) => some (status, next.set_ep_caps idx 0) := by
  have h : ((parity64 (m.ecc_vault slot) == 1#64) &&
          ((m.ecc_vault slot ^^^ (1#64 <<< secded_syndrome (m.ecc_vault slot))) == secded_encode d) &&
          (gather_64_to_57 (m.ecc_vault slot ^^^ (1#64 <<< secded_syndrome (m.ecc_vault slot))) == d)) = true := by
    rw [hflip]
    exact SecdedEcc.secded_heals_any_1bit_flip d b hd (by simpa using hb)
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hp, hc⟩, hg⟩ := h
  rw [hc] at hg
  have bound : ∀ x : Word, secded_syndrome x < 64#64 := by
    intro x
    unfold secded_syndrome
    bv_decide
  simp only [dispatch_sealed_ipc, hsealed, vault_read_and_heal, hp, hc, hg, bound,
    decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- A double error fails before the trap or IPC code runs. Only the
    uncorrectable-error counter changes, and the capability stays sealed. -/
theorem dispatch_double_flip_fails_closed (ext : ExtEnv) (m : MemState)
    (caller memSlot addr slot payload d i j : Word)
    (hd : ValidData57 d = true) (hi : i < 64) (hj : j < 64) (hne : i ≠ j)
    (hsealed : m.ep_caps (slot * CAP_STRIDE + 2#64) = 0#64)
    (hflip : m.ecc_vault slot = (secded_encode d ^^^ (1#64 <<< i)) ^^^ (1#64 <<< j)) :
    dispatch_sealed_ipc ext m caller memSlot addr slot payload =
      some (STATUS_CORRUPT_FAULT, m.set_ecc_stats 2 (m.ecc_stats 2 + 1)) := by
  have h : ((parity64 (m.ecc_vault slot) == 0#64) &&
          (secded_syndrome (m.ecc_vault slot) != 0#64)) = true := by
    rw [hflip]
    exact SecdedEcc.secded_detects_any_2bit_flip d i j hd (by simpa using hi)
      (by simpa using hj) (by simpa using hne)
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h
  have same : m.set_ep_caps (slot * CAP_STRIDE + 2#64) 0#64 = m := by
    have f : (fun x => if x == slot * CAP_STRIDE + 2#64 then 0#64 else m.ep_caps x) = m.ep_caps := by
      funext x
      by_cases he : x = slot * CAP_STRIDE + 2#64 <;> simp [he, hsealed]
    simp only [MemState.set_ep_caps, f]
  simp only [dispatch_sealed_ipc, hsealed, vault_read_and_heal, MemState.ref_ep_caps, same]
  simp [h.1, h.2]

end Proofs.Rv64Kernel
