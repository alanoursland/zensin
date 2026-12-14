/- Hardware Single-Event-Upset (SEU) / 1-Bit Corruption Detection Theorem in Lean 4.
   Formalizes the fault-detection property of `CapabilityVault.compute_cap_tag`:
   Flipping any single bit `1 <<< k` (`k < 64`) in `base`, `size`, `raw_perms`, or `tag`
   deterministically breaks tag equality (`corrupted_tag != compute_cap_tag ...`),
   guaranteeing 0% silent single-bit privilege escalation. -/

import Std.Tactic.BVDecide
import Zensin.Generated.CapabilityVault

namespace Zensin.FaultResilience
open CapabilityVault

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

end Zensin.FaultResilience
