/- Universal Lean 4 Bit-Vector Proof of Triple-Branch-Skip Voltage-Glitch Resilience
   (`examples/cfi_glitch_guard.zs`).
   Proves that the bit-sliced control-flow signature `sig_final` in `Gen.CfiGlitchGuard`
   is an exact 64-bit bijection with full authorization validity:
     `sig_final == CFI_EXPECTED_COMMIT_SIG`
       ↔ `(caller_dom == target_dom) ∧ ((req_rights &&& ~~~held_rights) == 0) ∧ (cap_epoch == active_epoch)`
   even if physical voltage/laser fault injection skips ALL THREE early-exit branch guards! -/

import Std.Tactic.BVDecide
import Gen.CfiGlitchGuard

namespace Proofs.CfiGlitchGuard
open Gen.CfiGlitchGuard

theorem cfi_signature_bijection_under_triple_branch_skip :
    ∀ (caller_dom target_dom held_rights req_rights cap_epoch active_epoch : Word),
      (ValidDom32 caller_dom) = true →
      (ValidDom32 target_dom) = true →
      (ValidRights4 held_rights) = true →
      (ValidRights4 req_rights) = true →
      (ValidEpoch16 cap_epoch) = true →
      (ValidEpoch16 active_epoch) = true →
      let dom_err := caller_dom ^^^ target_dom
      let rights_err := req_rights &&& (~~~held_rights)
      let epoch_err := cap_epoch ^^^ active_epoch
      let sig1 := (CFI_SEED ^^^ CFI_STEP_DOM) ^^^ dom_err
      let sig2 := (sig1 ^^^ CFI_STEP_RIGHTS) ^^^ (rights_err <<< 32#64)
      let sig_final := (sig2 ^^^ CFI_STEP_EPOCH) ^^^ (epoch_err <<< 40#64)
      (sig_final == CFI_EXPECTED_COMMIT_SIG) =
        ((caller_dom == target_dom) &&
         ((req_rights &&& (~~~held_rights)) == 0#64) &&
         (cap_epoch == active_epoch)) := by
  intros
  bv_decide

end Proofs.CfiGlitchGuard
