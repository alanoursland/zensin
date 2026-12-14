/- Auto-generated Lean 4 formal model, stateful semantics, and proof obligations for `CfiGlitchGuard`.
   Every `must(...)`, contract boundary, and UB-safety check in `.zs` becomes
   an explicit Lean 4 theorem obligation below. -/

namespace CfiGlitchGuard

set_option linter.unusedVariables false

abbrev Word := BitVec 64

/-- First-class functional lens for Zs `#` / `@` references (`u64#`). -/
structure MemRef (M : Type) (α : Type) where
  get : M → α
  set : M → α → M

abbrev CFI_SEED : Word := (0x5a00000000000000#64)
abbrev CFI_STEP_DOM : Word := (0xf000000000000000#64)
abbrev CFI_STEP_RIGHTS : Word := (0xf00000000000000#64)
abbrev CFI_STEP_EPOCH : Word := (0xa00000000000000#64)
abbrev CFI_EXPECTED_COMMIT_SIG : Word := (0xaf00000000000000#64)
abbrev AUTH_GRANTED_TOKEN : Word := (0xa5c3f0965a3c0f69#64)
abbrev AUTH_DENIED_CLEAN : Word := (0x5a3c0f69a5c3f096#64)
abbrev AUTH_GLITCH_TRAP : Word := (0xdead#64)

/-- Contiguous module memory state record. -/
structure MemState where
  glitch_trap_counter : Word → Word

@[simp] def MemState.set_glitch_trap_counter (m : MemState) (idx : Word) (val : Word) : MemState :=
  { m with glitch_trap_counter := fun i => if i == idx then val else m.glitch_trap_counter i }

@[simp] def MemState.ref_glitch_trap_counter (idx : Word) : MemRef MemState Word :=
  { get := fun m => m.glitch_trap_counter idx, set := fun m v => m.set_glitch_trap_counter idx v }

abbrev ValidDom32 (d : Word) : Bool :=
  ((d >>> (0x20#64)) == (0#64))

abbrev ValidRights4 (r : Word) : Bool :=
  ((r != (0#64)) && (r <= (15#64)))

abbrev ValidEpoch16 (e : Word) : Bool :=
  ((e >>> (0x10#64)) == (0#64))

def authorize_privileged_op (mem : MemState) (caller_dom : Word) (target_dom : Word) (held_rights : Word) (req_rights : Word) (cap_epoch : Word) (active_epoch : Word) : Option (Word × MemState) :=
  let sig : Word := CFI_SEED
  let dom_err : Word := (caller_dom ^^^ target_dom)
  let sig : Word := ((sig ^^^ CFI_STEP_DOM) ^^^ dom_err)
  if (dom_err != (0#64)) = true then
    some (AUTH_DENIED_CLEAN, mem)
  else
    let rights_err : Word := (req_rights &&& (~~~held_rights))
    let sig : Word := ((sig ^^^ CFI_STEP_RIGHTS) ^^^ (rights_err <<< (0x20#64)))
    if (rights_err != (0#64)) = true then
      some (AUTH_DENIED_CLEAN, mem)
    else
      let epoch_err : Word := (cap_epoch ^^^ active_epoch)
      let sig : Word := ((sig ^^^ CFI_STEP_EPOCH) ^^^ (epoch_err <<< (0x28#64)))
      if (epoch_err != (0#64)) = true then
        some (AUTH_DENIED_CLEAN, mem)
      else
        if (sig != CFI_EXPECTED_COMMIT_SIG) = true then
          let mem : MemState := mem.set_glitch_trap_counter (0#64) ((mem.glitch_trap_counter (0#64)) + (1#64))
          some (AUTH_GLITCH_TRAP, mem)
        else
          if !((caller_dom == target_dom) = true) then none else
          if !(((req_rights &&& (~~~held_rights)) == (0#64)) = true) then none else
          if !((cap_epoch == active_epoch) = true) then none else
          some (AUTH_GRANTED_TOKEN, mem)

def authorize_under_triple_branch_skip_glitch (mem : MemState) (caller_dom : Word) (target_dom : Word) (held_rights : Word) (req_rights : Word) (cap_epoch : Word) (active_epoch : Word) : Option (Word × MemState) :=
  let sig0 : Word := CFI_SEED
  let dom_err : Word := (caller_dom ^^^ target_dom)
  let sig1 : Word := ((sig0 ^^^ CFI_STEP_DOM) ^^^ dom_err)
  let rights_err : Word := (req_rights &&& (~~~held_rights))
  let sig2 : Word := ((sig1 ^^^ CFI_STEP_RIGHTS) ^^^ (rights_err <<< (0x20#64)))
  let epoch_err : Word := (cap_epoch ^^^ active_epoch)
  let sig_final : Word := ((sig2 ^^^ CFI_STEP_EPOCH) ^^^ (epoch_err <<< (0x28#64)))
  if (sig_final != CFI_EXPECTED_COMMIT_SIG) = true then
    let mem : MemState := mem.set_glitch_trap_counter (0#64) ((mem.glitch_trap_counter (0#64)) + (1#64))
    some (AUTH_GLITCH_TRAP, mem)
  else
    if !((caller_dom == target_dom) = true) then none else
    if !(((req_rights &&& (~~~held_rights)) == (0#64)) = true) then none else
    if !((cap_epoch == active_epoch) = true) then none else
    some (AUTH_GRANTED_TOKEN, mem)

/- =========================================================================
   Extracted Proof Obligations (`must`, Preconditions, Postconditions, UB-Free)
   ========================================================================= -/

/-- [UB_SHIFT] at 62:49: Shift amount < 64 in 'rights_err << 32' -/
abbrev authorize_privileged_op_ob_0_Prop : Prop :=
  ∀ (caller_dom : Word) (target_dom : Word) (held_rights : Word) (req_rights : Word) (cap_epoch : Word) (active_epoch : Word) (dom_err : Word) (rights_err : Word),
    ((ValidDom32 caller_dom) = true) → ((ValidDom32 target_dom) = true) → ((ValidRights4 held_rights) = true) → ((ValidRights4 req_rights) = true) → ((ValidEpoch16 cap_epoch) = true) → ((ValidEpoch16 active_epoch) = true) → ((dom_err == (caller_dom ^^^ target_dom)) = true) → ((!(dom_err != (0#64))) = true) → ((rights_err == (req_rights &&& (~~~held_rights))) = true) → (((0x20#64) < (0x40#64)) = true)

/-- [UB_SHIFT] at 69:47: Shift amount < 64 in 'epoch_err << 40' -/
abbrev authorize_privileged_op_ob_1_Prop : Prop :=
  ∀ (caller_dom : Word) (target_dom : Word) (held_rights : Word) (req_rights : Word) (cap_epoch : Word) (active_epoch : Word) (dom_err : Word) (rights_err : Word) (epoch_err : Word),
    ((ValidDom32 caller_dom) = true) → ((ValidDom32 target_dom) = true) → ((ValidRights4 held_rights) = true) → ((ValidRights4 req_rights) = true) → ((ValidEpoch16 cap_epoch) = true) → ((ValidEpoch16 active_epoch) = true) → ((dom_err == (caller_dom ^^^ target_dom)) = true) → ((!(dom_err != (0#64))) = true) → ((rights_err == (req_rights &&& (~~~held_rights))) = true) → ((!(rights_err != (0#64))) = true) → ((epoch_err == (cap_epoch ^^^ active_epoch)) = true) → (((0x28#64) < (0x40#64)) = true)

/-- [UB_BOUNDS] at 76:28: Index in bounds '0 < 1' for 'glitch_trap_counter' -/
abbrev authorize_privileged_op_ob_2_Prop : Prop :=
  ∀ (caller_dom : Word) (target_dom : Word) (held_rights : Word) (req_rights : Word) (cap_epoch : Word) (active_epoch : Word) (sig : Word) (dom_err : Word) (rights_err : Word) (epoch_err : Word),
    ((ValidDom32 caller_dom) = true) → ((ValidDom32 target_dom) = true) → ((ValidRights4 held_rights) = true) → ((ValidRights4 req_rights) = true) → ((ValidEpoch16 cap_epoch) = true) → ((ValidEpoch16 active_epoch) = true) → ((dom_err == (caller_dom ^^^ target_dom)) = true) → ((!(dom_err != (0#64))) = true) → ((rights_err == (req_rights &&& (~~~held_rights))) = true) → ((!(rights_err != (0#64))) = true) → ((epoch_err == (cap_epoch ^^^ active_epoch)) = true) → ((!(epoch_err != (0#64))) = true) → ((sig != CFI_EXPECTED_COMMIT_SIG) = true) → (((0#64) < (1#64)) = true)

/-- [UB_BOUNDS] at 76:53: Index in bounds '0 < 1' for 'glitch_trap_counter' -/
abbrev authorize_privileged_op_ob_3_Prop : Prop :=
  ∀ (caller_dom : Word) (target_dom : Word) (held_rights : Word) (req_rights : Word) (cap_epoch : Word) (active_epoch : Word) (sig : Word) (dom_err : Word) (rights_err : Word) (epoch_err : Word),
    ((ValidDom32 caller_dom) = true) → ((ValidDom32 target_dom) = true) → ((ValidRights4 held_rights) = true) → ((ValidRights4 req_rights) = true) → ((ValidEpoch16 cap_epoch) = true) → ((ValidEpoch16 active_epoch) = true) → ((dom_err == (caller_dom ^^^ target_dom)) = true) → ((!(dom_err != (0#64))) = true) → ((rights_err == (req_rights &&& (~~~held_rights))) = true) → ((!(rights_err != (0#64))) = true) → ((epoch_err == (cap_epoch ^^^ active_epoch)) = true) → ((!(epoch_err != (0#64))) = true) → ((sig != CFI_EXPECTED_COMMIT_SIG) = true) → (((0#64) < (1#64)) = true)

/-- [INTERNAL_MUST] at 80:5: Assertion 'must(caller_dom == target_dom)' -/
abbrev authorize_privileged_op_ob_4_Prop : Prop :=
  ∀ (caller_dom : Word) (target_dom : Word) (held_rights : Word) (req_rights : Word) (cap_epoch : Word) (active_epoch : Word) (sig : Word) (dom_err : Word) (rights_err : Word) (epoch_err : Word),
    ((ValidDom32 caller_dom) = true) → ((ValidDom32 target_dom) = true) → ((ValidRights4 held_rights) = true) → ((ValidRights4 req_rights) = true) → ((ValidEpoch16 cap_epoch) = true) → ((ValidEpoch16 active_epoch) = true) → ((dom_err == (caller_dom ^^^ target_dom)) = true) → ((!(dom_err != (0#64))) = true) → ((rights_err == (req_rights &&& (~~~held_rights))) = true) → ((!(rights_err != (0#64))) = true) → ((epoch_err == (cap_epoch ^^^ active_epoch)) = true) → ((!(epoch_err != (0#64))) = true) → ((!(sig != CFI_EXPECTED_COMMIT_SIG)) = true) → ((caller_dom == target_dom) = true)

/-- [INTERNAL_MUST] at 81:5: Assertion 'must(req_rights & ~held_rights == 0)' -/
abbrev authorize_privileged_op_ob_5_Prop : Prop :=
  ∀ (caller_dom : Word) (target_dom : Word) (held_rights : Word) (req_rights : Word) (cap_epoch : Word) (active_epoch : Word) (sig : Word) (dom_err : Word) (rights_err : Word) (epoch_err : Word),
    ((ValidDom32 caller_dom) = true) → ((ValidDom32 target_dom) = true) → ((ValidRights4 held_rights) = true) → ((ValidRights4 req_rights) = true) → ((ValidEpoch16 cap_epoch) = true) → ((ValidEpoch16 active_epoch) = true) → ((dom_err == (caller_dom ^^^ target_dom)) = true) → ((!(dom_err != (0#64))) = true) → ((rights_err == (req_rights &&& (~~~held_rights))) = true) → ((!(rights_err != (0#64))) = true) → ((epoch_err == (cap_epoch ^^^ active_epoch)) = true) → ((!(epoch_err != (0#64))) = true) → ((!(sig != CFI_EXPECTED_COMMIT_SIG)) = true) → ((caller_dom == target_dom) = true) → (((req_rights &&& (~~~held_rights)) == (0#64)) = true)

/-- [INTERNAL_MUST] at 82:5: Assertion 'must(cap_epoch == active_epoch)' -/
abbrev authorize_privileged_op_ob_6_Prop : Prop :=
  ∀ (caller_dom : Word) (target_dom : Word) (held_rights : Word) (req_rights : Word) (cap_epoch : Word) (active_epoch : Word) (sig : Word) (dom_err : Word) (rights_err : Word) (epoch_err : Word),
    ((ValidDom32 caller_dom) = true) → ((ValidDom32 target_dom) = true) → ((ValidRights4 held_rights) = true) → ((ValidRights4 req_rights) = true) → ((ValidEpoch16 cap_epoch) = true) → ((ValidEpoch16 active_epoch) = true) → ((dom_err == (caller_dom ^^^ target_dom)) = true) → ((!(dom_err != (0#64))) = true) → ((rights_err == (req_rights &&& (~~~held_rights))) = true) → ((!(rights_err != (0#64))) = true) → ((epoch_err == (cap_epoch ^^^ active_epoch)) = true) → ((!(epoch_err != (0#64))) = true) → ((!(sig != CFI_EXPECTED_COMMIT_SIG)) = true) → ((caller_dom == target_dom) = true) → (((req_rights &&& (~~~held_rights)) == (0#64)) = true) → ((cap_epoch == active_epoch) = true)

/-- [UB_SHIFT] at 102:55: Shift amount < 64 in 'rights_err << 32' -/
abbrev authorize_under_triple_branch_skip_glitch_ob_0_Prop : Prop :=
  ∀ (caller_dom : Word) (target_dom : Word) (held_rights : Word) (req_rights : Word) (cap_epoch : Word) (active_epoch : Word) (sig0 : Word) (dom_err : Word) (sig1 : Word) (rights_err : Word),
    ((ValidDom32 caller_dom) = true) → ((ValidDom32 target_dom) = true) → ((ValidRights4 held_rights) = true) → ((ValidRights4 req_rights) = true) → ((ValidEpoch16 cap_epoch) = true) → ((ValidEpoch16 active_epoch) = true) → ((sig0 == CFI_SEED) = true) → ((dom_err == (caller_dom ^^^ target_dom)) = true) → ((sig1 == ((sig0 ^^^ CFI_STEP_DOM) ^^^ dom_err)) = true) → ((rights_err == (req_rights &&& (~~~held_rights))) = true) → (((0x20#64) < (0x40#64)) = true)

/-- [UB_SHIFT] at 105:58: Shift amount < 64 in 'epoch_err << 40' -/
abbrev authorize_under_triple_branch_skip_glitch_ob_1_Prop : Prop :=
  ∀ (caller_dom : Word) (target_dom : Word) (held_rights : Word) (req_rights : Word) (cap_epoch : Word) (active_epoch : Word) (sig0 : Word) (dom_err : Word) (sig1 : Word) (rights_err : Word) (sig2 : Word) (epoch_err : Word),
    ((ValidDom32 caller_dom) = true) → ((ValidDom32 target_dom) = true) → ((ValidRights4 held_rights) = true) → ((ValidRights4 req_rights) = true) → ((ValidEpoch16 cap_epoch) = true) → ((ValidEpoch16 active_epoch) = true) → ((sig0 == CFI_SEED) = true) → ((dom_err == (caller_dom ^^^ target_dom)) = true) → ((sig1 == ((sig0 ^^^ CFI_STEP_DOM) ^^^ dom_err)) = true) → ((rights_err == (req_rights &&& (~~~held_rights))) = true) → ((sig2 == ((sig1 ^^^ CFI_STEP_RIGHTS) ^^^ (rights_err <<< (0x20#64)))) = true) → ((epoch_err == (cap_epoch ^^^ active_epoch)) = true) → (((0x28#64) < (0x40#64)) = true)

/-- [UB_BOUNDS] at 108:28: Index in bounds '0 < 1' for 'glitch_trap_counter' -/
abbrev authorize_under_triple_branch_skip_glitch_ob_2_Prop : Prop :=
  ∀ (caller_dom : Word) (target_dom : Word) (held_rights : Word) (req_rights : Word) (cap_epoch : Word) (active_epoch : Word) (sig0 : Word) (dom_err : Word) (sig1 : Word) (rights_err : Word) (sig2 : Word) (epoch_err : Word) (sig_final : Word),
    ((ValidDom32 caller_dom) = true) → ((ValidDom32 target_dom) = true) → ((ValidRights4 held_rights) = true) → ((ValidRights4 req_rights) = true) → ((ValidEpoch16 cap_epoch) = true) → ((ValidEpoch16 active_epoch) = true) → ((sig0 == CFI_SEED) = true) → ((dom_err == (caller_dom ^^^ target_dom)) = true) → ((sig1 == ((sig0 ^^^ CFI_STEP_DOM) ^^^ dom_err)) = true) → ((rights_err == (req_rights &&& (~~~held_rights))) = true) → ((sig2 == ((sig1 ^^^ CFI_STEP_RIGHTS) ^^^ (rights_err <<< (0x20#64)))) = true) → ((epoch_err == (cap_epoch ^^^ active_epoch)) = true) → ((sig_final == ((sig2 ^^^ CFI_STEP_EPOCH) ^^^ (epoch_err <<< (0x28#64)))) = true) → ((sig_final != CFI_EXPECTED_COMMIT_SIG) = true) → (((0#64) < (1#64)) = true)

/-- [UB_BOUNDS] at 108:53: Index in bounds '0 < 1' for 'glitch_trap_counter' -/
abbrev authorize_under_triple_branch_skip_glitch_ob_3_Prop : Prop :=
  ∀ (caller_dom : Word) (target_dom : Word) (held_rights : Word) (req_rights : Word) (cap_epoch : Word) (active_epoch : Word) (sig0 : Word) (dom_err : Word) (sig1 : Word) (rights_err : Word) (sig2 : Word) (epoch_err : Word) (sig_final : Word),
    ((ValidDom32 caller_dom) = true) → ((ValidDom32 target_dom) = true) → ((ValidRights4 held_rights) = true) → ((ValidRights4 req_rights) = true) → ((ValidEpoch16 cap_epoch) = true) → ((ValidEpoch16 active_epoch) = true) → ((sig0 == CFI_SEED) = true) → ((dom_err == (caller_dom ^^^ target_dom)) = true) → ((sig1 == ((sig0 ^^^ CFI_STEP_DOM) ^^^ dom_err)) = true) → ((rights_err == (req_rights &&& (~~~held_rights))) = true) → ((sig2 == ((sig1 ^^^ CFI_STEP_RIGHTS) ^^^ (rights_err <<< (0x20#64)))) = true) → ((epoch_err == (cap_epoch ^^^ active_epoch)) = true) → ((sig_final == ((sig2 ^^^ CFI_STEP_EPOCH) ^^^ (epoch_err <<< (0x28#64)))) = true) → ((sig_final != CFI_EXPECTED_COMMIT_SIG) = true) → (((0#64) < (1#64)) = true)

/-- [INTERNAL_MUST] at 113:5: Assertion 'must(caller_dom == target_dom)' -/
abbrev authorize_under_triple_branch_skip_glitch_ob_4_Prop : Prop :=
  ∀ (caller_dom : Word) (target_dom : Word) (held_rights : Word) (req_rights : Word) (cap_epoch : Word) (active_epoch : Word) (sig0 : Word) (dom_err : Word) (sig1 : Word) (rights_err : Word) (sig2 : Word) (epoch_err : Word) (sig_final : Word),
    ((ValidDom32 caller_dom) = true) → ((ValidDom32 target_dom) = true) → ((ValidRights4 held_rights) = true) → ((ValidRights4 req_rights) = true) → ((ValidEpoch16 cap_epoch) = true) → ((ValidEpoch16 active_epoch) = true) → ((sig0 == CFI_SEED) = true) → ((dom_err == (caller_dom ^^^ target_dom)) = true) → ((sig1 == ((sig0 ^^^ CFI_STEP_DOM) ^^^ dom_err)) = true) → ((rights_err == (req_rights &&& (~~~held_rights))) = true) → ((sig2 == ((sig1 ^^^ CFI_STEP_RIGHTS) ^^^ (rights_err <<< (0x20#64)))) = true) → ((epoch_err == (cap_epoch ^^^ active_epoch)) = true) → ((sig_final == ((sig2 ^^^ CFI_STEP_EPOCH) ^^^ (epoch_err <<< (0x28#64)))) = true) → ((!(sig_final != CFI_EXPECTED_COMMIT_SIG)) = true) → ((caller_dom == target_dom) = true)

/-- [INTERNAL_MUST] at 114:5: Assertion 'must(req_rights & ~held_rights == 0)' -/
abbrev authorize_under_triple_branch_skip_glitch_ob_5_Prop : Prop :=
  ∀ (caller_dom : Word) (target_dom : Word) (held_rights : Word) (req_rights : Word) (cap_epoch : Word) (active_epoch : Word) (sig0 : Word) (dom_err : Word) (sig1 : Word) (rights_err : Word) (sig2 : Word) (epoch_err : Word) (sig_final : Word),
    ((ValidDom32 caller_dom) = true) → ((ValidDom32 target_dom) = true) → ((ValidRights4 held_rights) = true) → ((ValidRights4 req_rights) = true) → ((ValidEpoch16 cap_epoch) = true) → ((ValidEpoch16 active_epoch) = true) → ((sig0 == CFI_SEED) = true) → ((dom_err == (caller_dom ^^^ target_dom)) = true) → ((sig1 == ((sig0 ^^^ CFI_STEP_DOM) ^^^ dom_err)) = true) → ((rights_err == (req_rights &&& (~~~held_rights))) = true) → ((sig2 == ((sig1 ^^^ CFI_STEP_RIGHTS) ^^^ (rights_err <<< (0x20#64)))) = true) → ((epoch_err == (cap_epoch ^^^ active_epoch)) = true) → ((sig_final == ((sig2 ^^^ CFI_STEP_EPOCH) ^^^ (epoch_err <<< (0x28#64)))) = true) → ((!(sig_final != CFI_EXPECTED_COMMIT_SIG)) = true) → ((caller_dom == target_dom) = true) → (((req_rights &&& (~~~held_rights)) == (0#64)) = true)

/-- [INTERNAL_MUST] at 115:5: Assertion 'must(cap_epoch == active_epoch)' -/
abbrev authorize_under_triple_branch_skip_glitch_ob_6_Prop : Prop :=
  ∀ (caller_dom : Word) (target_dom : Word) (held_rights : Word) (req_rights : Word) (cap_epoch : Word) (active_epoch : Word) (sig0 : Word) (dom_err : Word) (sig1 : Word) (rights_err : Word) (sig2 : Word) (epoch_err : Word) (sig_final : Word),
    ((ValidDom32 caller_dom) = true) → ((ValidDom32 target_dom) = true) → ((ValidRights4 held_rights) = true) → ((ValidRights4 req_rights) = true) → ((ValidEpoch16 cap_epoch) = true) → ((ValidEpoch16 active_epoch) = true) → ((sig0 == CFI_SEED) = true) → ((dom_err == (caller_dom ^^^ target_dom)) = true) → ((sig1 == ((sig0 ^^^ CFI_STEP_DOM) ^^^ dom_err)) = true) → ((rights_err == (req_rights &&& (~~~held_rights))) = true) → ((sig2 == ((sig1 ^^^ CFI_STEP_RIGHTS) ^^^ (rights_err <<< (0x20#64)))) = true) → ((epoch_err == (cap_epoch ^^^ active_epoch)) = true) → ((sig_final == ((sig2 ^^^ CFI_STEP_EPOCH) ^^^ (epoch_err <<< (0x28#64)))) = true) → ((!(sig_final != CFI_EXPECTED_COMMIT_SIG)) = true) → ((caller_dom == target_dom) = true) → (((req_rights &&& (~~~held_rights)) == (0#64)) = true) → ((cap_epoch == active_epoch) = true)

/-- Complete module proof gate: every obligation must be inhabited without `sorry`. -/
structure ProofSuite : Prop where
  authorize_privileged_op_ob_0_holds : authorize_privileged_op_ob_0_Prop
  authorize_privileged_op_ob_1_holds : authorize_privileged_op_ob_1_Prop
  authorize_privileged_op_ob_2_holds : authorize_privileged_op_ob_2_Prop
  authorize_privileged_op_ob_3_holds : authorize_privileged_op_ob_3_Prop
  authorize_privileged_op_ob_4_holds : authorize_privileged_op_ob_4_Prop
  authorize_privileged_op_ob_5_holds : authorize_privileged_op_ob_5_Prop
  authorize_privileged_op_ob_6_holds : authorize_privileged_op_ob_6_Prop
  authorize_under_triple_branch_skip_glitch_ob_0_holds : authorize_under_triple_branch_skip_glitch_ob_0_Prop
  authorize_under_triple_branch_skip_glitch_ob_1_holds : authorize_under_triple_branch_skip_glitch_ob_1_Prop
  authorize_under_triple_branch_skip_glitch_ob_2_holds : authorize_under_triple_branch_skip_glitch_ob_2_Prop
  authorize_under_triple_branch_skip_glitch_ob_3_holds : authorize_under_triple_branch_skip_glitch_ob_3_Prop
  authorize_under_triple_branch_skip_glitch_ob_4_holds : authorize_under_triple_branch_skip_glitch_ob_4_Prop
  authorize_under_triple_branch_skip_glitch_ob_5_holds : authorize_under_triple_branch_skip_glitch_ob_5_Prop
  authorize_under_triple_branch_skip_glitch_ob_6_holds : authorize_under_triple_branch_skip_glitch_ob_6_Prop

end CfiGlitchGuard
