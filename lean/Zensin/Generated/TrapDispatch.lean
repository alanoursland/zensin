/- Auto-generated Lean 4 formal model, stateful semantics, and proof obligations for `TrapDispatch`.
   Every `must(...)`, contract boundary, and UB-safety check in `.zs` becomes
   an explicit Lean 4 theorem obligation below. -/

namespace TrapDispatch

set_option linter.unusedVariables false

abbrev Word := BitVec 64

/-- First-class functional lens for Zs `#` / `@` references (`u64#`). -/
structure MemRef (M : Type) (α : Type) where
  get : M → α
  set : M → α → M

/-- Structured control-flow outcome for join-points and fuel-bounded loops. -/
inductive ExecStep (R : Type) (S : Type) where
  | next : S → ExecStep R S
  | done : R → ExecStep R S

abbrev SYS_ADD : Word := (0#64)
abbrev SYS_XOR : Word := (1#64)
abbrev SYS_CLAMP_SUB : Word := (2#64)

/-- Contiguous module memory state record. -/
structure MemState where
  syscall_stats : Word → Word
  _cells : Nat → Word := fun _ => (0#64)
  _next_cell : Nat := 0

@[simp] def MemState.set_syscall_stats (m : MemState) (idx : Word) (val : Word) : MemState :=
  { m with syscall_stats := fun i => if i == idx then val else m.syscall_stats i }

@[simp] def MemState.ref_syscall_stats (idx : Word) : MemRef MemState Word :=
  { get := fun m => m.syscall_stats idx, set := fun m v => m.set_syscall_stats idx v }

abbrev sys_add (a : Word) (b : Word) : Word :=
  (a + b)

abbrev sys_xor (a : Word) (b : Word) : Word :=
  (a ^^^ b)

abbrev sys_clamp_sub (a : Word) (b : Word) : Word :=
  if (b <= a) = true then
    (a - b)
  else
    (0#64)

def bump_counter (mem : MemState) (counter_ptr : (MemRef MemState Word)) : Option (Unit × MemState) :=
  let mem : MemState := (counter_ptr).set mem (((counter_ptr).get mem) + (1#64))
  some ((), mem)

def apply_twice (mem : MemState) (handler : (MemState → Word → Word → Option (Word × MemState))) (seed : Word) (arg : Word) (out_ref : (MemRef MemState Word)) : Option (Unit × MemState) :=
  match (handler) mem seed arg with
  | none => none
  | some (__ires_0, mem) =>
    let step1 : Word := __ires_0
    match (handler) mem step1 arg with
    | none => none
    | some (__ires_1, mem) =>
      let step2 : Word := __ires_1
      let mem : MemState := (out_ref).set mem step2
      some ((), mem)

def dispatch_syscall (mem : MemState) (sysno : Word) (arg0 : Word) (arg1 : Word) : Option (Word × MemState) :=
  let handler : (MemState → Word → Word → Option (Word × MemState)) := (fun _ _ _ => none)
  match (
    if (sysno == SYS_ADD) = true then
      let handler : (MemState → Word → Word → Option (Word × MemState)) := (fun (m : MemState) (__a0 : Word) (__a1 : Word) => some (sys_add __a0 __a1, m))
      match bump_counter mem (MemState.ref_syscall_stats (0#64)) with
      | none => none
      | some ((), mem) =>
        some (ExecStep.next (mem, handler))
    else
      if (sysno == SYS_XOR) = true then
        let handler : (MemState → Word → Word → Option (Word × MemState)) := (fun (m : MemState) (__a0 : Word) (__a1 : Word) => some (sys_xor __a0 __a1, m))
        match bump_counter mem (MemState.ref_syscall_stats (1#64)) with
        | none => none
        | some ((), mem) =>
          some (ExecStep.next (mem, handler))
      else
        if (sysno == SYS_CLAMP_SUB) = true then
          let handler : (MemState → Word → Word → Option (Word × MemState)) := (fun (m : MemState) (__a0 : Word) (__a1 : Word) => some (sys_clamp_sub __a0 __a1, m))
          match bump_counter mem (MemState.ref_syscall_stats (2#64)) with
          | none => none
          | some ((), mem) =>
            some (ExecStep.next (mem, handler))
        else
          match bump_counter mem (MemState.ref_syscall_stats (3#64)) with
          | none => none
          | some ((), mem) =>
            some (ExecStep.done ((0xffffffffffffffff#64), mem))
  ) with
  | none => none
  | some (ExecStep.done __ret) => some __ret
  | some (ExecStep.next (mem, handler)) =>
    let acc_cell : Nat := mem._next_cell
    let acc_ref : MemRef MemState Word :=
      { get := fun m => m._cells acc_cell
      , set := fun m v => { m with _cells := fun k => if k == acc_cell then v else m._cells k } }
    let mem : MemState := { (acc_ref.set mem (0#64)) with _next_cell := acc_cell + 1 }
    let acc_ptr : (MemRef MemState Word) := acc_ref
    match (handler) mem arg0 arg1 with
    | none => none
    | some (__ires_0, mem) =>
      let mem : MemState := (acc_ptr).set mem __ires_0
      some ((acc_ref.get mem), mem)

/- =========================================================================
   Extracted Proof Obligations (`must`, Preconditions, Postconditions, UB-Free)
   ========================================================================= -/

/-- [RETURN_POSTCOND] at 22:9: Postcondition 'res <= a' at return -/
abbrev sys_clamp_sub_ob_0_Prop : Prop :=
  ∀ (a : Word) (b : Word),
    ((b <= a) = true) → (((a - b) <= a) = true)

/-- [RETURN_POSTCOND] at 24:9: Postcondition 'res <= a' at return -/
abbrev sys_clamp_sub_ob_1_Prop : Prop :=
  ∀ (a : Word) (b : Word),
    ((!(b <= a)) = true) → (((0#64) <= a) = true)

/-- [UB_BOUNDS] at 42:36: Index in bounds '0 < 4' for 'syscall_stats' -/
abbrev dispatch_syscall_ob_0_Prop : Prop :=
  ∀ (sysno : Word),
    ((sysno == SYS_ADD) = true) → (((0#64) < (4#64)) = true)

/-- [UB_BOUNDS] at 45:36: Index in bounds '1 < 4' for 'syscall_stats' -/
abbrev dispatch_syscall_ob_1_Prop : Prop :=
  ∀ (sysno : Word),
    ((!(sysno == SYS_ADD)) = true) → ((sysno == SYS_XOR) = true) → (((1#64) < (4#64)) = true)

/-- [UB_BOUNDS] at 48:36: Index in bounds '2 < 4' for 'syscall_stats' -/
abbrev dispatch_syscall_ob_2_Prop : Prop :=
  ∀ (sysno : Word),
    ((!(sysno == SYS_ADD)) = true) → ((!(sysno == SYS_XOR)) = true) → ((sysno == SYS_CLAMP_SUB) = true) → (((2#64) < (4#64)) = true)

/-- [UB_BOUNDS] at 50:36: Index in bounds '3 < 4' for 'syscall_stats' -/
abbrev dispatch_syscall_ob_3_Prop : Prop :=
  ∀ (sysno : Word),
    ((!(sysno == SYS_ADD)) = true) → ((!(sysno == SYS_XOR)) = true) → ((!(sysno == SYS_CLAMP_SUB)) = true) → (((3#64) < (4#64)) = true)

/-- Complete module proof gate: every obligation must be inhabited without `sorry`. -/
structure ProofSuite : Prop where
  sys_clamp_sub_ob_0_holds : sys_clamp_sub_ob_0_Prop
  sys_clamp_sub_ob_1_holds : sys_clamp_sub_ob_1_Prop
  dispatch_syscall_ob_0_holds : dispatch_syscall_ob_0_Prop
  dispatch_syscall_ob_1_holds : dispatch_syscall_ob_1_Prop
  dispatch_syscall_ob_2_holds : dispatch_syscall_ob_2_Prop
  dispatch_syscall_ob_3_holds : dispatch_syscall_ob_3_Prop

end TrapDispatch
