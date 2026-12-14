/- Auto-generated Lean 4 formal model and proof obligations for `TrapDispatch`.
   Every `must(...)`, contract boundary, and UB-safety check in `.zs` becomes
   an explicit Lean 4 theorem obligation below. -/

namespace TrapDispatch

abbrev Word := BitVec 64

abbrev SYS_ADD : Word := (0#64)
abbrev SYS_XOR : Word := (1#64)
abbrev SYS_CLAMP_SUB : Word := (2#64)

/- Contiguous memory state record -/
structure MemState where
  syscall_stats : Word → Word

abbrev sys_add (a : Word) (b : Word) : Word :=
  (a + b)

abbrev sys_xor (a : Word) (b : Word) : Word :=
  (a ^^^ b)

abbrev sys_clamp_sub (a : Word) (b : Word) : Word :=
  if (b <= a) = true then
    (a - b)
  else
    (0#64)

/- =========================================================================
   Extracted Proof Obligations (`must`, Preconditions, Postconditions, UB-Free)
   ========================================================================= -/

/-- [RETURN_POSTCOND] at 22:9: Postcondition 'res <= a' at return -/
abbrev sys_clamp_sub_ob_0_Prop : Prop :=
  ∀ (a : Word) (b : Word) (h0 : ((b <= a) = true)),
    (((a - b) <= a) = true)

/-- [RETURN_POSTCOND] at 24:9: Postcondition 'res <= a' at return -/
abbrev sys_clamp_sub_ob_1_Prop : Prop :=
  ∀ (a : Word) (b : Word) (h0 : ((!(b <= a)) = true)),
    (((0#64) <= a) = true)

/-- [UB_BOUNDS] at 42:36: Index in bounds '0 < 4' for 'syscall_stats' -/
abbrev dispatch_syscall_ob_0_Prop : Prop :=
  ∀ (sysno : Word) (h0 : ((sysno == SYS_ADD) = true)),
    (((0#64) < (4#64)) = true)

/-- [UB_BOUNDS] at 45:36: Index in bounds '1 < 4' for 'syscall_stats' -/
abbrev dispatch_syscall_ob_1_Prop : Prop :=
  ∀ (sysno : Word) (h0 : ((!(sysno == SYS_ADD)) = true)) (h1 : ((sysno == SYS_XOR) = true)),
    (((1#64) < (4#64)) = true)

/-- [UB_BOUNDS] at 48:36: Index in bounds '2 < 4' for 'syscall_stats' -/
abbrev dispatch_syscall_ob_2_Prop : Prop :=
  ∀ (sysno : Word) (h0 : ((!(sysno == SYS_ADD)) = true)) (h1 : ((!(sysno == SYS_XOR)) = true)) (h2 : ((sysno == SYS_CLAMP_SUB) = true)),
    (((2#64) < (4#64)) = true)

/-- [UB_BOUNDS] at 50:36: Index in bounds '3 < 4' for 'syscall_stats' -/
abbrev dispatch_syscall_ob_3_Prop : Prop :=
  ∀ (sysno : Word) (h0 : ((!(sysno == SYS_ADD)) = true)) (h1 : ((!(sysno == SYS_XOR)) = true)) (h2 : ((!(sysno == SYS_CLAMP_SUB)) = true)),
    (((3#64) < (4#64)) = true)

/-- Complete module proof gate: every obligation must be inhabited without `sorry`. -/
structure ProofSuite : Prop where
  sys_clamp_sub_ob_0_holds : sys_clamp_sub_ob_0_Prop
  sys_clamp_sub_ob_1_holds : sys_clamp_sub_ob_1_Prop
  dispatch_syscall_ob_0_holds : dispatch_syscall_ob_0_Prop
  dispatch_syscall_ob_1_holds : dispatch_syscall_ob_1_Prop
  dispatch_syscall_ob_2_holds : dispatch_syscall_ob_2_Prop
  dispatch_syscall_ob_3_holds : dispatch_syscall_ob_3_Prop

end TrapDispatch
