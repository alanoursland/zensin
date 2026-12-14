/- Auto-generated Lean 4 formal model, stateful semantics, and proof obligations for `PageAlign`.
   Every `must(...)`, contract boundary, and UB-safety check in `.zs` becomes
   an explicit Lean 4 theorem obligation below. -/

namespace PageAlign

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

abbrev PAGE_SIZE : Word := (0x1000#64)
abbrev PAGE_MASK : Word := (0xfff#64)
abbrev MAX_ALIGNABLE_ADDR : Word := (0xfffffffffffff000#64)
abbrev PTE_VALID : Word := (1#64)
abbrev PTE_READ : Word := (2#64)
abbrev PTE_WRITE : Word := (4#64)
abbrev PTE_EXEC : Word := (8#64)

/-- Contiguous module memory state record. -/
structure MemState where
  _unit : Unit := ()

abbrev NonZero (x : Word) : Bool :=
  (x != (0#64))

abbrev PowerOfTwo (x : Word) : Bool :=
  ((x != (0#64)) && ((x &&& (x - (1#64))) == (0#64)))

abbrev PageAligned (addr : Word) : Bool :=
  ((addr != (0#64)) && ((addr &&& PAGE_MASK) == (0#64)))

abbrev ValidRwxFlags (flags : Word) : Bool :=
  ((flags <= (15#64)) && (!(((flags &&& PTE_WRITE) != (0#64)) && ((flags &&& PTE_EXEC) != (0#64)))))

def align_down_4k (mem : MemState) (addr : Word) : Option (Word × MemState) :=
  let res : Word := (addr &&& (~~~PAGE_MASK))
  if !((PageAligned res) = true) then none else
  some (res, mem)

def align_up_4k (mem : MemState) (addr : Word) : Option (Word × MemState) :=
  let bumped : Word := (addr + PAGE_MASK)
  let res : Word := (bumped &&& (~~~PAGE_MASK))
  if !((PageAligned res) = true) then none else
  some (res, mem)

abbrev encode_sv39_pte (phys_frame : Word) (flags : Word) : Word :=
  let ppn := (phys_frame >>> (12#64))
  let entry := (((ppn <<< (10#64)) ||| flags) ||| PTE_VALID)
  entry

def decode_sv39_phys (mem : MemState) (pte : Word) : Option (Word × MemState) :=
  let ppn : Word := ((pte >>> (10#64)) &&& (0xfffffffffff#64))
  let addr : Word := (ppn <<< (12#64))
  if !((PageAligned addr) = true) then none else
  some (addr, mem)

def classify_access_tier (mem : MemState) (level : Word) : Option (Word × MemState) :=
  let out : Word := (0#64)
  match (
    if (level == (0#64)) = true then
      let out : Word := (1#64)
      some (ExecStep.next (mem, out))
    else
      if (level == (1#64)) = true then
        let out : Word := (3#64)
        some (ExecStep.next (mem, out))
      else
        if (level == (2#64)) = true then
          let out : Word := (7#64)
          some (ExecStep.next (mem, out))
        else
          none
  ) with
  | none => none
  | some (ExecStep.done __ret) => some __ret
  | some (ExecStep.next (mem, out)) =>
    some (out, mem)

/- =========================================================================
   Extracted Proof Obligations (`must`, Preconditions, Postconditions, UB-Free)
   ========================================================================= -/

/-- [INTERNAL_MUST] at 38:5: Assertion 'must(PageAligned(res))' -/
abbrev align_down_4k_ob_0_Prop : Prop :=
  ∀ (addr : Word) (res : Word),
    ((PAGE_SIZE <= addr) = true) → ((res == (addr &&& (~~~PAGE_MASK))) = true) → ((PageAligned res) = true)

/-- [RETURN_POSTCOND] at 39:5: Postcondition 'PageAligned(aligned)' at return -/
abbrev align_down_4k_ob_1_Prop : Prop :=
  ∀ (addr : Word) (res : Word),
    ((PAGE_SIZE <= addr) = true) → ((res == (addr &&& (~~~PAGE_MASK))) = true) → ((PageAligned res) = true) → ((PageAligned res) = true)

/-- [RETURN_POSTCOND] at 39:5: Postcondition 'aligned <= addr' at return -/
abbrev align_down_4k_ob_2_Prop : Prop :=
  ∀ (addr : Word) (res : Word),
    ((PAGE_SIZE <= addr) = true) → ((res == (addr &&& (~~~PAGE_MASK))) = true) → ((PageAligned res) = true) → ((res <= addr) = true)

/-- [INTERNAL_MUST] at 51:5: Assertion 'must(PageAligned(res))' -/
abbrev align_up_4k_ob_0_Prop : Prop :=
  ∀ (addr : Word) (bumped : Word) (res : Word),
    ((addr != (0#64)) = true) → ((addr <= MAX_ALIGNABLE_ADDR) = true) → ((bumped == (addr + PAGE_MASK)) = true) → ((res == (bumped &&& (~~~PAGE_MASK))) = true) → ((PageAligned res) = true)

/-- [RETURN_POSTCOND] at 52:5: Postcondition 'PageAligned(aligned)' at return -/
abbrev align_up_4k_ob_1_Prop : Prop :=
  ∀ (addr : Word) (bumped : Word) (res : Word),
    ((addr != (0#64)) = true) → ((addr <= MAX_ALIGNABLE_ADDR) = true) → ((bumped == (addr + PAGE_MASK)) = true) → ((res == (bumped &&& (~~~PAGE_MASK))) = true) → ((PageAligned res) = true) → ((PageAligned res) = true)

/-- [RETURN_POSTCOND] at 52:5: Postcondition 'aligned >= addr' at return -/
abbrev align_up_4k_ob_2_Prop : Prop :=
  ∀ (addr : Word) (bumped : Word) (res : Word),
    ((addr != (0#64)) = true) → ((addr <= MAX_ALIGNABLE_ADDR) = true) → ((bumped == (addr + PAGE_MASK)) = true) → ((res == (bumped &&& (~~~PAGE_MASK))) = true) → ((PageAligned res) = true) → ((addr <= res) = true)

/-- [UB_SHIFT] at 60:26: Shift amount < 64 in 'phys_frame >> 12' -/
abbrev encode_sv39_pte_ob_0_Prop : Prop :=
  ∀ (phys_frame : Word) (flags : Word),
    ((PageAligned phys_frame) = true) → ((ValidRwxFlags flags) = true) → (((phys_frame >>> (0x38#64)) == (0#64)) = true) → (((12#64) < (0x40#64)) = true)

/-- [UB_SHIFT] at 61:22: Shift amount < 64 in 'ppn << 10' -/
abbrev encode_sv39_pte_ob_1_Prop : Prop :=
  ∀ (phys_frame : Word) (flags : Word) (ppn : Word),
    ((PageAligned phys_frame) = true) → ((ValidRwxFlags flags) = true) → (((phys_frame >>> (0x38#64)) == (0#64)) = true) → ((ppn == (phys_frame >>> (12#64))) = true) → (((10#64) < (0x40#64)) = true)

/-- [INTERNAL_MUST] at 62:5: Assertion 'must(entry & PTE_VALID != 0)' -/
abbrev encode_sv39_pte_ob_2_Prop : Prop :=
  ∀ (phys_frame : Word) (flags : Word) (ppn : Word) (entry : Word),
    ((PageAligned phys_frame) = true) → ((ValidRwxFlags flags) = true) → (((phys_frame >>> (0x38#64)) == (0#64)) = true) → ((ppn == (phys_frame >>> (12#64))) = true) → ((entry == (((ppn <<< (10#64)) ||| flags) ||| PTE_VALID)) = true) → (((entry &&& PTE_VALID) != (0#64)) = true)

/-- [INTERNAL_MUST] at 64:5: Assertion 'must(!(entry & PTE_WRITE != 0 && entry & PTE_EXEC != 0))' -/
abbrev encode_sv39_pte_ob_3_Prop : Prop :=
  ∀ (phys_frame : Word) (flags : Word) (ppn : Word) (entry : Word),
    ((PageAligned phys_frame) = true) → ((ValidRwxFlags flags) = true) → (((phys_frame >>> (0x38#64)) == (0#64)) = true) → ((ppn == (phys_frame >>> (12#64))) = true) → ((entry == (((ppn <<< (10#64)) ||| flags) ||| PTE_VALID)) = true) → (((entry &&& PTE_VALID) != (0#64)) = true) → ((!(((entry &&& PTE_WRITE) != (0#64)) && ((entry &&& PTE_EXEC) != (0#64)))) = true)

/-- [UB_SHIFT] at 75:20: Shift amount < 64 in 'pte >> 10' -/
abbrev decode_sv39_phys_ob_0_Prop : Prop :=
  ∀ (pte : Word),
    (((pte &&& PTE_VALID) != (0#64)) = true) → (((pte >>> (10#64)) != (0#64)) = true) → ((((pte >>> (10#64)) >>> (0x2c#64)) == (0#64)) = true) → (((10#64) < (0x40#64)) = true)

/-- [UB_SHIFT] at 76:20: Shift amount < 64 in 'ppn << 12' -/
abbrev decode_sv39_phys_ob_1_Prop : Prop :=
  ∀ (pte : Word) (ppn : Word),
    (((pte &&& PTE_VALID) != (0#64)) = true) → (((pte >>> (10#64)) != (0#64)) = true) → ((((pte >>> (10#64)) >>> (0x2c#64)) == (0#64)) = true) → ((ppn == ((pte >>> (10#64)) &&& (0xfffffffffff#64))) = true) → (((12#64) < (0x40#64)) = true)

/-- [INTERNAL_MUST] at 77:5: Assertion 'must(PageAligned(addr))' -/
abbrev decode_sv39_phys_ob_2_Prop : Prop :=
  ∀ (pte : Word) (ppn : Word) (addr : Word),
    (((pte &&& PTE_VALID) != (0#64)) = true) → (((pte >>> (10#64)) != (0#64)) = true) → ((((pte >>> (10#64)) >>> (0x2c#64)) == (0#64)) = true) → ((ppn == ((pte >>> (10#64)) &&& (0xfffffffffff#64))) = true) → ((addr == (ppn <<< (12#64))) = true) → ((PageAligned addr) = true)

/-- [RETURN_POSTCOND] at 78:5: Postcondition 'PageAligned(phys)' at return -/
abbrev decode_sv39_phys_ob_3_Prop : Prop :=
  ∀ (pte : Word) (ppn : Word) (addr : Word),
    (((pte &&& PTE_VALID) != (0#64)) = true) → (((pte >>> (10#64)) != (0#64)) = true) → ((((pte >>> (10#64)) >>> (0x2c#64)) == (0#64)) = true) → ((ppn == ((pte >>> (10#64)) &&& (0xfffffffffff#64))) = true) → ((addr == (ppn <<< (12#64))) = true) → ((PageAligned addr) = true) → ((PageAligned addr) = true)

/-- [UNREACHABLE] at 96:9: Dead-branch unreachability obligation 'must(false)' -/
abbrev classify_access_tier_ob_0_Prop : Prop :=
  ∀ (level : Word),
    ((level < (3#64)) = true) → ((!(level == (0#64))) = true) → ((!(level == (1#64))) = true) → ((!(level == (2#64))) = true) → False

/-- [RETURN_POSTCOND] at 98:5: Postcondition 'mask <= 7' at return -/
abbrev classify_access_tier_ob_1_Prop : Prop :=
  ∀ (level : Word) (out : Word),
    ((level < (3#64)) = true) → ((((level == (0#64)) && (out == (1#64))) || ((!(level == (0#64))) && (((level == (1#64)) && (out == (3#64))) || (((!(level == (1#64))) && (level == (2#64))) && (out == (7#64)))))) = true) → ((out <= (7#64)) = true)

/-- Complete module proof gate: every obligation must be inhabited without `sorry`. -/
structure ProofSuite : Prop where
  align_down_4k_ob_0_holds : align_down_4k_ob_0_Prop
  align_down_4k_ob_1_holds : align_down_4k_ob_1_Prop
  align_down_4k_ob_2_holds : align_down_4k_ob_2_Prop
  align_up_4k_ob_0_holds : align_up_4k_ob_0_Prop
  align_up_4k_ob_1_holds : align_up_4k_ob_1_Prop
  align_up_4k_ob_2_holds : align_up_4k_ob_2_Prop
  encode_sv39_pte_ob_0_holds : encode_sv39_pte_ob_0_Prop
  encode_sv39_pte_ob_1_holds : encode_sv39_pte_ob_1_Prop
  encode_sv39_pte_ob_2_holds : encode_sv39_pte_ob_2_Prop
  encode_sv39_pte_ob_3_holds : encode_sv39_pte_ob_3_Prop
  decode_sv39_phys_ob_0_holds : decode_sv39_phys_ob_0_Prop
  decode_sv39_phys_ob_1_holds : decode_sv39_phys_ob_1_Prop
  decode_sv39_phys_ob_2_holds : decode_sv39_phys_ob_2_Prop
  decode_sv39_phys_ob_3_holds : decode_sv39_phys_ob_3_Prop
  classify_access_tier_ob_0_holds : classify_access_tier_ob_0_Prop
  classify_access_tier_ob_1_holds : classify_access_tier_ob_1_Prop

end PageAlign
