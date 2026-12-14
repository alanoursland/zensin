/- Auto-generated Lean 4 formal model, stateful semantics, and proof obligations for `FrameAllocator`.
   Every `must(...)`, contract boundary, and UB-safety check in `.zs` becomes
   an explicit Lean 4 theorem obligation below. -/

namespace FrameAllocator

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

abbrev RAM_BASE : Word := (0x80000000#64)
abbrev BITMAP_WORDS : Word := (4#64)
abbrev TOTAL_FRAMES : Word := (0x100#64)
abbrev ALLOC_OOM : Word := (0#64)

/-- Contiguous module memory state record. -/
structure MemState where
  frame_bitmap : Word → Word

@[simp] def MemState.set_frame_bitmap (m : MemState) (idx : Word) (val : Word) : MemState :=
  { m with frame_bitmap := fun i => if i == idx then val else m.frame_bitmap i }

@[simp] def MemState.ref_frame_bitmap (idx : Word) : MemRef MemState Word :=
  { get := fun m => m.frame_bitmap idx, set := fun m v => m.set_frame_bitmap idx v }

abbrev ValidFrameIndex (idx : Word) : Bool :=
  (idx < TOTAL_FRAMES)

abbrev PageAlignedOrNull (addr : Word) : Bool :=
  ((addr == (0#64)) || ((RAM_BASE <= addr) && ((addr &&& (0xfff#64)) == (0#64))))

def set_bit_via_ref (mem : MemState) (slot : (MemRef MemState Word)) (bit_pos : Word) : Option (Unit × MemState) :=
  let mask : Word := ((1#64) <<< bit_pos)
  let mem : MemState := (slot).set mem (((slot).get mem) ||| mask)
  if !(((((slot).get mem) &&& mask) != (0#64)) = true) then none else
  some ((), mem)

def clear_bit_via_ref (mem : MemState) (slot : (MemRef MemState Word)) (bit_pos : Word) : Option (Unit × MemState) :=
  let mask : Word := ((1#64) <<< bit_pos)
  let mem : MemState := (slot).set mem (((slot).get mem) &&& (~~~mask))
  if !(((((slot).get mem) &&& mask) == (0#64)) = true) then none else
  some ((), mem)

def is_frame_allocated (mem : MemState) (frame_idx : Word) : Option (Bool × MemState) :=
  let word_idx : Word := (frame_idx >>> (6#64))
  let bit_pos : Word := (frame_idx &&& (0x3f#64))
  if !((word_idx < BITMAP_WORDS) = true) then none else
  if !((bit_pos < (0x40#64)) = true) then none else
  let word : Word := (mem.frame_bitmap word_idx)
  some ((((word >>> bit_pos) &&& (1#64)) != (0#64)), mem)

def alloc_specific_frame (mem : MemState) (frame_idx : Word) : Option (Word × MemState) :=
  let word_idx : Word := (frame_idx >>> (6#64))
  let bit_pos : Word := (frame_idx &&& (0x3f#64))
  if !((word_idx < BITMAP_WORDS) = true) then none else
  if !((bit_pos < (0x40#64)) = true) then none else
  let word : Word := (mem.frame_bitmap word_idx)
  if (((word >>> bit_pos) &&& (1#64)) != (0#64)) = true then
    some (ALLOC_OOM, mem)
  else
    let slot_ref : (MemRef MemState Word) := (MemState.ref_frame_bitmap word_idx)
    match set_bit_via_ref mem slot_ref bit_pos with
    | none => none
    | some ((), mem) =>
      let addr : Word := (RAM_BASE + (frame_idx <<< (12#64)))
      if !((RAM_BASE <= addr) = true) then none else
      if !(((addr &&& (0xfff#64)) == (0#64)) = true) then none else
      some (addr, mem)

def alloc_first_free (mem : MemState) (fuel : Nat := 1024) : Option (Word × MemState) :=
  let w : Word := (0#64)
  let rec __loop_0 (__fuel_1_in : Nat) (mem : MemState) (w : Word) : Option (ExecStep (Word × MemState) (MemState × Word)) :=
    match __fuel_1_in with
    | 0 => none
    | __fuel_1 + 1 =>
        if (w < BITMAP_WORDS) = true then
          match (
          let bits : Word := (mem.frame_bitmap w)
          match (
            if (bits != (0xffffffffffffffff#64)) = true then
              let b : Word := (0#64)
              let rec __loop_2 (__fuel_3_in : Nat) (mem : MemState) (b : Word) : Option (ExecStep (Word × MemState) (MemState × Word)) :=
                match __fuel_3_in with
                | 0 => none
                | __fuel_3 + 1 =>
                    if (b < (0x40#64)) = true then
                      match (
                      if (((bits >>> b) &&& (1#64)) == (0#64)) = true then
                        let slot_ref : (MemRef MemState Word) := (MemState.ref_frame_bitmap w)
                        match set_bit_via_ref mem slot_ref b with
                        | none => none
                        | some ((), mem) =>
                          let frame_idx : Word := ((w <<< (6#64)) + b)
                          if !((frame_idx < TOTAL_FRAMES) = true) then none else
                          let addr : Word := (RAM_BASE + (frame_idx <<< (12#64)))
                          some (ExecStep.done (addr, mem))
                      else
                        let b : Word := (b + (1#64))
                        some (ExecStep.next (mem, b))
                      ) with
                      | none => none
                      | some (ExecStep.done __ret) => some (ExecStep.done __ret)
                      | some (ExecStep.next (mem, b)) => __loop_2 __fuel_3 mem b
                    else
                      some (ExecStep.next (mem, b))
              match __loop_2 __fuel_1 mem b with
              | none => none
              | some (ExecStep.done __ret) => some (ExecStep.done __ret)
              | some (ExecStep.next (mem, b)) =>
                some (ExecStep.next mem)
            else
              some (ExecStep.next mem)
          ) with
          | none => none
          | some (ExecStep.done __ret) => some (ExecStep.done __ret)
          | some (ExecStep.next mem) =>
            let w : Word := (w + (1#64))
            some (ExecStep.next (mem, w))
          ) with
          | none => none
          | some (ExecStep.done __ret) => some (ExecStep.done __ret)
          | some (ExecStep.next (mem, w)) => __loop_0 __fuel_1 mem w
        else
          some (ExecStep.next (mem, w))
  match __loop_0 fuel mem w with
  | none => none
  | some (ExecStep.done __ret) => some __ret
  | some (ExecStep.next (mem, w)) =>
    some (ALLOC_OOM, mem)

def free_frame (mem : MemState) (phys_addr : Word) : Option (Bool × MemState) :=
  let offset : Word := (phys_addr - RAM_BASE)
  let frame_idx : Word := (offset >>> (12#64))
  if (TOTAL_FRAMES <= frame_idx) = true then
    some (false, mem)
  else
    let word_idx : Word := (frame_idx >>> (6#64))
    let bit_pos : Word := (frame_idx &&& (0x3f#64))
    if !((word_idx < BITMAP_WORDS) = true) then none else
    if !((bit_pos < (0x40#64)) = true) then none else
    let word : Word := (mem.frame_bitmap word_idx)
    if (((word >>> bit_pos) &&& (1#64)) == (0#64)) = true then
      some (false, mem)
    else
      let slot_ref : (MemRef MemState Word) := (MemState.ref_frame_bitmap word_idx)
      match clear_bit_via_ref mem slot_ref bit_pos with
      | none => none
      | some ((), mem) =>
        some (true, mem)

/- =========================================================================
   Extracted Proof Obligations (`must`, Preconditions, Postconditions, UB-Free)
   ========================================================================= -/

/-- [UB_SHIFT] at 22:18: Shift amount < 64 in '1 << bit_pos' -/
abbrev set_bit_via_ref_ob_0_Prop : Prop :=
  ∀ (bit_pos : Word),
    ((bit_pos < (0x40#64)) = true) → ((bit_pos < (0x40#64)) = true)

/-- [INTERNAL_MUST] at 24:5: Assertion 'must(@slot & mask != 0)' -/
abbrev set_bit_via_ref_ob_1_Prop : Prop :=
  ∀ (slot : Word) (bit_pos : Word) (mask : Word) (__old_slot_3 : Word),
    ((bit_pos < (0x40#64)) = true) → ((mask == ((1#64) <<< bit_pos)) = true) → ((slot == (__old_slot_3 ||| mask)) = true) → (((slot &&& mask) != (0#64)) = true)

/-- [UB_SHIFT] at 29:18: Shift amount < 64 in '1 << bit_pos' -/
abbrev clear_bit_via_ref_ob_0_Prop : Prop :=
  ∀ (bit_pos : Word),
    ((bit_pos < (0x40#64)) = true) → ((bit_pos < (0x40#64)) = true)

/-- [INTERNAL_MUST] at 31:5: Assertion 'must(@slot & mask == 0)' -/
abbrev clear_bit_via_ref_ob_1_Prop : Prop :=
  ∀ (slot : Word) (bit_pos : Word) (mask : Word) (__old_slot_3 : Word),
    ((bit_pos < (0x40#64)) = true) → ((mask == ((1#64) <<< bit_pos)) = true) → ((slot == (__old_slot_3 &&& (~~~mask))) = true) → (((slot &&& mask) == (0#64)) = true)

/-- [UB_SHIFT] at 35:30: Shift amount < 64 in 'frame_idx >> 6' -/
abbrev is_frame_allocated_ob_0_Prop : Prop :=
  ∀ (frame_idx : Word),
    ((ValidFrameIndex frame_idx) = true) → (((6#64) < (0x40#64)) = true)

/-- [INTERNAL_MUST] at 37:5: Assertion 'must(word_idx < BITMAP_WORDS)' -/
abbrev is_frame_allocated_ob_1_Prop : Prop :=
  ∀ (frame_idx : Word) (word_idx : Word) (bit_pos : Word),
    ((ValidFrameIndex frame_idx) = true) → ((word_idx == (frame_idx >>> (6#64))) = true) → ((bit_pos == (frame_idx &&& (0x3f#64))) = true) → ((word_idx < BITMAP_WORDS) = true)

/-- [INTERNAL_MUST] at 38:5: Assertion 'must(bit_pos < 64)' -/
abbrev is_frame_allocated_ob_2_Prop : Prop :=
  ∀ (frame_idx : Word) (word_idx : Word) (bit_pos : Word),
    ((ValidFrameIndex frame_idx) = true) → ((word_idx == (frame_idx >>> (6#64))) = true) → ((bit_pos == (frame_idx &&& (0x3f#64))) = true) → ((word_idx < BITMAP_WORDS) = true) → ((bit_pos < (0x40#64)) = true)

/-- [UB_BOUNDS] at 39:28: Index in bounds 'word_idx < 4' for 'frame_bitmap' -/
abbrev is_frame_allocated_ob_3_Prop : Prop :=
  ∀ (frame_idx : Word) (word_idx : Word) (bit_pos : Word),
    ((ValidFrameIndex frame_idx) = true) → ((word_idx == (frame_idx >>> (6#64))) = true) → ((bit_pos == (frame_idx &&& (0x3f#64))) = true) → ((word_idx < BITMAP_WORDS) = true) → ((bit_pos < (0x40#64)) = true) → ((word_idx < (4#64)) = true)

/-- [UB_SHIFT] at 40:19: Shift amount < 64 in 'word >> bit_pos' -/
abbrev is_frame_allocated_ob_4_Prop : Prop :=
  ∀ (mem : MemState) (frame_idx : Word) (word_idx : Word) (bit_pos : Word) (word : Word),
    ((ValidFrameIndex frame_idx) = true) → ((word_idx == (frame_idx >>> (6#64))) = true) → ((bit_pos == (frame_idx &&& (0x3f#64))) = true) → ((word_idx < BITMAP_WORDS) = true) → ((bit_pos < (0x40#64)) = true) → ((word == (mem.frame_bitmap word_idx)) = true) → ((bit_pos < (0x40#64)) = true)

/-- [UB_SHIFT] at 44:30: Shift amount < 64 in 'frame_idx >> 6' -/
abbrev alloc_specific_frame_ob_0_Prop : Prop :=
  ∀ (frame_idx : Word),
    ((ValidFrameIndex frame_idx) = true) → (((6#64) < (0x40#64)) = true)

/-- [INTERNAL_MUST] at 46:5: Assertion 'must(word_idx < BITMAP_WORDS)' -/
abbrev alloc_specific_frame_ob_1_Prop : Prop :=
  ∀ (frame_idx : Word) (word_idx : Word) (bit_pos : Word),
    ((ValidFrameIndex frame_idx) = true) → ((word_idx == (frame_idx >>> (6#64))) = true) → ((bit_pos == (frame_idx &&& (0x3f#64))) = true) → ((word_idx < BITMAP_WORDS) = true)

/-- [INTERNAL_MUST] at 47:5: Assertion 'must(bit_pos < 64)' -/
abbrev alloc_specific_frame_ob_2_Prop : Prop :=
  ∀ (frame_idx : Word) (word_idx : Word) (bit_pos : Word),
    ((ValidFrameIndex frame_idx) = true) → ((word_idx == (frame_idx >>> (6#64))) = true) → ((bit_pos == (frame_idx &&& (0x3f#64))) = true) → ((word_idx < BITMAP_WORDS) = true) → ((bit_pos < (0x40#64)) = true)

/-- [UB_BOUNDS] at 49:28: Index in bounds 'word_idx < 4' for 'frame_bitmap' -/
abbrev alloc_specific_frame_ob_3_Prop : Prop :=
  ∀ (frame_idx : Word) (word_idx : Word) (bit_pos : Word),
    ((ValidFrameIndex frame_idx) = true) → ((word_idx == (frame_idx >>> (6#64))) = true) → ((bit_pos == (frame_idx &&& (0x3f#64))) = true) → ((word_idx < BITMAP_WORDS) = true) → ((bit_pos < (0x40#64)) = true) → ((word_idx < (4#64)) = true)

/-- [UB_SHIFT] at 50:15: Shift amount < 64 in 'word >> bit_pos' -/
abbrev alloc_specific_frame_ob_4_Prop : Prop :=
  ∀ (mem : MemState) (frame_idx : Word) (word_idx : Word) (bit_pos : Word) (word : Word),
    ((ValidFrameIndex frame_idx) = true) → ((word_idx == (frame_idx >>> (6#64))) = true) → ((bit_pos == (frame_idx &&& (0x3f#64))) = true) → ((word_idx < BITMAP_WORDS) = true) → ((bit_pos < (0x40#64)) = true) → ((word == (mem.frame_bitmap word_idx)) = true) → ((bit_pos < (0x40#64)) = true)

/-- [RETURN_POSTCOND] at 51:9: Postcondition 'PageAlignedOrNull(phys_addr)' at return -/
abbrev alloc_specific_frame_ob_5_Prop : Prop :=
  ∀ (mem : MemState) (frame_idx : Word) (word_idx : Word) (bit_pos : Word) (word : Word),
    ((ValidFrameIndex frame_idx) = true) → ((word_idx == (frame_idx >>> (6#64))) = true) → ((bit_pos == (frame_idx &&& (0x3f#64))) = true) → ((word_idx < BITMAP_WORDS) = true) → ((bit_pos < (0x40#64)) = true) → ((word == (mem.frame_bitmap word_idx)) = true) → ((((word >>> bit_pos) &&& (1#64)) != (0#64)) = true) → ((PageAlignedOrNull ALLOC_OOM) = true)

/-- [UB_BOUNDS] at 54:39: Index in bounds 'word_idx < 4' for 'frame_bitmap' -/
abbrev alloc_specific_frame_ob_6_Prop : Prop :=
  ∀ (mem : MemState) (frame_idx : Word) (word_idx : Word) (bit_pos : Word) (word : Word),
    ((ValidFrameIndex frame_idx) = true) → ((word_idx == (frame_idx >>> (6#64))) = true) → ((bit_pos == (frame_idx &&& (0x3f#64))) = true) → ((word_idx < BITMAP_WORDS) = true) → ((bit_pos < (0x40#64)) = true) → ((word == (mem.frame_bitmap word_idx)) = true) → ((!(((word >>> bit_pos) &&& (1#64)) != (0#64))) = true) → ((word_idx < (4#64)) = true)

/-- [CALL_PRECOND] at 55:20: Precondition 'bit_pos < 64' for call to 'set_bit_via_ref' -/
abbrev alloc_specific_frame_ob_7_Prop : Prop :=
  ∀ (frame_idx : Word) (word_idx : Word) (bit_pos : Word) (word : Word),
    ((ValidFrameIndex frame_idx) = true) → ((word_idx == (frame_idx >>> (6#64))) = true) → ((bit_pos == (frame_idx &&& (0x3f#64))) = true) → ((word_idx < BITMAP_WORDS) = true) → ((bit_pos < (0x40#64)) = true) → ((!(((word >>> bit_pos) &&& (1#64)) != (0#64))) = true) → ((bit_pos < (0x40#64)) = true)

/-- [UB_SHIFT] at 57:38: Shift amount < 64 in 'frame_idx << 12' -/
abbrev alloc_specific_frame_ob_8_Prop : Prop :=
  ∀ (frame_idx : Word) (word_idx : Word) (bit_pos : Word) (word : Word),
    ((ValidFrameIndex frame_idx) = true) → ((word_idx == (frame_idx >>> (6#64))) = true) → ((bit_pos == (frame_idx &&& (0x3f#64))) = true) → ((word_idx < BITMAP_WORDS) = true) → ((bit_pos < (0x40#64)) = true) → ((!(((word >>> bit_pos) &&& (1#64)) != (0#64))) = true) → (((12#64) < (0x40#64)) = true)

/-- [INTERNAL_MUST] at 58:5: Assertion 'must(addr >= RAM_BASE)' -/
abbrev alloc_specific_frame_ob_9_Prop : Prop :=
  ∀ (frame_idx : Word) (word_idx : Word) (bit_pos : Word) (word : Word) (addr : Word),
    ((ValidFrameIndex frame_idx) = true) → ((word_idx == (frame_idx >>> (6#64))) = true) → ((bit_pos == (frame_idx &&& (0x3f#64))) = true) → ((word_idx < BITMAP_WORDS) = true) → ((bit_pos < (0x40#64)) = true) → ((!(((word >>> bit_pos) &&& (1#64)) != (0#64))) = true) → ((addr == (RAM_BASE + (frame_idx <<< (12#64)))) = true) → ((RAM_BASE <= addr) = true)

/-- [INTERNAL_MUST] at 59:5: Assertion 'must(addr & 0xFFF == 0)' -/
abbrev alloc_specific_frame_ob_10_Prop : Prop :=
  ∀ (frame_idx : Word) (word_idx : Word) (bit_pos : Word) (word : Word) (addr : Word),
    ((ValidFrameIndex frame_idx) = true) → ((word_idx == (frame_idx >>> (6#64))) = true) → ((bit_pos == (frame_idx &&& (0x3f#64))) = true) → ((word_idx < BITMAP_WORDS) = true) → ((bit_pos < (0x40#64)) = true) → ((!(((word >>> bit_pos) &&& (1#64)) != (0#64))) = true) → ((addr == (RAM_BASE + (frame_idx <<< (12#64)))) = true) → ((RAM_BASE <= addr) = true) → (((addr &&& (0xfff#64)) == (0#64)) = true)

/-- [RETURN_POSTCOND] at 60:5: Postcondition 'PageAlignedOrNull(phys_addr)' at return -/
abbrev alloc_specific_frame_ob_11_Prop : Prop :=
  ∀ (frame_idx : Word) (word_idx : Word) (bit_pos : Word) (word : Word) (addr : Word),
    ((ValidFrameIndex frame_idx) = true) → ((word_idx == (frame_idx >>> (6#64))) = true) → ((bit_pos == (frame_idx &&& (0x3f#64))) = true) → ((word_idx < BITMAP_WORDS) = true) → ((bit_pos < (0x40#64)) = true) → ((!(((word >>> bit_pos) &&& (1#64)) != (0#64))) = true) → ((addr == (RAM_BASE + (frame_idx <<< (12#64)))) = true) → ((RAM_BASE <= addr) = true) → (((addr &&& (0xfff#64)) == (0#64)) = true) → ((PageAlignedOrNull addr) = true)

/-- [LOOP_INV_INIT] at 65:41: Loop invariant holds on entry: 'w <= BITMAP_WORDS' -/
abbrev alloc_first_free_ob_0_Prop : Prop :=
  ∀ (w : Word),
    ((w == (0#64)) = true) → ((w <= BITMAP_WORDS) = true)

/-- [UB_BOUNDS] at 66:32: Index in bounds 'w < 4' for 'frame_bitmap' -/
abbrev alloc_first_free_ob_1_Prop : Prop :=
  ∀ (w : Word),
    ((w <= BITMAP_WORDS) = true) → ((w < BITMAP_WORDS) = true) → ((w < (4#64)) = true)

/-- [LOOP_INV_INIT] at 69:39: Loop invariant holds on entry: 'b <= 64' -/
abbrev alloc_first_free_ob_2_Prop : Prop :=
  ∀ (mem : MemState) (w : Word) (bits : Word) (b : Word),
    ((w <= BITMAP_WORDS) = true) → ((w < BITMAP_WORDS) = true) → ((bits == (mem.frame_bitmap w)) = true) → ((bits != (0xffffffffffffffff#64)) = true) → ((b == (0#64)) = true) → ((b <= (0x40#64)) = true)

/-- [LOOP_INV_INIT] at 69:48: Loop invariant holds on entry: 'w < BITMAP_WORDS' -/
abbrev alloc_first_free_ob_3_Prop : Prop :=
  ∀ (mem : MemState) (w : Word) (bits : Word) (b : Word),
    ((w <= BITMAP_WORDS) = true) → ((w < BITMAP_WORDS) = true) → ((bits == (mem.frame_bitmap w)) = true) → ((bits != (0xffffffffffffffff#64)) = true) → ((b == (0#64)) = true) → ((w < BITMAP_WORDS) = true)

/-- [UB_SHIFT] at 70:27: Shift amount < 64 in 'bits >> b' -/
abbrev alloc_first_free_ob_4_Prop : Prop :=
  ∀ (w : Word) (bits : Word) (b : Word),
    ((w <= BITMAP_WORDS) = true) → ((w < BITMAP_WORDS) = true) → ((bits != (0xffffffffffffffff#64)) = true) → ((b <= (0x40#64)) = true) → ((w < BITMAP_WORDS) = true) → ((b < (0x40#64)) = true) → ((b < (0x40#64)) = true)

/-- [UB_BOUNDS] at 71:49: Index in bounds 'w < 4' for 'frame_bitmap' -/
abbrev alloc_first_free_ob_5_Prop : Prop :=
  ∀ (w : Word) (bits : Word) (b : Word),
    ((w <= BITMAP_WORDS) = true) → ((w < BITMAP_WORDS) = true) → ((bits != (0xffffffffffffffff#64)) = true) → ((b <= (0x40#64)) = true) → ((w < BITMAP_WORDS) = true) → ((b < (0x40#64)) = true) → ((((bits >>> b) &&& (1#64)) == (0#64)) = true) → ((w < (4#64)) = true)

/-- [CALL_PRECOND] at 72:36: Precondition 'bit_pos < 64' for call to 'set_bit_via_ref' -/
abbrev alloc_first_free_ob_6_Prop : Prop :=
  ∀ (w : Word) (bits : Word) (b : Word),
    ((w <= BITMAP_WORDS) = true) → ((w < BITMAP_WORDS) = true) → ((bits != (0xffffffffffffffff#64)) = true) → ((b <= (0x40#64)) = true) → ((w < BITMAP_WORDS) = true) → ((b < (0x40#64)) = true) → ((((bits >>> b) &&& (1#64)) == (0#64)) = true) → ((b < (0x40#64)) = true)

/-- [UB_SHIFT] at 73:40: Shift amount < 64 in 'w << 6' -/
abbrev alloc_first_free_ob_7_Prop : Prop :=
  ∀ (w : Word) (bits : Word) (b : Word),
    ((w <= BITMAP_WORDS) = true) → ((w < BITMAP_WORDS) = true) → ((bits != (0xffffffffffffffff#64)) = true) → ((b <= (0x40#64)) = true) → ((w < BITMAP_WORDS) = true) → ((b < (0x40#64)) = true) → ((((bits >>> b) &&& (1#64)) == (0#64)) = true) → (((6#64) < (0x40#64)) = true)

/-- [INTERNAL_MUST] at 74:21: Assertion 'must(frame_idx < TOTAL_FRAMES)' -/
abbrev alloc_first_free_ob_8_Prop : Prop :=
  ∀ (w : Word) (bits : Word) (b : Word) (frame_idx : Word),
    ((w <= BITMAP_WORDS) = true) → ((w < BITMAP_WORDS) = true) → ((bits != (0xffffffffffffffff#64)) = true) → ((b <= (0x40#64)) = true) → ((w < BITMAP_WORDS) = true) → ((b < (0x40#64)) = true) → ((((bits >>> b) &&& (1#64)) == (0#64)) = true) → ((frame_idx == ((w <<< (6#64)) + b)) = true) → ((frame_idx < TOTAL_FRAMES) = true)

/-- [UB_SHIFT] at 75:54: Shift amount < 64 in 'frame_idx << 12' -/
abbrev alloc_first_free_ob_9_Prop : Prop :=
  ∀ (w : Word) (bits : Word) (b : Word) (frame_idx : Word),
    ((w <= BITMAP_WORDS) = true) → ((w < BITMAP_WORDS) = true) → ((bits != (0xffffffffffffffff#64)) = true) → ((b <= (0x40#64)) = true) → ((w < BITMAP_WORDS) = true) → ((b < (0x40#64)) = true) → ((((bits >>> b) &&& (1#64)) == (0#64)) = true) → ((frame_idx == ((w <<< (6#64)) + b)) = true) → ((frame_idx < TOTAL_FRAMES) = true) → (((12#64) < (0x40#64)) = true)

/-- [RETURN_POSTCOND] at 76:21: Postcondition 'PageAlignedOrNull(phys_addr)' at return -/
abbrev alloc_first_free_ob_10_Prop : Prop :=
  ∀ (w : Word) (bits : Word) (b : Word) (frame_idx : Word) (addr : Word),
    ((w <= BITMAP_WORDS) = true) → ((w < BITMAP_WORDS) = true) → ((bits != (0xffffffffffffffff#64)) = true) → ((b <= (0x40#64)) = true) → ((w < BITMAP_WORDS) = true) → ((b < (0x40#64)) = true) → ((((bits >>> b) &&& (1#64)) == (0#64)) = true) → ((frame_idx == ((w <<< (6#64)) + b)) = true) → ((frame_idx < TOTAL_FRAMES) = true) → ((addr == (RAM_BASE + (frame_idx <<< (12#64)))) = true) → ((PageAlignedOrNull addr) = true)

/-- [RETURN_POSTCOND] at 83:5: Postcondition 'PageAlignedOrNull(phys_addr)' at return -/
abbrev alloc_first_free_ob_11_Prop : Prop :=
  ∀ (w : Word),
    ((w <= BITMAP_WORDS) = true) → ((!(w < BITMAP_WORDS)) = true) → ((PageAlignedOrNull ALLOC_OOM) = true)

/-- [UB_SHIFT] at 92:28: Shift amount < 64 in 'offset >> 12' -/
abbrev free_frame_ob_0_Prop : Prop :=
  ∀ (phys_addr : Word) (offset : Word),
    ((RAM_BASE <= phys_addr) = true) → (((phys_addr &&& (0xfff#64)) == (0#64)) = true) → ((offset == (phys_addr - RAM_BASE)) = true) → (((12#64) < (0x40#64)) = true)

/-- [UB_SHIFT] at 96:30: Shift amount < 64 in 'frame_idx >> 6' -/
abbrev free_frame_ob_1_Prop : Prop :=
  ∀ (phys_addr : Word) (offset : Word) (frame_idx : Word),
    ((RAM_BASE <= phys_addr) = true) → (((phys_addr &&& (0xfff#64)) == (0#64)) = true) → ((offset == (phys_addr - RAM_BASE)) = true) → ((frame_idx == (offset >>> (12#64))) = true) → ((!(TOTAL_FRAMES <= frame_idx)) = true) → (((6#64) < (0x40#64)) = true)

/-- [INTERNAL_MUST] at 98:5: Assertion 'must(word_idx < BITMAP_WORDS)' -/
abbrev free_frame_ob_2_Prop : Prop :=
  ∀ (phys_addr : Word) (offset : Word) (frame_idx : Word) (word_idx : Word) (bit_pos : Word),
    ((RAM_BASE <= phys_addr) = true) → (((phys_addr &&& (0xfff#64)) == (0#64)) = true) → ((offset == (phys_addr - RAM_BASE)) = true) → ((frame_idx == (offset >>> (12#64))) = true) → ((!(TOTAL_FRAMES <= frame_idx)) = true) → ((word_idx == (frame_idx >>> (6#64))) = true) → ((bit_pos == (frame_idx &&& (0x3f#64))) = true) → ((word_idx < BITMAP_WORDS) = true)

/-- [INTERNAL_MUST] at 99:5: Assertion 'must(bit_pos < 64)' -/
abbrev free_frame_ob_3_Prop : Prop :=
  ∀ (phys_addr : Word) (offset : Word) (frame_idx : Word) (word_idx : Word) (bit_pos : Word),
    ((RAM_BASE <= phys_addr) = true) → (((phys_addr &&& (0xfff#64)) == (0#64)) = true) → ((offset == (phys_addr - RAM_BASE)) = true) → ((frame_idx == (offset >>> (12#64))) = true) → ((!(TOTAL_FRAMES <= frame_idx)) = true) → ((word_idx == (frame_idx >>> (6#64))) = true) → ((bit_pos == (frame_idx &&& (0x3f#64))) = true) → ((word_idx < BITMAP_WORDS) = true) → ((bit_pos < (0x40#64)) = true)

/-- [UB_BOUNDS] at 101:28: Index in bounds 'word_idx < 4' for 'frame_bitmap' -/
abbrev free_frame_ob_4_Prop : Prop :=
  ∀ (phys_addr : Word) (offset : Word) (frame_idx : Word) (word_idx : Word) (bit_pos : Word),
    ((RAM_BASE <= phys_addr) = true) → (((phys_addr &&& (0xfff#64)) == (0#64)) = true) → ((offset == (phys_addr - RAM_BASE)) = true) → ((frame_idx == (offset >>> (12#64))) = true) → ((!(TOTAL_FRAMES <= frame_idx)) = true) → ((word_idx == (frame_idx >>> (6#64))) = true) → ((bit_pos == (frame_idx &&& (0x3f#64))) = true) → ((word_idx < BITMAP_WORDS) = true) → ((bit_pos < (0x40#64)) = true) → ((word_idx < (4#64)) = true)

/-- [UB_SHIFT] at 103:15: Shift amount < 64 in 'word >> bit_pos' -/
abbrev free_frame_ob_5_Prop : Prop :=
  ∀ (mem : MemState) (phys_addr : Word) (offset : Word) (frame_idx : Word) (word_idx : Word) (bit_pos : Word) (word : Word),
    ((RAM_BASE <= phys_addr) = true) → (((phys_addr &&& (0xfff#64)) == (0#64)) = true) → ((offset == (phys_addr - RAM_BASE)) = true) → ((frame_idx == (offset >>> (12#64))) = true) → ((!(TOTAL_FRAMES <= frame_idx)) = true) → ((word_idx == (frame_idx >>> (6#64))) = true) → ((bit_pos == (frame_idx &&& (0x3f#64))) = true) → ((word_idx < BITMAP_WORDS) = true) → ((bit_pos < (0x40#64)) = true) → ((word == (mem.frame_bitmap word_idx)) = true) → ((bit_pos < (0x40#64)) = true)

/-- [UB_BOUNDS] at 107:33: Index in bounds 'word_idx < 4' for 'frame_bitmap' -/
abbrev free_frame_ob_6_Prop : Prop :=
  ∀ (mem : MemState) (phys_addr : Word) (offset : Word) (frame_idx : Word) (word_idx : Word) (bit_pos : Word) (word : Word),
    ((RAM_BASE <= phys_addr) = true) → (((phys_addr &&& (0xfff#64)) == (0#64)) = true) → ((offset == (phys_addr - RAM_BASE)) = true) → ((frame_idx == (offset >>> (12#64))) = true) → ((!(TOTAL_FRAMES <= frame_idx)) = true) → ((word_idx == (frame_idx >>> (6#64))) = true) → ((bit_pos == (frame_idx &&& (0x3f#64))) = true) → ((word_idx < BITMAP_WORDS) = true) → ((bit_pos < (0x40#64)) = true) → ((word == (mem.frame_bitmap word_idx)) = true) → ((!(((word >>> bit_pos) &&& (1#64)) == (0#64))) = true) → ((word_idx < (4#64)) = true)

/-- [CALL_PRECOND] at 108:22: Precondition 'bit_pos < 64' for call to 'clear_bit_via_ref' -/
abbrev free_frame_ob_7_Prop : Prop :=
  ∀ (phys_addr : Word) (offset : Word) (frame_idx : Word) (word_idx : Word) (bit_pos : Word) (word : Word),
    ((RAM_BASE <= phys_addr) = true) → (((phys_addr &&& (0xfff#64)) == (0#64)) = true) → ((offset == (phys_addr - RAM_BASE)) = true) → ((frame_idx == (offset >>> (12#64))) = true) → ((!(TOTAL_FRAMES <= frame_idx)) = true) → ((word_idx == (frame_idx >>> (6#64))) = true) → ((bit_pos == (frame_idx &&& (0x3f#64))) = true) → ((word_idx < BITMAP_WORDS) = true) → ((bit_pos < (0x40#64)) = true) → ((!(((word >>> bit_pos) &&& (1#64)) == (0#64))) = true) → ((bit_pos < (0x40#64)) = true)

/-- Complete module proof gate: every obligation must be inhabited without `sorry`. -/
structure ProofSuite : Prop where
  set_bit_via_ref_ob_0_holds : set_bit_via_ref_ob_0_Prop
  set_bit_via_ref_ob_1_holds : set_bit_via_ref_ob_1_Prop
  clear_bit_via_ref_ob_0_holds : clear_bit_via_ref_ob_0_Prop
  clear_bit_via_ref_ob_1_holds : clear_bit_via_ref_ob_1_Prop
  is_frame_allocated_ob_0_holds : is_frame_allocated_ob_0_Prop
  is_frame_allocated_ob_1_holds : is_frame_allocated_ob_1_Prop
  is_frame_allocated_ob_2_holds : is_frame_allocated_ob_2_Prop
  is_frame_allocated_ob_3_holds : is_frame_allocated_ob_3_Prop
  is_frame_allocated_ob_4_holds : is_frame_allocated_ob_4_Prop
  alloc_specific_frame_ob_0_holds : alloc_specific_frame_ob_0_Prop
  alloc_specific_frame_ob_1_holds : alloc_specific_frame_ob_1_Prop
  alloc_specific_frame_ob_2_holds : alloc_specific_frame_ob_2_Prop
  alloc_specific_frame_ob_3_holds : alloc_specific_frame_ob_3_Prop
  alloc_specific_frame_ob_4_holds : alloc_specific_frame_ob_4_Prop
  alloc_specific_frame_ob_5_holds : alloc_specific_frame_ob_5_Prop
  alloc_specific_frame_ob_6_holds : alloc_specific_frame_ob_6_Prop
  alloc_specific_frame_ob_7_holds : alloc_specific_frame_ob_7_Prop
  alloc_specific_frame_ob_8_holds : alloc_specific_frame_ob_8_Prop
  alloc_specific_frame_ob_9_holds : alloc_specific_frame_ob_9_Prop
  alloc_specific_frame_ob_10_holds : alloc_specific_frame_ob_10_Prop
  alloc_specific_frame_ob_11_holds : alloc_specific_frame_ob_11_Prop
  alloc_first_free_ob_0_holds : alloc_first_free_ob_0_Prop
  alloc_first_free_ob_1_holds : alloc_first_free_ob_1_Prop
  alloc_first_free_ob_2_holds : alloc_first_free_ob_2_Prop
  alloc_first_free_ob_3_holds : alloc_first_free_ob_3_Prop
  alloc_first_free_ob_4_holds : alloc_first_free_ob_4_Prop
  alloc_first_free_ob_5_holds : alloc_first_free_ob_5_Prop
  alloc_first_free_ob_6_holds : alloc_first_free_ob_6_Prop
  alloc_first_free_ob_7_holds : alloc_first_free_ob_7_Prop
  alloc_first_free_ob_8_holds : alloc_first_free_ob_8_Prop
  alloc_first_free_ob_9_holds : alloc_first_free_ob_9_Prop
  alloc_first_free_ob_10_holds : alloc_first_free_ob_10_Prop
  alloc_first_free_ob_11_holds : alloc_first_free_ob_11_Prop
  free_frame_ob_0_holds : free_frame_ob_0_Prop
  free_frame_ob_1_holds : free_frame_ob_1_Prop
  free_frame_ob_2_holds : free_frame_ob_2_Prop
  free_frame_ob_3_holds : free_frame_ob_3_Prop
  free_frame_ob_4_holds : free_frame_ob_4_Prop
  free_frame_ob_5_holds : free_frame_ob_5_Prop
  free_frame_ob_6_holds : free_frame_ob_6_Prop
  free_frame_ob_7_holds : free_frame_ob_7_Prop

end FrameAllocator
