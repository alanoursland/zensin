/- Auto-generated Lean 4 formal model, stateful semantics, and proof obligations for `CapabilityVault`.
   Every `must(...)`, contract boundary, and UB-safety check in `.zs` becomes
   an explicit Lean 4 theorem obligation below. -/

namespace CapabilityVault

set_option linter.unusedVariables false

abbrev Word := BitVec 64

/-- First-class functional lens for Zs `#` / `@` references (`u64#`). -/
structure MemRef (M : Type) (α : Type) where
  get : M → α
  set : M → α → M

abbrev MAX_CAPS : Word := (0x10#64)
abbrev CAP_STRIDE : Word := (4#64)
abbrev CAP_ACTIVE_BIT : Word := (8#64)
abbrev CAP_PERM_MASK : Word := (7#64)
abbrev CAP_MAGIC : Word := (0x9e3779b97f4a7c15#64)
abbrev STATUS_OK : Word := (1#64)
abbrev STATUS_DENIED : Word := (0#64)
abbrev STATUS_CORRUPT_FAULT : Word := (0xdead#64)

/-- Contiguous module memory state record. -/
structure MemState where
  cap_table : Word → Word

@[simp] def MemState.set_cap_table (m : MemState) (idx : Word) (val : Word) : MemState :=
  { m with cap_table := fun i => if i == idx then val else m.cap_table i }

@[simp] def MemState.ref_cap_table (idx : Word) : MemRef MemState Word :=
  { get := fun m => m.cap_table idx, set := fun m v => m.set_cap_table idx v }

abbrev ValidSlot (slot : Word) : Bool :=
  (slot < MAX_CAPS)

abbrev ValidPerms (perms : Word) : Bool :=
  (perms <= (7#64))

abbrev SafeRange (base : Word) (size : Word) : Bool :=
  (size <= ((0xffffffffffffffff#64) - base))

abbrev compute_cap_tag (base : Word) (size : Word) (raw_perms : Word) : Word :=
  let mix_b := (base ^^^ (base >>> (0x11#64)))
  let mix_s := ((size <<< (13#64)) ^^^ (size >>> (7#64)))
  let mix_p := ((raw_perms <<< (0x1d#64)) ^^^ raw_perms)
  (((CAP_MAGIC ^^^ mix_b) ^^^ mix_s) ^^^ mix_p)

def mint_root_cap (mem : MemState) (slot : Word) (base : Word) (size : Word) (perms : Word) : Option (Unit × MemState) :=
  let idx : Word := (slot * CAP_STRIDE)
  if !(((idx + (3#64)) < (0x40#64)) = true) then none else
  let raw_perms : Word := (perms ||| CAP_ACTIVE_BIT)
  let tag : Word := (compute_cap_tag base size raw_perms)
  let mem : MemState := mem.set_cap_table idx base
  let mem : MemState := mem.set_cap_table (idx + (1#64)) size
  let mem : MemState := mem.set_cap_table (idx + (2#64)) raw_perms
  let mem : MemState := mem.set_cap_table (idx + (3#64)) tag
  some ((), mem)

def revoke_cap (mem : MemState) (slot : Word) : Option (Unit × MemState) :=
  let idx : Word := (slot * CAP_STRIDE)
  if !(((idx + (3#64)) < (0x40#64)) = true) then none else
  let tag : Word := (compute_cap_tag (0#64) (0#64) (0#64))
  let mem : MemState := mem.set_cap_table idx (0#64)
  let mem : MemState := mem.set_cap_table (idx + (1#64)) (0#64)
  let mem : MemState := mem.set_cap_table (idx + (2#64)) (0#64)
  let mem : MemState := mem.set_cap_table (idx + (3#64)) tag
  some ((), mem)

def attenuate_cap (mem : MemState) (parent_slot : Word) (child_slot : Word) (offset : Word) (sub_size : Word) (perm_mask : Word) : Option (Word × MemState) :=
  let p_idx : Word := (parent_slot * CAP_STRIDE)
  let c_idx : Word := (child_slot * CAP_STRIDE)
  if !(((p_idx + (3#64)) < (0x40#64)) = true) then none else
  if !(((c_idx + (3#64)) < (0x40#64)) = true) then none else
  let p_base : Word := (mem.cap_table p_idx)
  let p_size : Word := (mem.cap_table (p_idx + (1#64)))
  let p_raw_perms : Word := (mem.cap_table (p_idx + (2#64)))
  let p_tag : Word := (mem.cap_table (p_idx + (3#64)))
  if (p_tag != (compute_cap_tag p_base p_size p_raw_perms)) = true then
    some (STATUS_CORRUPT_FAULT, mem)
  else
    if ((p_raw_perms &&& CAP_ACTIVE_BIT) == (0#64)) = true then
      some (STATUS_DENIED, mem)
    else
      if (p_size < offset) = true then
        some (STATUS_DENIED, mem)
      else
        if ((p_size - offset) < sub_size) = true then
          some (STATUS_DENIED, mem)
        else
          if (((0xffffffffffffffff#64) - offset) < p_base) = true then
            some (STATUS_DENIED, mem)
          else
            let p_perms : Word := (p_raw_perms &&& CAP_PERM_MASK)
            let c_perms : Word := (p_perms &&& perm_mask)
            if !(((c_perms &&& (~~~p_perms)) == (0#64)) = true) then none else
            let c_base : Word := (p_base + offset)
            if !((p_base <= c_base) = true) then none else
            if !((sub_size <= (p_size - offset)) = true) then none else
            let c_raw_perms : Word := (c_perms ||| CAP_ACTIVE_BIT)
            let c_tag : Word := (compute_cap_tag c_base sub_size c_raw_perms)
            let mem : MemState := mem.set_cap_table c_idx c_base
            let mem : MemState := mem.set_cap_table (c_idx + (1#64)) sub_size
            let mem : MemState := mem.set_cap_table (c_idx + (2#64)) c_raw_perms
            let mem : MemState := mem.set_cap_table (c_idx + (3#64)) c_tag
            some (STATUS_OK, mem)

def check_cap_access (mem : MemState) (slot : Word) (req_addr : Word) (req_len : Word) (req_perms : Word) : Option (Word × MemState) :=
  let idx : Word := (slot * CAP_STRIDE)
  if !(((idx + (3#64)) < (0x40#64)) = true) then none else
  let base : Word := (mem.cap_table idx)
  let size : Word := (mem.cap_table (idx + (1#64)))
  let raw_perms : Word := (mem.cap_table (idx + (2#64)))
  let tag : Word := (mem.cap_table (idx + (3#64)))
  if (tag != (compute_cap_tag base size raw_perms)) = true then
    some (STATUS_CORRUPT_FAULT, mem)
  else
    if ((raw_perms &&& CAP_ACTIVE_BIT) == (0#64)) = true then
      some (STATUS_DENIED, mem)
    else
      let perms : Word := (raw_perms &&& CAP_PERM_MASK)
      if ((perms &&& req_perms) != req_perms) = true then
        some (STATUS_DENIED, mem)
      else
        if (req_addr < base) = true then
          some (STATUS_DENIED, mem)
        else
          let rel_off : Word := (req_addr - base)
          if (size < rel_off) = true then
            some (STATUS_DENIED, mem)
          else
            if ((size - rel_off) < req_len) = true then
              some (STATUS_DENIED, mem)
            else
              some (STATUS_OK, mem)

/- =========================================================================
   Extracted Proof Obligations (`must`, Preconditions, Postconditions, UB-Free)
   ========================================================================= -/

/-- [UB_SHIFT] at 33:30: Shift amount < 64 in 'base >> 17' -/
abbrev compute_cap_tag_ob_0_Prop : Prop :=
  (((0x11#64) < (0x40#64)) = true)

/-- [UB_SHIFT] at 34:23: Shift amount < 64 in 'size << 13' -/
abbrev compute_cap_tag_ob_1_Prop : Prop :=
  ∀ (base : Word) (mix_b : Word),
    ((mix_b == (base ^^^ (base >>> (0x11#64)))) = true) → (((13#64) < (0x40#64)) = true)

/-- [UB_SHIFT] at 34:38: Shift amount < 64 in 'size >> 7' -/
abbrev compute_cap_tag_ob_2_Prop : Prop :=
  ∀ (base : Word) (mix_b : Word),
    ((mix_b == (base ^^^ (base >>> (0x11#64)))) = true) → (((7#64) < (0x40#64)) = true)

/-- [UB_SHIFT] at 35:28: Shift amount < 64 in 'raw_perms << 29' -/
abbrev compute_cap_tag_ob_3_Prop : Prop :=
  ∀ (base : Word) (size : Word) (mix_b : Word) (mix_s : Word),
    ((mix_b == (base ^^^ (base >>> (0x11#64)))) = true) → ((mix_s == ((size <<< (13#64)) ^^^ (size >>> (7#64)))) = true) → (((0x1d#64) < (0x40#64)) = true)

/-- [INTERNAL_MUST] at 42:5: Assertion 'must(idx + 3 < 64)' -/
abbrev mint_root_cap_ob_0_Prop : Prop :=
  ∀ (slot : Word) (base : Word) (size : Word) (perms : Word) (idx : Word),
    ((ValidSlot slot) = true) → ((ValidPerms perms) = true) → ((SafeRange base size) = true) → ((idx == (slot * CAP_STRIDE)) = true) → (((idx + (3#64)) < (0x40#64)) = true)

/-- [UB_BOUNDS] at 46:14: Index in bounds 'idx < 64' for 'cap_table' -/
abbrev mint_root_cap_ob_1_Prop : Prop :=
  ∀ (slot : Word) (base : Word) (size : Word) (perms : Word) (idx : Word) (raw_perms : Word) (tag : Word),
    ((ValidSlot slot) = true) → ((ValidPerms perms) = true) → ((SafeRange base size) = true) → ((idx == (slot * CAP_STRIDE)) = true) → (((idx + (3#64)) < (0x40#64)) = true) → ((raw_perms == (perms ||| CAP_ACTIVE_BIT)) = true) → ((tag == (compute_cap_tag base size raw_perms)) = true) → ((idx < (0x40#64)) = true)

/-- [UB_BOUNDS] at 47:14: Index in bounds 'idx + 1 < 64' for 'cap_table' -/
abbrev mint_root_cap_ob_2_Prop : Prop :=
  ∀ (slot : Word) (base : Word) (size : Word) (perms : Word) (idx : Word) (raw_perms : Word) (tag : Word),
    ((ValidSlot slot) = true) → ((ValidPerms perms) = true) → ((SafeRange base size) = true) → ((idx == (slot * CAP_STRIDE)) = true) → (((idx + (3#64)) < (0x40#64)) = true) → ((raw_perms == (perms ||| CAP_ACTIVE_BIT)) = true) → ((tag == (compute_cap_tag base size raw_perms)) = true) → (((idx + (1#64)) < (0x40#64)) = true)

/-- [UB_BOUNDS] at 48:14: Index in bounds 'idx + 2 < 64' for 'cap_table' -/
abbrev mint_root_cap_ob_3_Prop : Prop :=
  ∀ (slot : Word) (base : Word) (size : Word) (perms : Word) (idx : Word) (raw_perms : Word) (tag : Word),
    ((ValidSlot slot) = true) → ((ValidPerms perms) = true) → ((SafeRange base size) = true) → ((idx == (slot * CAP_STRIDE)) = true) → (((idx + (3#64)) < (0x40#64)) = true) → ((raw_perms == (perms ||| CAP_ACTIVE_BIT)) = true) → ((tag == (compute_cap_tag base size raw_perms)) = true) → (((idx + (2#64)) < (0x40#64)) = true)

/-- [UB_BOUNDS] at 49:14: Index in bounds 'idx + 3 < 64' for 'cap_table' -/
abbrev mint_root_cap_ob_4_Prop : Prop :=
  ∀ (slot : Word) (base : Word) (size : Word) (perms : Word) (idx : Word) (raw_perms : Word) (tag : Word),
    ((ValidSlot slot) = true) → ((ValidPerms perms) = true) → ((SafeRange base size) = true) → ((idx == (slot * CAP_STRIDE)) = true) → (((idx + (3#64)) < (0x40#64)) = true) → ((raw_perms == (perms ||| CAP_ACTIVE_BIT)) = true) → ((tag == (compute_cap_tag base size raw_perms)) = true) → (((idx + (3#64)) < (0x40#64)) = true)

/-- [INTERNAL_MUST] at 54:5: Assertion 'must(idx + 3 < 64)' -/
abbrev revoke_cap_ob_0_Prop : Prop :=
  ∀ (slot : Word) (idx : Word),
    ((ValidSlot slot) = true) → ((idx == (slot * CAP_STRIDE)) = true) → (((idx + (3#64)) < (0x40#64)) = true)

/-- [UB_BOUNDS] at 56:14: Index in bounds 'idx < 64' for 'cap_table' -/
abbrev revoke_cap_ob_1_Prop : Prop :=
  ∀ (slot : Word) (idx : Word) (tag : Word),
    ((ValidSlot slot) = true) → ((idx == (slot * CAP_STRIDE)) = true) → (((idx + (3#64)) < (0x40#64)) = true) → ((tag == (compute_cap_tag (0#64) (0#64) (0#64))) = true) → ((idx < (0x40#64)) = true)

/-- [UB_BOUNDS] at 57:14: Index in bounds 'idx + 1 < 64' for 'cap_table' -/
abbrev revoke_cap_ob_2_Prop : Prop :=
  ∀ (slot : Word) (idx : Word) (tag : Word),
    ((ValidSlot slot) = true) → ((idx == (slot * CAP_STRIDE)) = true) → (((idx + (3#64)) < (0x40#64)) = true) → ((tag == (compute_cap_tag (0#64) (0#64) (0#64))) = true) → (((idx + (1#64)) < (0x40#64)) = true)

/-- [UB_BOUNDS] at 58:14: Index in bounds 'idx + 2 < 64' for 'cap_table' -/
abbrev revoke_cap_ob_3_Prop : Prop :=
  ∀ (slot : Word) (idx : Word) (tag : Word),
    ((ValidSlot slot) = true) → ((idx == (slot * CAP_STRIDE)) = true) → (((idx + (3#64)) < (0x40#64)) = true) → ((tag == (compute_cap_tag (0#64) (0#64) (0#64))) = true) → (((idx + (2#64)) < (0x40#64)) = true)

/-- [UB_BOUNDS] at 59:14: Index in bounds 'idx + 3 < 64' for 'cap_table' -/
abbrev revoke_cap_ob_4_Prop : Prop :=
  ∀ (slot : Word) (idx : Word) (tag : Word),
    ((ValidSlot slot) = true) → ((idx == (slot * CAP_STRIDE)) = true) → (((idx + (3#64)) < (0x40#64)) = true) → ((tag == (compute_cap_tag (0#64) (0#64) (0#64))) = true) → (((idx + (3#64)) < (0x40#64)) = true)

/-- [INTERNAL_MUST] at 72:5: Assertion 'must(p_idx + 3 < 64)' -/
abbrev attenuate_cap_ob_0_Prop : Prop :=
  ∀ (parent_slot : Word) (child_slot : Word) (perm_mask : Word) (p_idx : Word) (c_idx : Word),
    ((ValidSlot parent_slot) = true) → ((ValidSlot child_slot) = true) → ((ValidPerms perm_mask) = true) → ((parent_slot != child_slot) = true) → ((p_idx == (parent_slot * CAP_STRIDE)) = true) → ((c_idx == (child_slot * CAP_STRIDE)) = true) → (((p_idx + (3#64)) < (0x40#64)) = true)

/-- [INTERNAL_MUST] at 73:5: Assertion 'must(c_idx + 3 < 64)' -/
abbrev attenuate_cap_ob_1_Prop : Prop :=
  ∀ (parent_slot : Word) (child_slot : Word) (perm_mask : Word) (p_idx : Word) (c_idx : Word),
    ((ValidSlot parent_slot) = true) → ((ValidSlot child_slot) = true) → ((ValidPerms perm_mask) = true) → ((parent_slot != child_slot) = true) → ((p_idx == (parent_slot * CAP_STRIDE)) = true) → ((c_idx == (child_slot * CAP_STRIDE)) = true) → (((p_idx + (3#64)) < (0x40#64)) = true) → (((c_idx + (3#64)) < (0x40#64)) = true)

/-- [UB_BOUNDS] at 75:27: Index in bounds 'p_idx < 64' for 'cap_table' -/
abbrev attenuate_cap_ob_2_Prop : Prop :=
  ∀ (parent_slot : Word) (child_slot : Word) (perm_mask : Word) (p_idx : Word) (c_idx : Word),
    ((ValidSlot parent_slot) = true) → ((ValidSlot child_slot) = true) → ((ValidPerms perm_mask) = true) → ((parent_slot != child_slot) = true) → ((p_idx == (parent_slot * CAP_STRIDE)) = true) → ((c_idx == (child_slot * CAP_STRIDE)) = true) → (((p_idx + (3#64)) < (0x40#64)) = true) → (((c_idx + (3#64)) < (0x40#64)) = true) → ((p_idx < (0x40#64)) = true)

/-- [UB_BOUNDS] at 76:27: Index in bounds 'p_idx + 1 < 64' for 'cap_table' -/
abbrev attenuate_cap_ob_3_Prop : Prop :=
  ∀ (mem : MemState) (parent_slot : Word) (child_slot : Word) (perm_mask : Word) (p_idx : Word) (c_idx : Word) (p_base : Word),
    ((ValidSlot parent_slot) = true) → ((ValidSlot child_slot) = true) → ((ValidPerms perm_mask) = true) → ((parent_slot != child_slot) = true) → ((p_idx == (parent_slot * CAP_STRIDE)) = true) → ((c_idx == (child_slot * CAP_STRIDE)) = true) → (((p_idx + (3#64)) < (0x40#64)) = true) → (((c_idx + (3#64)) < (0x40#64)) = true) → ((p_base == (mem.cap_table p_idx)) = true) → (((p_idx + (1#64)) < (0x40#64)) = true)

/-- [UB_BOUNDS] at 77:32: Index in bounds 'p_idx + 2 < 64' for 'cap_table' -/
abbrev attenuate_cap_ob_4_Prop : Prop :=
  ∀ (mem : MemState) (parent_slot : Word) (child_slot : Word) (perm_mask : Word) (p_idx : Word) (c_idx : Word) (p_base : Word) (p_size : Word),
    ((ValidSlot parent_slot) = true) → ((ValidSlot child_slot) = true) → ((ValidPerms perm_mask) = true) → ((parent_slot != child_slot) = true) → ((p_idx == (parent_slot * CAP_STRIDE)) = true) → ((c_idx == (child_slot * CAP_STRIDE)) = true) → (((p_idx + (3#64)) < (0x40#64)) = true) → (((c_idx + (3#64)) < (0x40#64)) = true) → ((p_base == (mem.cap_table p_idx)) = true) → ((p_size == (mem.cap_table (p_idx + (1#64)))) = true) → (((p_idx + (2#64)) < (0x40#64)) = true)

/-- [UB_BOUNDS] at 78:26: Index in bounds 'p_idx + 3 < 64' for 'cap_table' -/
abbrev attenuate_cap_ob_5_Prop : Prop :=
  ∀ (mem : MemState) (parent_slot : Word) (child_slot : Word) (perm_mask : Word) (p_idx : Word) (c_idx : Word) (p_base : Word) (p_size : Word) (p_raw_perms : Word),
    ((ValidSlot parent_slot) = true) → ((ValidSlot child_slot) = true) → ((ValidPerms perm_mask) = true) → ((parent_slot != child_slot) = true) → ((p_idx == (parent_slot * CAP_STRIDE)) = true) → ((c_idx == (child_slot * CAP_STRIDE)) = true) → (((p_idx + (3#64)) < (0x40#64)) = true) → (((c_idx + (3#64)) < (0x40#64)) = true) → ((p_base == (mem.cap_table p_idx)) = true) → ((p_size == (mem.cap_table (p_idx + (1#64)))) = true) → ((p_raw_perms == (mem.cap_table (p_idx + (2#64)))) = true) → (((p_idx + (3#64)) < (0x40#64)) = true)

/-- [INTERNAL_MUST] at 108:5: Assertion 'must(c_perms & ~p_perms == 0)' -/
abbrev attenuate_cap_ob_6_Prop : Prop :=
  ∀ (mem : MemState) (parent_slot : Word) (child_slot : Word) (offset : Word) (sub_size : Word) (perm_mask : Word) (p_idx : Word) (c_idx : Word) (p_base : Word) (p_size : Word) (p_raw_perms : Word) (p_tag : Word) (p_perms : Word) (c_perms : Word),
    ((ValidSlot parent_slot) = true) → ((ValidSlot child_slot) = true) → ((ValidPerms perm_mask) = true) → ((parent_slot != child_slot) = true) → ((p_idx == (parent_slot * CAP_STRIDE)) = true) → ((c_idx == (child_slot * CAP_STRIDE)) = true) → (((p_idx + (3#64)) < (0x40#64)) = true) → (((c_idx + (3#64)) < (0x40#64)) = true) → ((p_base == (mem.cap_table p_idx)) = true) → ((p_size == (mem.cap_table (p_idx + (1#64)))) = true) → ((p_raw_perms == (mem.cap_table (p_idx + (2#64)))) = true) → ((p_tag == (mem.cap_table (p_idx + (3#64)))) = true) → ((!(p_tag != (compute_cap_tag p_base p_size p_raw_perms))) = true) → ((!((p_raw_perms &&& CAP_ACTIVE_BIT) == (0#64))) = true) → ((!(p_size < offset)) = true) → ((!((p_size - offset) < sub_size)) = true) → ((!(((0xffffffffffffffff#64) - offset) < p_base)) = true) → ((p_perms == (p_raw_perms &&& CAP_PERM_MASK)) = true) → ((c_perms == (p_perms &&& perm_mask)) = true) → (((c_perms &&& (~~~p_perms)) == (0#64)) = true)

/-- [INTERNAL_MUST] at 110:5: Assertion 'must(c_base >= p_base)' -/
abbrev attenuate_cap_ob_7_Prop : Prop :=
  ∀ (mem : MemState) (parent_slot : Word) (child_slot : Word) (offset : Word) (sub_size : Word) (perm_mask : Word) (p_idx : Word) (c_idx : Word) (p_base : Word) (p_size : Word) (p_raw_perms : Word) (p_tag : Word) (p_perms : Word) (c_perms : Word) (c_base : Word),
    ((ValidSlot parent_slot) = true) → ((ValidSlot child_slot) = true) → ((ValidPerms perm_mask) = true) → ((parent_slot != child_slot) = true) → ((p_idx == (parent_slot * CAP_STRIDE)) = true) → ((c_idx == (child_slot * CAP_STRIDE)) = true) → (((p_idx + (3#64)) < (0x40#64)) = true) → (((c_idx + (3#64)) < (0x40#64)) = true) → ((p_base == (mem.cap_table p_idx)) = true) → ((p_size == (mem.cap_table (p_idx + (1#64)))) = true) → ((p_raw_perms == (mem.cap_table (p_idx + (2#64)))) = true) → ((p_tag == (mem.cap_table (p_idx + (3#64)))) = true) → ((!(p_tag != (compute_cap_tag p_base p_size p_raw_perms))) = true) → ((!((p_raw_perms &&& CAP_ACTIVE_BIT) == (0#64))) = true) → ((!(p_size < offset)) = true) → ((!((p_size - offset) < sub_size)) = true) → ((!(((0xffffffffffffffff#64) - offset) < p_base)) = true) → ((p_perms == (p_raw_perms &&& CAP_PERM_MASK)) = true) → ((c_perms == (p_perms &&& perm_mask)) = true) → (((c_perms &&& (~~~p_perms)) == (0#64)) = true) → ((c_base == (p_base + offset)) = true) → ((p_base <= c_base) = true)

/-- [INTERNAL_MUST] at 111:5: Assertion 'must(sub_size <= p_size - offset)' -/
abbrev attenuate_cap_ob_8_Prop : Prop :=
  ∀ (mem : MemState) (parent_slot : Word) (child_slot : Word) (offset : Word) (sub_size : Word) (perm_mask : Word) (p_idx : Word) (c_idx : Word) (p_base : Word) (p_size : Word) (p_raw_perms : Word) (p_tag : Word) (p_perms : Word) (c_perms : Word) (c_base : Word),
    ((ValidSlot parent_slot) = true) → ((ValidSlot child_slot) = true) → ((ValidPerms perm_mask) = true) → ((parent_slot != child_slot) = true) → ((p_idx == (parent_slot * CAP_STRIDE)) = true) → ((c_idx == (child_slot * CAP_STRIDE)) = true) → (((p_idx + (3#64)) < (0x40#64)) = true) → (((c_idx + (3#64)) < (0x40#64)) = true) → ((p_base == (mem.cap_table p_idx)) = true) → ((p_size == (mem.cap_table (p_idx + (1#64)))) = true) → ((p_raw_perms == (mem.cap_table (p_idx + (2#64)))) = true) → ((p_tag == (mem.cap_table (p_idx + (3#64)))) = true) → ((!(p_tag != (compute_cap_tag p_base p_size p_raw_perms))) = true) → ((!((p_raw_perms &&& CAP_ACTIVE_BIT) == (0#64))) = true) → ((!(p_size < offset)) = true) → ((!((p_size - offset) < sub_size)) = true) → ((!(((0xffffffffffffffff#64) - offset) < p_base)) = true) → ((p_perms == (p_raw_perms &&& CAP_PERM_MASK)) = true) → ((c_perms == (p_perms &&& perm_mask)) = true) → (((c_perms &&& (~~~p_perms)) == (0#64)) = true) → ((c_base == (p_base + offset)) = true) → ((p_base <= c_base) = true) → ((sub_size <= (p_size - offset)) = true)

/-- [UB_BOUNDS] at 116:14: Index in bounds 'c_idx < 64' for 'cap_table' -/
abbrev attenuate_cap_ob_9_Prop : Prop :=
  ∀ (mem : MemState) (parent_slot : Word) (child_slot : Word) (offset : Word) (sub_size : Word) (perm_mask : Word) (p_idx : Word) (c_idx : Word) (p_base : Word) (p_size : Word) (p_raw_perms : Word) (p_tag : Word) (p_perms : Word) (c_perms : Word) (c_base : Word) (c_raw_perms : Word) (c_tag : Word),
    ((ValidSlot parent_slot) = true) → ((ValidSlot child_slot) = true) → ((ValidPerms perm_mask) = true) → ((parent_slot != child_slot) = true) → ((p_idx == (parent_slot * CAP_STRIDE)) = true) → ((c_idx == (child_slot * CAP_STRIDE)) = true) → (((p_idx + (3#64)) < (0x40#64)) = true) → (((c_idx + (3#64)) < (0x40#64)) = true) → ((p_base == (mem.cap_table p_idx)) = true) → ((p_size == (mem.cap_table (p_idx + (1#64)))) = true) → ((p_raw_perms == (mem.cap_table (p_idx + (2#64)))) = true) → ((p_tag == (mem.cap_table (p_idx + (3#64)))) = true) → ((!(p_tag != (compute_cap_tag p_base p_size p_raw_perms))) = true) → ((!((p_raw_perms &&& CAP_ACTIVE_BIT) == (0#64))) = true) → ((!(p_size < offset)) = true) → ((!((p_size - offset) < sub_size)) = true) → ((!(((0xffffffffffffffff#64) - offset) < p_base)) = true) → ((p_perms == (p_raw_perms &&& CAP_PERM_MASK)) = true) → ((c_perms == (p_perms &&& perm_mask)) = true) → (((c_perms &&& (~~~p_perms)) == (0#64)) = true) → ((c_base == (p_base + offset)) = true) → ((p_base <= c_base) = true) → ((sub_size <= (p_size - offset)) = true) → ((c_raw_perms == (c_perms ||| CAP_ACTIVE_BIT)) = true) → ((c_tag == (compute_cap_tag c_base sub_size c_raw_perms)) = true) → ((c_idx < (0x40#64)) = true)

/-- [UB_BOUNDS] at 117:14: Index in bounds 'c_idx + 1 < 64' for 'cap_table' -/
abbrev attenuate_cap_ob_10_Prop : Prop :=
  ∀ (parent_slot : Word) (child_slot : Word) (offset : Word) (sub_size : Word) (perm_mask : Word) (p_idx : Word) (c_idx : Word) (p_base : Word) (p_size : Word) (p_raw_perms : Word) (p_tag : Word) (p_perms : Word) (c_perms : Word) (c_base : Word) (c_raw_perms : Word) (c_tag : Word),
    ((ValidSlot parent_slot) = true) → ((ValidSlot child_slot) = true) → ((ValidPerms perm_mask) = true) → ((parent_slot != child_slot) = true) → ((p_idx == (parent_slot * CAP_STRIDE)) = true) → ((c_idx == (child_slot * CAP_STRIDE)) = true) → (((p_idx + (3#64)) < (0x40#64)) = true) → (((c_idx + (3#64)) < (0x40#64)) = true) → ((!(p_tag != (compute_cap_tag p_base p_size p_raw_perms))) = true) → ((!((p_raw_perms &&& CAP_ACTIVE_BIT) == (0#64))) = true) → ((!(p_size < offset)) = true) → ((!((p_size - offset) < sub_size)) = true) → ((!(((0xffffffffffffffff#64) - offset) < p_base)) = true) → ((p_perms == (p_raw_perms &&& CAP_PERM_MASK)) = true) → ((c_perms == (p_perms &&& perm_mask)) = true) → (((c_perms &&& (~~~p_perms)) == (0#64)) = true) → ((c_base == (p_base + offset)) = true) → ((p_base <= c_base) = true) → ((sub_size <= (p_size - offset)) = true) → ((c_raw_perms == (c_perms ||| CAP_ACTIVE_BIT)) = true) → ((c_tag == (compute_cap_tag c_base sub_size c_raw_perms)) = true) → (((c_idx + (1#64)) < (0x40#64)) = true)

/-- [UB_BOUNDS] at 118:14: Index in bounds 'c_idx + 2 < 64' for 'cap_table' -/
abbrev attenuate_cap_ob_11_Prop : Prop :=
  ∀ (parent_slot : Word) (child_slot : Word) (offset : Word) (sub_size : Word) (perm_mask : Word) (p_idx : Word) (c_idx : Word) (p_base : Word) (p_size : Word) (p_raw_perms : Word) (p_tag : Word) (p_perms : Word) (c_perms : Word) (c_base : Word) (c_raw_perms : Word) (c_tag : Word),
    ((ValidSlot parent_slot) = true) → ((ValidSlot child_slot) = true) → ((ValidPerms perm_mask) = true) → ((parent_slot != child_slot) = true) → ((p_idx == (parent_slot * CAP_STRIDE)) = true) → ((c_idx == (child_slot * CAP_STRIDE)) = true) → (((p_idx + (3#64)) < (0x40#64)) = true) → (((c_idx + (3#64)) < (0x40#64)) = true) → ((!(p_tag != (compute_cap_tag p_base p_size p_raw_perms))) = true) → ((!((p_raw_perms &&& CAP_ACTIVE_BIT) == (0#64))) = true) → ((!(p_size < offset)) = true) → ((!((p_size - offset) < sub_size)) = true) → ((!(((0xffffffffffffffff#64) - offset) < p_base)) = true) → ((p_perms == (p_raw_perms &&& CAP_PERM_MASK)) = true) → ((c_perms == (p_perms &&& perm_mask)) = true) → (((c_perms &&& (~~~p_perms)) == (0#64)) = true) → ((c_base == (p_base + offset)) = true) → ((p_base <= c_base) = true) → ((sub_size <= (p_size - offset)) = true) → ((c_raw_perms == (c_perms ||| CAP_ACTIVE_BIT)) = true) → ((c_tag == (compute_cap_tag c_base sub_size c_raw_perms)) = true) → (((c_idx + (2#64)) < (0x40#64)) = true)

/-- [UB_BOUNDS] at 119:14: Index in bounds 'c_idx + 3 < 64' for 'cap_table' -/
abbrev attenuate_cap_ob_12_Prop : Prop :=
  ∀ (parent_slot : Word) (child_slot : Word) (offset : Word) (sub_size : Word) (perm_mask : Word) (p_idx : Word) (c_idx : Word) (p_base : Word) (p_size : Word) (p_raw_perms : Word) (p_tag : Word) (p_perms : Word) (c_perms : Word) (c_base : Word) (c_raw_perms : Word) (c_tag : Word),
    ((ValidSlot parent_slot) = true) → ((ValidSlot child_slot) = true) → ((ValidPerms perm_mask) = true) → ((parent_slot != child_slot) = true) → ((p_idx == (parent_slot * CAP_STRIDE)) = true) → ((c_idx == (child_slot * CAP_STRIDE)) = true) → (((p_idx + (3#64)) < (0x40#64)) = true) → (((c_idx + (3#64)) < (0x40#64)) = true) → ((!(p_tag != (compute_cap_tag p_base p_size p_raw_perms))) = true) → ((!((p_raw_perms &&& CAP_ACTIVE_BIT) == (0#64))) = true) → ((!(p_size < offset)) = true) → ((!((p_size - offset) < sub_size)) = true) → ((!(((0xffffffffffffffff#64) - offset) < p_base)) = true) → ((p_perms == (p_raw_perms &&& CAP_PERM_MASK)) = true) → ((c_perms == (p_perms &&& perm_mask)) = true) → (((c_perms &&& (~~~p_perms)) == (0#64)) = true) → ((c_base == (p_base + offset)) = true) → ((p_base <= c_base) = true) → ((sub_size <= (p_size - offset)) = true) → ((c_raw_perms == (c_perms ||| CAP_ACTIVE_BIT)) = true) → ((c_tag == (compute_cap_tag c_base sub_size c_raw_perms)) = true) → (((c_idx + (3#64)) < (0x40#64)) = true)

/-- [INTERNAL_MUST] at 131:5: Assertion 'must(idx + 3 < 64)' -/
abbrev check_cap_access_ob_0_Prop : Prop :=
  ∀ (slot : Word) (req_perms : Word) (idx : Word),
    ((ValidSlot slot) = true) → ((ValidPerms req_perms) = true) → ((req_perms != (0#64)) = true) → ((idx == (slot * CAP_STRIDE)) = true) → (((idx + (3#64)) < (0x40#64)) = true)

/-- [UB_BOUNDS] at 133:25: Index in bounds 'idx < 64' for 'cap_table' -/
abbrev check_cap_access_ob_1_Prop : Prop :=
  ∀ (slot : Word) (req_perms : Word) (idx : Word),
    ((ValidSlot slot) = true) → ((ValidPerms req_perms) = true) → ((req_perms != (0#64)) = true) → ((idx == (slot * CAP_STRIDE)) = true) → (((idx + (3#64)) < (0x40#64)) = true) → ((idx < (0x40#64)) = true)

/-- [UB_BOUNDS] at 134:25: Index in bounds 'idx + 1 < 64' for 'cap_table' -/
abbrev check_cap_access_ob_2_Prop : Prop :=
  ∀ (mem : MemState) (slot : Word) (req_perms : Word) (idx : Word) (base : Word),
    ((ValidSlot slot) = true) → ((ValidPerms req_perms) = true) → ((req_perms != (0#64)) = true) → ((idx == (slot * CAP_STRIDE)) = true) → (((idx + (3#64)) < (0x40#64)) = true) → ((base == (mem.cap_table idx)) = true) → (((idx + (1#64)) < (0x40#64)) = true)

/-- [UB_BOUNDS] at 135:30: Index in bounds 'idx + 2 < 64' for 'cap_table' -/
abbrev check_cap_access_ob_3_Prop : Prop :=
  ∀ (mem : MemState) (slot : Word) (req_perms : Word) (idx : Word) (base : Word) (size : Word),
    ((ValidSlot slot) = true) → ((ValidPerms req_perms) = true) → ((req_perms != (0#64)) = true) → ((idx == (slot * CAP_STRIDE)) = true) → (((idx + (3#64)) < (0x40#64)) = true) → ((base == (mem.cap_table idx)) = true) → ((size == (mem.cap_table (idx + (1#64)))) = true) → (((idx + (2#64)) < (0x40#64)) = true)

/-- [UB_BOUNDS] at 136:24: Index in bounds 'idx + 3 < 64' for 'cap_table' -/
abbrev check_cap_access_ob_4_Prop : Prop :=
  ∀ (mem : MemState) (slot : Word) (req_perms : Word) (idx : Word) (base : Word) (size : Word) (raw_perms : Word),
    ((ValidSlot slot) = true) → ((ValidPerms req_perms) = true) → ((req_perms != (0#64)) = true) → ((idx == (slot * CAP_STRIDE)) = true) → (((idx + (3#64)) < (0x40#64)) = true) → ((base == (mem.cap_table idx)) = true) → ((size == (mem.cap_table (idx + (1#64)))) = true) → ((raw_perms == (mem.cap_table (idx + (2#64)))) = true) → (((idx + (3#64)) < (0x40#64)) = true)

/-- Complete module proof gate: every obligation must be inhabited without `sorry`. -/
structure ProofSuite : Prop where
  compute_cap_tag_ob_0_holds : compute_cap_tag_ob_0_Prop
  compute_cap_tag_ob_1_holds : compute_cap_tag_ob_1_Prop
  compute_cap_tag_ob_2_holds : compute_cap_tag_ob_2_Prop
  compute_cap_tag_ob_3_holds : compute_cap_tag_ob_3_Prop
  mint_root_cap_ob_0_holds : mint_root_cap_ob_0_Prop
  mint_root_cap_ob_1_holds : mint_root_cap_ob_1_Prop
  mint_root_cap_ob_2_holds : mint_root_cap_ob_2_Prop
  mint_root_cap_ob_3_holds : mint_root_cap_ob_3_Prop
  mint_root_cap_ob_4_holds : mint_root_cap_ob_4_Prop
  revoke_cap_ob_0_holds : revoke_cap_ob_0_Prop
  revoke_cap_ob_1_holds : revoke_cap_ob_1_Prop
  revoke_cap_ob_2_holds : revoke_cap_ob_2_Prop
  revoke_cap_ob_3_holds : revoke_cap_ob_3_Prop
  revoke_cap_ob_4_holds : revoke_cap_ob_4_Prop
  attenuate_cap_ob_0_holds : attenuate_cap_ob_0_Prop
  attenuate_cap_ob_1_holds : attenuate_cap_ob_1_Prop
  attenuate_cap_ob_2_holds : attenuate_cap_ob_2_Prop
  attenuate_cap_ob_3_holds : attenuate_cap_ob_3_Prop
  attenuate_cap_ob_4_holds : attenuate_cap_ob_4_Prop
  attenuate_cap_ob_5_holds : attenuate_cap_ob_5_Prop
  attenuate_cap_ob_6_holds : attenuate_cap_ob_6_Prop
  attenuate_cap_ob_7_holds : attenuate_cap_ob_7_Prop
  attenuate_cap_ob_8_holds : attenuate_cap_ob_8_Prop
  attenuate_cap_ob_9_holds : attenuate_cap_ob_9_Prop
  attenuate_cap_ob_10_holds : attenuate_cap_ob_10_Prop
  attenuate_cap_ob_11_holds : attenuate_cap_ob_11_Prop
  attenuate_cap_ob_12_holds : attenuate_cap_ob_12_Prop
  check_cap_access_ob_0_holds : check_cap_access_ob_0_Prop
  check_cap_access_ob_1_holds : check_cap_access_ob_1_Prop
  check_cap_access_ob_2_holds : check_cap_access_ob_2_Prop
  check_cap_access_ob_3_holds : check_cap_access_ob_3_Prop
  check_cap_access_ob_4_holds : check_cap_access_ob_4_Prop

end CapabilityVault
