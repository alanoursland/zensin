/- Auto-generated Lean 4 formal model and proof obligations for `CapabilityVault`.
   Every `must(...)`, contract boundary, and UB-safety check in `.zs` becomes
   an explicit Lean 4 theorem obligation below. -/

namespace CapabilityVault

abbrev Word := BitVec 64

abbrev MAX_CAPS : Word := (0x10#64)
abbrev CAP_STRIDE : Word := (4#64)
abbrev CAP_ACTIVE_BIT : Word := (8#64)
abbrev CAP_PERM_MASK : Word := (7#64)
abbrev CAP_MAGIC : Word := (0x9e3779b97f4a7c15#64)
abbrev STATUS_OK : Word := (1#64)
abbrev STATUS_DENIED : Word := (0#64)
abbrev STATUS_CORRUPT_FAULT : Word := (0xdead#64)

/- Contiguous memory state record -/
structure MemState where
  cap_table : Word → Word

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

/- =========================================================================
   Extracted Proof Obligations (`must`, Preconditions, Postconditions, UB-Free)
   ========================================================================= -/

/-- [UB_SHIFT] at 33:30: Shift amount < 64 in 'base >> 17' -/
abbrev compute_cap_tag_ob_0_Prop : Prop :=
  (((0x11#64) < (0x40#64)) = true)

/-- [UB_SHIFT] at 34:23: Shift amount < 64 in 'size << 13' -/
abbrev compute_cap_tag_ob_1_Prop : Prop :=
  ∀ (base : Word) (mix_b : Word) (h0 : ((mix_b == (base ^^^ (base >>> (0x11#64)))) = true)),
    (((13#64) < (0x40#64)) = true)

/-- [UB_SHIFT] at 34:38: Shift amount < 64 in 'size >> 7' -/
abbrev compute_cap_tag_ob_2_Prop : Prop :=
  ∀ (base : Word) (mix_b : Word) (h0 : ((mix_b == (base ^^^ (base >>> (0x11#64)))) = true)),
    (((7#64) < (0x40#64)) = true)

/-- [UB_SHIFT] at 35:28: Shift amount < 64 in 'raw_perms << 29' -/
abbrev compute_cap_tag_ob_3_Prop : Prop :=
  ∀ (base : Word) (size : Word) (mix_b : Word) (mix_s : Word) (h0 : ((mix_b == (base ^^^ (base >>> (0x11#64)))) = true)) (h1 : ((mix_s == ((size <<< (13#64)) ^^^ (size >>> (7#64)))) = true)),
    (((0x1d#64) < (0x40#64)) = true)

/-- [INTERNAL_MUST] at 42:5: Assertion 'must(idx + 3 < 64)' -/
abbrev mint_root_cap_ob_0_Prop : Prop :=
  ∀ (slot : Word) (base : Word) (size : Word) (perms : Word) (idx : Word) (h0 : ((ValidSlot slot) = true)) (h1 : ((ValidPerms perms) = true)) (h2 : ((SafeRange base size) = true)) (h3 : ((idx == (slot * CAP_STRIDE)) = true)),
    (((idx + (3#64)) < (0x40#64)) = true)

/-- [UB_BOUNDS] at 46:14: Index in bounds 'idx < 64' for 'cap_table' -/
abbrev mint_root_cap_ob_1_Prop : Prop :=
  ∀ (slot : Word) (base : Word) (size : Word) (perms : Word) (idx : Word) (raw_perms : Word) (tag : Word) (h0 : ((ValidSlot slot) = true)) (h1 : ((ValidPerms perms) = true)) (h2 : ((SafeRange base size) = true)) (h3 : ((idx == (slot * CAP_STRIDE)) = true)) (h4 : (((idx + (3#64)) < (0x40#64)) = true)) (h5 : ((raw_perms == (perms ||| CAP_ACTIVE_BIT)) = true)) (h6 : ((tag == (compute_cap_tag base size raw_perms)) = true)),
    ((idx < (0x40#64)) = true)

/-- [UB_BOUNDS] at 47:14: Index in bounds 'idx + 1 < 64' for 'cap_table' -/
abbrev mint_root_cap_ob_2_Prop : Prop :=
  ∀ (slot : Word) (base : Word) (size : Word) (perms : Word) (idx : Word) (raw_perms : Word) (tag : Word) (h0 : ((ValidSlot slot) = true)) (h1 : ((ValidPerms perms) = true)) (h2 : ((SafeRange base size) = true)) (h3 : ((idx == (slot * CAP_STRIDE)) = true)) (h4 : (((idx + (3#64)) < (0x40#64)) = true)) (h5 : ((raw_perms == (perms ||| CAP_ACTIVE_BIT)) = true)) (h6 : ((tag == (compute_cap_tag base size raw_perms)) = true)),
    (((idx + (1#64)) < (0x40#64)) = true)

/-- [UB_BOUNDS] at 48:14: Index in bounds 'idx + 2 < 64' for 'cap_table' -/
abbrev mint_root_cap_ob_3_Prop : Prop :=
  ∀ (slot : Word) (base : Word) (size : Word) (perms : Word) (idx : Word) (raw_perms : Word) (tag : Word) (h0 : ((ValidSlot slot) = true)) (h1 : ((ValidPerms perms) = true)) (h2 : ((SafeRange base size) = true)) (h3 : ((idx == (slot * CAP_STRIDE)) = true)) (h4 : (((idx + (3#64)) < (0x40#64)) = true)) (h5 : ((raw_perms == (perms ||| CAP_ACTIVE_BIT)) = true)) (h6 : ((tag == (compute_cap_tag base size raw_perms)) = true)),
    (((idx + (2#64)) < (0x40#64)) = true)

/-- [UB_BOUNDS] at 49:14: Index in bounds 'idx + 3 < 64' for 'cap_table' -/
abbrev mint_root_cap_ob_4_Prop : Prop :=
  ∀ (slot : Word) (base : Word) (size : Word) (perms : Word) (idx : Word) (raw_perms : Word) (tag : Word) (h0 : ((ValidSlot slot) = true)) (h1 : ((ValidPerms perms) = true)) (h2 : ((SafeRange base size) = true)) (h3 : ((idx == (slot * CAP_STRIDE)) = true)) (h4 : (((idx + (3#64)) < (0x40#64)) = true)) (h5 : ((raw_perms == (perms ||| CAP_ACTIVE_BIT)) = true)) (h6 : ((tag == (compute_cap_tag base size raw_perms)) = true)),
    (((idx + (3#64)) < (0x40#64)) = true)

/-- [INTERNAL_MUST] at 54:5: Assertion 'must(idx + 3 < 64)' -/
abbrev revoke_cap_ob_0_Prop : Prop :=
  ∀ (slot : Word) (idx : Word) (h0 : ((ValidSlot slot) = true)) (h1 : ((idx == (slot * CAP_STRIDE)) = true)),
    (((idx + (3#64)) < (0x40#64)) = true)

/-- [UB_BOUNDS] at 56:14: Index in bounds 'idx < 64' for 'cap_table' -/
abbrev revoke_cap_ob_1_Prop : Prop :=
  ∀ (slot : Word) (idx : Word) (tag : Word) (h0 : ((ValidSlot slot) = true)) (h1 : ((idx == (slot * CAP_STRIDE)) = true)) (h2 : (((idx + (3#64)) < (0x40#64)) = true)) (h3 : ((tag == (compute_cap_tag (0#64) (0#64) (0#64))) = true)),
    ((idx < (0x40#64)) = true)

/-- [UB_BOUNDS] at 57:14: Index in bounds 'idx + 1 < 64' for 'cap_table' -/
abbrev revoke_cap_ob_2_Prop : Prop :=
  ∀ (slot : Word) (idx : Word) (tag : Word) (h0 : ((ValidSlot slot) = true)) (h1 : ((idx == (slot * CAP_STRIDE)) = true)) (h2 : (((idx + (3#64)) < (0x40#64)) = true)) (h3 : ((tag == (compute_cap_tag (0#64) (0#64) (0#64))) = true)),
    (((idx + (1#64)) < (0x40#64)) = true)

/-- [UB_BOUNDS] at 58:14: Index in bounds 'idx + 2 < 64' for 'cap_table' -/
abbrev revoke_cap_ob_3_Prop : Prop :=
  ∀ (slot : Word) (idx : Word) (tag : Word) (h0 : ((ValidSlot slot) = true)) (h1 : ((idx == (slot * CAP_STRIDE)) = true)) (h2 : (((idx + (3#64)) < (0x40#64)) = true)) (h3 : ((tag == (compute_cap_tag (0#64) (0#64) (0#64))) = true)),
    (((idx + (2#64)) < (0x40#64)) = true)

/-- [UB_BOUNDS] at 59:14: Index in bounds 'idx + 3 < 64' for 'cap_table' -/
abbrev revoke_cap_ob_4_Prop : Prop :=
  ∀ (slot : Word) (idx : Word) (tag : Word) (h0 : ((ValidSlot slot) = true)) (h1 : ((idx == (slot * CAP_STRIDE)) = true)) (h2 : (((idx + (3#64)) < (0x40#64)) = true)) (h3 : ((tag == (compute_cap_tag (0#64) (0#64) (0#64))) = true)),
    (((idx + (3#64)) < (0x40#64)) = true)

/-- [INTERNAL_MUST] at 72:5: Assertion 'must(p_idx + 3 < 64)' -/
abbrev attenuate_cap_ob_0_Prop : Prop :=
  ∀ (parent_slot : Word) (child_slot : Word) (perm_mask : Word) (p_idx : Word) (c_idx : Word) (h0 : ((ValidSlot parent_slot) = true)) (h1 : ((ValidSlot child_slot) = true)) (h2 : ((ValidPerms perm_mask) = true)) (h3 : ((parent_slot != child_slot) = true)) (h4 : ((p_idx == (parent_slot * CAP_STRIDE)) = true)) (h5 : ((c_idx == (child_slot * CAP_STRIDE)) = true)),
    (((p_idx + (3#64)) < (0x40#64)) = true)

/-- [INTERNAL_MUST] at 73:5: Assertion 'must(c_idx + 3 < 64)' -/
abbrev attenuate_cap_ob_1_Prop : Prop :=
  ∀ (parent_slot : Word) (child_slot : Word) (perm_mask : Word) (p_idx : Word) (c_idx : Word) (h0 : ((ValidSlot parent_slot) = true)) (h1 : ((ValidSlot child_slot) = true)) (h2 : ((ValidPerms perm_mask) = true)) (h3 : ((parent_slot != child_slot) = true)) (h4 : ((p_idx == (parent_slot * CAP_STRIDE)) = true)) (h5 : ((c_idx == (child_slot * CAP_STRIDE)) = true)) (h6 : (((p_idx + (3#64)) < (0x40#64)) = true)),
    (((c_idx + (3#64)) < (0x40#64)) = true)

/-- [UB_BOUNDS] at 75:27: Index in bounds 'p_idx < 64' for 'cap_table' -/
abbrev attenuate_cap_ob_2_Prop : Prop :=
  ∀ (parent_slot : Word) (child_slot : Word) (perm_mask : Word) (p_idx : Word) (c_idx : Word) (h0 : ((ValidSlot parent_slot) = true)) (h1 : ((ValidSlot child_slot) = true)) (h2 : ((ValidPerms perm_mask) = true)) (h3 : ((parent_slot != child_slot) = true)) (h4 : ((p_idx == (parent_slot * CAP_STRIDE)) = true)) (h5 : ((c_idx == (child_slot * CAP_STRIDE)) = true)) (h6 : (((p_idx + (3#64)) < (0x40#64)) = true)) (h7 : (((c_idx + (3#64)) < (0x40#64)) = true)),
    ((p_idx < (0x40#64)) = true)

/-- [UB_BOUNDS] at 76:27: Index in bounds 'p_idx + 1 < 64' for 'cap_table' -/
abbrev attenuate_cap_ob_3_Prop : Prop :=
  ∀ (mem : MemState) (parent_slot : Word) (child_slot : Word) (perm_mask : Word) (p_idx : Word) (c_idx : Word) (p_base : Word) (h0 : ((ValidSlot parent_slot) = true)) (h1 : ((ValidSlot child_slot) = true)) (h2 : ((ValidPerms perm_mask) = true)) (h3 : ((parent_slot != child_slot) = true)) (h4 : ((p_idx == (parent_slot * CAP_STRIDE)) = true)) (h5 : ((c_idx == (child_slot * CAP_STRIDE)) = true)) (h6 : (((p_idx + (3#64)) < (0x40#64)) = true)) (h7 : (((c_idx + (3#64)) < (0x40#64)) = true)) (h8 : ((p_base == (mem.cap_table p_idx)) = true)),
    (((p_idx + (1#64)) < (0x40#64)) = true)

/-- [UB_BOUNDS] at 77:32: Index in bounds 'p_idx + 2 < 64' for 'cap_table' -/
abbrev attenuate_cap_ob_4_Prop : Prop :=
  ∀ (mem : MemState) (parent_slot : Word) (child_slot : Word) (perm_mask : Word) (p_idx : Word) (c_idx : Word) (p_base : Word) (p_size : Word) (h0 : ((ValidSlot parent_slot) = true)) (h1 : ((ValidSlot child_slot) = true)) (h2 : ((ValidPerms perm_mask) = true)) (h3 : ((parent_slot != child_slot) = true)) (h4 : ((p_idx == (parent_slot * CAP_STRIDE)) = true)) (h5 : ((c_idx == (child_slot * CAP_STRIDE)) = true)) (h6 : (((p_idx + (3#64)) < (0x40#64)) = true)) (h7 : (((c_idx + (3#64)) < (0x40#64)) = true)) (h8 : ((p_base == (mem.cap_table p_idx)) = true)) (h9 : ((p_size == (mem.cap_table (p_idx + (1#64)))) = true)),
    (((p_idx + (2#64)) < (0x40#64)) = true)

/-- [UB_BOUNDS] at 78:26: Index in bounds 'p_idx + 3 < 64' for 'cap_table' -/
abbrev attenuate_cap_ob_5_Prop : Prop :=
  ∀ (mem : MemState) (parent_slot : Word) (child_slot : Word) (perm_mask : Word) (p_idx : Word) (c_idx : Word) (p_base : Word) (p_size : Word) (p_raw_perms : Word) (h0 : ((ValidSlot parent_slot) = true)) (h1 : ((ValidSlot child_slot) = true)) (h2 : ((ValidPerms perm_mask) = true)) (h3 : ((parent_slot != child_slot) = true)) (h4 : ((p_idx == (parent_slot * CAP_STRIDE)) = true)) (h5 : ((c_idx == (child_slot * CAP_STRIDE)) = true)) (h6 : (((p_idx + (3#64)) < (0x40#64)) = true)) (h7 : (((c_idx + (3#64)) < (0x40#64)) = true)) (h8 : ((p_base == (mem.cap_table p_idx)) = true)) (h9 : ((p_size == (mem.cap_table (p_idx + (1#64)))) = true)) (h10 : ((p_raw_perms == (mem.cap_table (p_idx + (2#64)))) = true)),
    (((p_idx + (3#64)) < (0x40#64)) = true)

/-- [INTERNAL_MUST] at 108:5: Assertion 'must(c_perms & ~p_perms == 0)' -/
abbrev attenuate_cap_ob_6_Prop : Prop :=
  ∀ (mem : MemState) (parent_slot : Word) (child_slot : Word) (offset : Word) (sub_size : Word) (perm_mask : Word) (p_idx : Word) (c_idx : Word) (p_base : Word) (p_size : Word) (p_raw_perms : Word) (p_tag : Word) (p_perms : Word) (c_perms : Word) (h0 : ((ValidSlot parent_slot) = true)) (h1 : ((ValidSlot child_slot) = true)) (h2 : ((ValidPerms perm_mask) = true)) (h3 : ((parent_slot != child_slot) = true)) (h4 : ((p_idx == (parent_slot * CAP_STRIDE)) = true)) (h5 : ((c_idx == (child_slot * CAP_STRIDE)) = true)) (h6 : (((p_idx + (3#64)) < (0x40#64)) = true)) (h7 : (((c_idx + (3#64)) < (0x40#64)) = true)) (h8 : ((p_base == (mem.cap_table p_idx)) = true)) (h9 : ((p_size == (mem.cap_table (p_idx + (1#64)))) = true)) (h10 : ((p_raw_perms == (mem.cap_table (p_idx + (2#64)))) = true)) (h11 : ((p_tag == (mem.cap_table (p_idx + (3#64)))) = true)) (h12 : ((!(p_tag != (compute_cap_tag p_base p_size p_raw_perms))) = true)) (h13 : ((!((p_raw_perms &&& CAP_ACTIVE_BIT) == (0#64))) = true)) (h14 : ((!(p_size < offset)) = true)) (h15 : ((!((p_size - offset) < sub_size)) = true)) (h16 : ((!(((0xffffffffffffffff#64) - offset) < p_base)) = true)) (h17 : ((p_perms == (p_raw_perms &&& CAP_PERM_MASK)) = true)) (h18 : ((c_perms == (p_perms &&& perm_mask)) = true)),
    (((c_perms &&& (~~~p_perms)) == (0#64)) = true)

/-- [INTERNAL_MUST] at 110:5: Assertion 'must(c_base >= p_base)' -/
abbrev attenuate_cap_ob_7_Prop : Prop :=
  ∀ (mem : MemState) (parent_slot : Word) (child_slot : Word) (offset : Word) (sub_size : Word) (perm_mask : Word) (p_idx : Word) (c_idx : Word) (p_base : Word) (p_size : Word) (p_raw_perms : Word) (p_tag : Word) (p_perms : Word) (c_perms : Word) (c_base : Word) (h0 : ((ValidSlot parent_slot) = true)) (h1 : ((ValidSlot child_slot) = true)) (h2 : ((ValidPerms perm_mask) = true)) (h3 : ((parent_slot != child_slot) = true)) (h4 : ((p_idx == (parent_slot * CAP_STRIDE)) = true)) (h5 : ((c_idx == (child_slot * CAP_STRIDE)) = true)) (h6 : (((p_idx + (3#64)) < (0x40#64)) = true)) (h7 : (((c_idx + (3#64)) < (0x40#64)) = true)) (h8 : ((p_base == (mem.cap_table p_idx)) = true)) (h9 : ((p_size == (mem.cap_table (p_idx + (1#64)))) = true)) (h10 : ((p_raw_perms == (mem.cap_table (p_idx + (2#64)))) = true)) (h11 : ((p_tag == (mem.cap_table (p_idx + (3#64)))) = true)) (h12 : ((!(p_tag != (compute_cap_tag p_base p_size p_raw_perms))) = true)) (h13 : ((!((p_raw_perms &&& CAP_ACTIVE_BIT) == (0#64))) = true)) (h14 : ((!(p_size < offset)) = true)) (h15 : ((!((p_size - offset) < sub_size)) = true)) (h16 : ((!(((0xffffffffffffffff#64) - offset) < p_base)) = true)) (h17 : ((p_perms == (p_raw_perms &&& CAP_PERM_MASK)) = true)) (h18 : ((c_perms == (p_perms &&& perm_mask)) = true)) (h19 : (((c_perms &&& (~~~p_perms)) == (0#64)) = true)) (h20 : ((c_base == (p_base + offset)) = true)),
    ((p_base <= c_base) = true)

/-- [INTERNAL_MUST] at 111:5: Assertion 'must(sub_size <= p_size - offset)' -/
abbrev attenuate_cap_ob_8_Prop : Prop :=
  ∀ (mem : MemState) (parent_slot : Word) (child_slot : Word) (offset : Word) (sub_size : Word) (perm_mask : Word) (p_idx : Word) (c_idx : Word) (p_base : Word) (p_size : Word) (p_raw_perms : Word) (p_tag : Word) (p_perms : Word) (c_perms : Word) (c_base : Word) (h0 : ((ValidSlot parent_slot) = true)) (h1 : ((ValidSlot child_slot) = true)) (h2 : ((ValidPerms perm_mask) = true)) (h3 : ((parent_slot != child_slot) = true)) (h4 : ((p_idx == (parent_slot * CAP_STRIDE)) = true)) (h5 : ((c_idx == (child_slot * CAP_STRIDE)) = true)) (h6 : (((p_idx + (3#64)) < (0x40#64)) = true)) (h7 : (((c_idx + (3#64)) < (0x40#64)) = true)) (h8 : ((p_base == (mem.cap_table p_idx)) = true)) (h9 : ((p_size == (mem.cap_table (p_idx + (1#64)))) = true)) (h10 : ((p_raw_perms == (mem.cap_table (p_idx + (2#64)))) = true)) (h11 : ((p_tag == (mem.cap_table (p_idx + (3#64)))) = true)) (h12 : ((!(p_tag != (compute_cap_tag p_base p_size p_raw_perms))) = true)) (h13 : ((!((p_raw_perms &&& CAP_ACTIVE_BIT) == (0#64))) = true)) (h14 : ((!(p_size < offset)) = true)) (h15 : ((!((p_size - offset) < sub_size)) = true)) (h16 : ((!(((0xffffffffffffffff#64) - offset) < p_base)) = true)) (h17 : ((p_perms == (p_raw_perms &&& CAP_PERM_MASK)) = true)) (h18 : ((c_perms == (p_perms &&& perm_mask)) = true)) (h19 : (((c_perms &&& (~~~p_perms)) == (0#64)) = true)) (h20 : ((c_base == (p_base + offset)) = true)) (h21 : ((p_base <= c_base) = true)),
    ((sub_size <= (p_size - offset)) = true)

/-- [UB_BOUNDS] at 116:14: Index in bounds 'c_idx < 64' for 'cap_table' -/
abbrev attenuate_cap_ob_9_Prop : Prop :=
  ∀ (mem : MemState) (parent_slot : Word) (child_slot : Word) (offset : Word) (sub_size : Word) (perm_mask : Word) (p_idx : Word) (c_idx : Word) (p_base : Word) (p_size : Word) (p_raw_perms : Word) (p_tag : Word) (p_perms : Word) (c_perms : Word) (c_base : Word) (c_raw_perms : Word) (c_tag : Word) (h0 : ((ValidSlot parent_slot) = true)) (h1 : ((ValidSlot child_slot) = true)) (h2 : ((ValidPerms perm_mask) = true)) (h3 : ((parent_slot != child_slot) = true)) (h4 : ((p_idx == (parent_slot * CAP_STRIDE)) = true)) (h5 : ((c_idx == (child_slot * CAP_STRIDE)) = true)) (h6 : (((p_idx + (3#64)) < (0x40#64)) = true)) (h7 : (((c_idx + (3#64)) < (0x40#64)) = true)) (h8 : ((p_base == (mem.cap_table p_idx)) = true)) (h9 : ((p_size == (mem.cap_table (p_idx + (1#64)))) = true)) (h10 : ((p_raw_perms == (mem.cap_table (p_idx + (2#64)))) = true)) (h11 : ((p_tag == (mem.cap_table (p_idx + (3#64)))) = true)) (h12 : ((!(p_tag != (compute_cap_tag p_base p_size p_raw_perms))) = true)) (h13 : ((!((p_raw_perms &&& CAP_ACTIVE_BIT) == (0#64))) = true)) (h14 : ((!(p_size < offset)) = true)) (h15 : ((!((p_size - offset) < sub_size)) = true)) (h16 : ((!(((0xffffffffffffffff#64) - offset) < p_base)) = true)) (h17 : ((p_perms == (p_raw_perms &&& CAP_PERM_MASK)) = true)) (h18 : ((c_perms == (p_perms &&& perm_mask)) = true)) (h19 : (((c_perms &&& (~~~p_perms)) == (0#64)) = true)) (h20 : ((c_base == (p_base + offset)) = true)) (h21 : ((p_base <= c_base) = true)) (h22 : ((sub_size <= (p_size - offset)) = true)) (h23 : ((c_raw_perms == (c_perms ||| CAP_ACTIVE_BIT)) = true)) (h24 : ((c_tag == (compute_cap_tag c_base sub_size c_raw_perms)) = true)),
    ((c_idx < (0x40#64)) = true)

/-- [UB_BOUNDS] at 117:14: Index in bounds 'c_idx + 1 < 64' for 'cap_table' -/
abbrev attenuate_cap_ob_10_Prop : Prop :=
  ∀ (parent_slot : Word) (child_slot : Word) (offset : Word) (sub_size : Word) (perm_mask : Word) (p_idx : Word) (c_idx : Word) (p_base : Word) (p_size : Word) (p_raw_perms : Word) (p_tag : Word) (p_perms : Word) (c_perms : Word) (c_base : Word) (c_raw_perms : Word) (c_tag : Word) (h0 : ((ValidSlot parent_slot) = true)) (h1 : ((ValidSlot child_slot) = true)) (h2 : ((ValidPerms perm_mask) = true)) (h3 : ((parent_slot != child_slot) = true)) (h4 : ((p_idx == (parent_slot * CAP_STRIDE)) = true)) (h5 : ((c_idx == (child_slot * CAP_STRIDE)) = true)) (h6 : (((p_idx + (3#64)) < (0x40#64)) = true)) (h7 : (((c_idx + (3#64)) < (0x40#64)) = true)) (h8 : ((!(p_tag != (compute_cap_tag p_base p_size p_raw_perms))) = true)) (h9 : ((!((p_raw_perms &&& CAP_ACTIVE_BIT) == (0#64))) = true)) (h10 : ((!(p_size < offset)) = true)) (h11 : ((!((p_size - offset) < sub_size)) = true)) (h12 : ((!(((0xffffffffffffffff#64) - offset) < p_base)) = true)) (h13 : ((p_perms == (p_raw_perms &&& CAP_PERM_MASK)) = true)) (h14 : ((c_perms == (p_perms &&& perm_mask)) = true)) (h15 : (((c_perms &&& (~~~p_perms)) == (0#64)) = true)) (h16 : ((c_base == (p_base + offset)) = true)) (h17 : ((p_base <= c_base) = true)) (h18 : ((sub_size <= (p_size - offset)) = true)) (h19 : ((c_raw_perms == (c_perms ||| CAP_ACTIVE_BIT)) = true)) (h20 : ((c_tag == (compute_cap_tag c_base sub_size c_raw_perms)) = true)),
    (((c_idx + (1#64)) < (0x40#64)) = true)

/-- [UB_BOUNDS] at 118:14: Index in bounds 'c_idx + 2 < 64' for 'cap_table' -/
abbrev attenuate_cap_ob_11_Prop : Prop :=
  ∀ (parent_slot : Word) (child_slot : Word) (offset : Word) (sub_size : Word) (perm_mask : Word) (p_idx : Word) (c_idx : Word) (p_base : Word) (p_size : Word) (p_raw_perms : Word) (p_tag : Word) (p_perms : Word) (c_perms : Word) (c_base : Word) (c_raw_perms : Word) (c_tag : Word) (h0 : ((ValidSlot parent_slot) = true)) (h1 : ((ValidSlot child_slot) = true)) (h2 : ((ValidPerms perm_mask) = true)) (h3 : ((parent_slot != child_slot) = true)) (h4 : ((p_idx == (parent_slot * CAP_STRIDE)) = true)) (h5 : ((c_idx == (child_slot * CAP_STRIDE)) = true)) (h6 : (((p_idx + (3#64)) < (0x40#64)) = true)) (h7 : (((c_idx + (3#64)) < (0x40#64)) = true)) (h8 : ((!(p_tag != (compute_cap_tag p_base p_size p_raw_perms))) = true)) (h9 : ((!((p_raw_perms &&& CAP_ACTIVE_BIT) == (0#64))) = true)) (h10 : ((!(p_size < offset)) = true)) (h11 : ((!((p_size - offset) < sub_size)) = true)) (h12 : ((!(((0xffffffffffffffff#64) - offset) < p_base)) = true)) (h13 : ((p_perms == (p_raw_perms &&& CAP_PERM_MASK)) = true)) (h14 : ((c_perms == (p_perms &&& perm_mask)) = true)) (h15 : (((c_perms &&& (~~~p_perms)) == (0#64)) = true)) (h16 : ((c_base == (p_base + offset)) = true)) (h17 : ((p_base <= c_base) = true)) (h18 : ((sub_size <= (p_size - offset)) = true)) (h19 : ((c_raw_perms == (c_perms ||| CAP_ACTIVE_BIT)) = true)) (h20 : ((c_tag == (compute_cap_tag c_base sub_size c_raw_perms)) = true)),
    (((c_idx + (2#64)) < (0x40#64)) = true)

/-- [UB_BOUNDS] at 119:14: Index in bounds 'c_idx + 3 < 64' for 'cap_table' -/
abbrev attenuate_cap_ob_12_Prop : Prop :=
  ∀ (parent_slot : Word) (child_slot : Word) (offset : Word) (sub_size : Word) (perm_mask : Word) (p_idx : Word) (c_idx : Word) (p_base : Word) (p_size : Word) (p_raw_perms : Word) (p_tag : Word) (p_perms : Word) (c_perms : Word) (c_base : Word) (c_raw_perms : Word) (c_tag : Word) (h0 : ((ValidSlot parent_slot) = true)) (h1 : ((ValidSlot child_slot) = true)) (h2 : ((ValidPerms perm_mask) = true)) (h3 : ((parent_slot != child_slot) = true)) (h4 : ((p_idx == (parent_slot * CAP_STRIDE)) = true)) (h5 : ((c_idx == (child_slot * CAP_STRIDE)) = true)) (h6 : (((p_idx + (3#64)) < (0x40#64)) = true)) (h7 : (((c_idx + (3#64)) < (0x40#64)) = true)) (h8 : ((!(p_tag != (compute_cap_tag p_base p_size p_raw_perms))) = true)) (h9 : ((!((p_raw_perms &&& CAP_ACTIVE_BIT) == (0#64))) = true)) (h10 : ((!(p_size < offset)) = true)) (h11 : ((!((p_size - offset) < sub_size)) = true)) (h12 : ((!(((0xffffffffffffffff#64) - offset) < p_base)) = true)) (h13 : ((p_perms == (p_raw_perms &&& CAP_PERM_MASK)) = true)) (h14 : ((c_perms == (p_perms &&& perm_mask)) = true)) (h15 : (((c_perms &&& (~~~p_perms)) == (0#64)) = true)) (h16 : ((c_base == (p_base + offset)) = true)) (h17 : ((p_base <= c_base) = true)) (h18 : ((sub_size <= (p_size - offset)) = true)) (h19 : ((c_raw_perms == (c_perms ||| CAP_ACTIVE_BIT)) = true)) (h20 : ((c_tag == (compute_cap_tag c_base sub_size c_raw_perms)) = true)),
    (((c_idx + (3#64)) < (0x40#64)) = true)

/-- [INTERNAL_MUST] at 131:5: Assertion 'must(idx + 3 < 64)' -/
abbrev check_cap_access_ob_0_Prop : Prop :=
  ∀ (slot : Word) (req_perms : Word) (idx : Word) (h0 : ((ValidSlot slot) = true)) (h1 : ((ValidPerms req_perms) = true)) (h2 : ((req_perms != (0#64)) = true)) (h3 : ((idx == (slot * CAP_STRIDE)) = true)),
    (((idx + (3#64)) < (0x40#64)) = true)

/-- [UB_BOUNDS] at 133:25: Index in bounds 'idx < 64' for 'cap_table' -/
abbrev check_cap_access_ob_1_Prop : Prop :=
  ∀ (slot : Word) (req_perms : Word) (idx : Word) (h0 : ((ValidSlot slot) = true)) (h1 : ((ValidPerms req_perms) = true)) (h2 : ((req_perms != (0#64)) = true)) (h3 : ((idx == (slot * CAP_STRIDE)) = true)) (h4 : (((idx + (3#64)) < (0x40#64)) = true)),
    ((idx < (0x40#64)) = true)

/-- [UB_BOUNDS] at 134:25: Index in bounds 'idx + 1 < 64' for 'cap_table' -/
abbrev check_cap_access_ob_2_Prop : Prop :=
  ∀ (mem : MemState) (slot : Word) (req_perms : Word) (idx : Word) (base : Word) (h0 : ((ValidSlot slot) = true)) (h1 : ((ValidPerms req_perms) = true)) (h2 : ((req_perms != (0#64)) = true)) (h3 : ((idx == (slot * CAP_STRIDE)) = true)) (h4 : (((idx + (3#64)) < (0x40#64)) = true)) (h5 : ((base == (mem.cap_table idx)) = true)),
    (((idx + (1#64)) < (0x40#64)) = true)

/-- [UB_BOUNDS] at 135:30: Index in bounds 'idx + 2 < 64' for 'cap_table' -/
abbrev check_cap_access_ob_3_Prop : Prop :=
  ∀ (mem : MemState) (slot : Word) (req_perms : Word) (idx : Word) (base : Word) (size : Word) (h0 : ((ValidSlot slot) = true)) (h1 : ((ValidPerms req_perms) = true)) (h2 : ((req_perms != (0#64)) = true)) (h3 : ((idx == (slot * CAP_STRIDE)) = true)) (h4 : (((idx + (3#64)) < (0x40#64)) = true)) (h5 : ((base == (mem.cap_table idx)) = true)) (h6 : ((size == (mem.cap_table (idx + (1#64)))) = true)),
    (((idx + (2#64)) < (0x40#64)) = true)

/-- [UB_BOUNDS] at 136:24: Index in bounds 'idx + 3 < 64' for 'cap_table' -/
abbrev check_cap_access_ob_4_Prop : Prop :=
  ∀ (mem : MemState) (slot : Word) (req_perms : Word) (idx : Word) (base : Word) (size : Word) (raw_perms : Word) (h0 : ((ValidSlot slot) = true)) (h1 : ((ValidPerms req_perms) = true)) (h2 : ((req_perms != (0#64)) = true)) (h3 : ((idx == (slot * CAP_STRIDE)) = true)) (h4 : (((idx + (3#64)) < (0x40#64)) = true)) (h5 : ((base == (mem.cap_table idx)) = true)) (h6 : ((size == (mem.cap_table (idx + (1#64)))) = true)) (h7 : ((raw_perms == (mem.cap_table (idx + (2#64)))) = true)),
    (((idx + (3#64)) < (0x40#64)) = true)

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
