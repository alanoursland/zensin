/- Auto-generated Lean 4 formal model, stateful semantics, and proof obligations for `Sv39MmuGrown`.
   Every `must(...)`, contract boundary, and UB-safety check in `.zs` becomes
   an explicit Lean 4 theorem obligation below. -/

namespace Sv39MmuGrown

set_option linter.unusedVariables false

abbrev Word := BitVec 64

/-- First-class functional lens for Zs `#` / `@` references (`u64#`). -/
structure MemRef (M : Type) (α : Type) where
  get : M → α
  set : M → α → M

abbrev SV39_MODE_VAL : Word := (8#64)
abbrev AsidTable_CAP : Word := (0x10#64)
abbrev AsidTable_STRIDE : Word := (4#64)

/-- Contiguous module memory state record. -/
structure MemState where
  AsidTable_mem : Word → Word

@[simp] def MemState.set_AsidTable_mem (m : MemState) (idx : Word) (val : Word) : MemState :=
  { m with AsidTable_mem := fun i => if i == idx then val else m.AsidTable_mem i }

@[simp] def MemState.ref_AsidTable_mem (idx : Word) : MemRef MemState Word :=
  { get := fun m => m.AsidTable_mem idx, set := fun m v => m.set_AsidTable_mem idx v }

abbrev PageAligned4K (pa : Word) : Bool :=
  (((pa != (0#64)) && ((pa &&& (0xfff#64)) == (0#64))) && ((pa >>> (0x38#64)) == (0#64)))

abbrev SatpCsr_ppn_Fits (val : Word) : Bool :=
  (val <= (0xfffffffffff#64))

abbrev SatpCsr_asid_Fits (val : Word) : Bool :=
  (val <= (0xffff#64))

abbrev SatpCsr_mode_Fits (val : Word) : Bool :=
  (val <= (15#64))

abbrev Sv39Leaf_valid_Fits (val : Word) : Bool :=
  (val <= (1#64))

abbrev Sv39Leaf_read_Fits (val : Word) : Bool :=
  (val <= (1#64))

abbrev Sv39Leaf_write_Fits (val : Word) : Bool :=
  (val <= (1#64))

abbrev Sv39Leaf_exec_Fits (val : Word) : Bool :=
  (val <= (1#64))

abbrev Sv39Leaf_user_Fits (val : Word) : Bool :=
  (val <= (1#64))

abbrev Sv39Leaf_global_Fits (val : Word) : Bool :=
  (val <= (1#64))

abbrev Sv39Leaf_accessed_Fits (val : Word) : Bool :=
  (val <= (1#64))

abbrev Sv39Leaf_dirty_Fits (val : Word) : Bool :=
  (val <= (1#64))

abbrev Sv39Leaf_ppn_Fits (val : Word) : Bool :=
  (val <= (0xfffffffffff#64))

abbrev AsidTable_Row (row : Word) : Bool :=
  (row < (0x10#64))

abbrev SatpCsr_get_ppn (word : Word) : Word :=
  let extracted := (word &&& (0xfffffffffff#64))
  extracted

abbrev SatpCsr_set_ppn (word : Word) (val : Word) : Word :=
  let cleared := (word &&& (0xfffff00000000000#64))
  let merged := (cleared ||| val)
  merged

abbrev SatpCsr_get_asid (word : Word) : Word :=
  let extracted := ((word >>> (0x2c#64)) &&& (0xffff#64))
  extracted

abbrev SatpCsr_set_asid (word : Word) (val : Word) : Word :=
  let cleared := (word &&& (0xf0000fffffffffff#64))
  let merged := (cleared ||| (val <<< (0x2c#64)))
  merged

abbrev SatpCsr_get_mode (word : Word) : Word :=
  let extracted := ((word >>> (0x3c#64)) &&& (15#64))
  extracted

abbrev SatpCsr_set_mode (word : Word) (val : Word) : Word :=
  let cleared := (word &&& (0xfffffffffffffff#64))
  let merged := (cleared ||| (val <<< (0x3c#64)))
  merged

abbrev Sv39Leaf_get_valid (word : Word) : Word :=
  let extracted := (word &&& (1#64))
  extracted

abbrev Sv39Leaf_set_valid (word : Word) (val : Word) : Word :=
  let cleared := (word &&& (0xfffffffffffffffe#64))
  let merged := (cleared ||| val)
  merged

abbrev Sv39Leaf_get_read (word : Word) : Word :=
  let extracted := ((word >>> (1#64)) &&& (1#64))
  extracted

abbrev Sv39Leaf_set_read (word : Word) (val : Word) : Word :=
  let cleared := (word &&& (0xfffffffffffffffd#64))
  let merged := (cleared ||| (val <<< (1#64)))
  merged

abbrev Sv39Leaf_get_write (word : Word) : Word :=
  let extracted := ((word >>> (2#64)) &&& (1#64))
  extracted

abbrev Sv39Leaf_set_write (word : Word) (val : Word) : Word :=
  let cleared := (word &&& (0xfffffffffffffffb#64))
  let merged := (cleared ||| (val <<< (2#64)))
  merged

abbrev Sv39Leaf_get_exec (word : Word) : Word :=
  let extracted := ((word >>> (3#64)) &&& (1#64))
  extracted

abbrev Sv39Leaf_set_exec (word : Word) (val : Word) : Word :=
  let cleared := (word &&& (0xfffffffffffffff7#64))
  let merged := (cleared ||| (val <<< (3#64)))
  merged

abbrev Sv39Leaf_get_user (word : Word) : Word :=
  let extracted := ((word >>> (4#64)) &&& (1#64))
  extracted

abbrev Sv39Leaf_set_user (word : Word) (val : Word) : Word :=
  let cleared := (word &&& (0xffffffffffffffef#64))
  let merged := (cleared ||| (val <<< (4#64)))
  merged

abbrev Sv39Leaf_get_global (word : Word) : Word :=
  let extracted := ((word >>> (5#64)) &&& (1#64))
  extracted

abbrev Sv39Leaf_set_global (word : Word) (val : Word) : Word :=
  let cleared := (word &&& (0xffffffffffffffdf#64))
  let merged := (cleared ||| (val <<< (5#64)))
  merged

abbrev Sv39Leaf_get_accessed (word : Word) : Word :=
  let extracted := ((word >>> (6#64)) &&& (1#64))
  extracted

abbrev Sv39Leaf_set_accessed (word : Word) (val : Word) : Word :=
  let cleared := (word &&& (0xffffffffffffffbf#64))
  let merged := (cleared ||| (val <<< (6#64)))
  merged

abbrev Sv39Leaf_get_dirty (word : Word) : Word :=
  let extracted := ((word >>> (7#64)) &&& (1#64))
  extracted

abbrev Sv39Leaf_set_dirty (word : Word) (val : Word) : Word :=
  let cleared := (word &&& (0xffffffffffffff7f#64))
  let merged := (cleared ||| (val <<< (7#64)))
  merged

abbrev Sv39Leaf_get_ppn (word : Word) : Word :=
  let extracted := ((word >>> (10#64)) &&& (0xfffffffffff#64))
  extracted

abbrev Sv39Leaf_set_ppn (word : Word) (val : Word) : Word :=
  let cleared := (word &&& (0xffc00000000003ff#64))
  let merged := (cleared ||| (val <<< (10#64)))
  merged

def AsidTable_get_active (mem : MemState) (row : Word) : Option (Word × MemState) :=
  let slot : Word := (row * (4#64))
  if !((slot < (0x40#64)) = true) then none else
  some ((mem.AsidTable_mem slot), mem)

def AsidTable_set_active (mem : MemState) (row : Word) (val : Word) : Option (Unit × MemState) :=
  let slot : Word := (row * (4#64))
  if !((slot < (0x40#64)) = true) then none else
  let mem : MemState := mem.set_AsidTable_mem slot val
  some ((), mem)

def AsidTable_ref_active (mem : MemState) (row : Word) : Option ((MemRef MemState Word) × MemState) :=
  let slot : Word := (row * (4#64))
  if !((slot < (0x40#64)) = true) then none else
  some ((MemState.ref_AsidTable_mem slot), mem)

def AsidTable_get_root_pt_pa (mem : MemState) (row : Word) : Option (Word × MemState) :=
  let slot : Word := ((row * (4#64)) + (1#64))
  if !((slot < (0x40#64)) = true) then none else
  some ((mem.AsidTable_mem slot), mem)

def AsidTable_set_root_pt_pa (mem : MemState) (row : Word) (val : Word) : Option (Unit × MemState) :=
  let slot : Word := ((row * (4#64)) + (1#64))
  if !((slot < (0x40#64)) = true) then none else
  let mem : MemState := mem.set_AsidTable_mem slot val
  some ((), mem)

def AsidTable_get_satp_cached (mem : MemState) (row : Word) : Option (Word × MemState) :=
  let slot : Word := ((row * (4#64)) + (2#64))
  if !((slot < (0x40#64)) = true) then none else
  some ((mem.AsidTable_mem slot), mem)

def AsidTable_set_satp_cached (mem : MemState) (row : Word) (val : Word) : Option (Unit × MemState) :=
  let slot : Word := ((row * (4#64)) + (2#64))
  if !((slot < (0x40#64)) = true) then none else
  let mem : MemState := mem.set_AsidTable_mem slot val
  some ((), mem)

def AsidTable_ref_satp_cached (mem : MemState) (row : Word) : Option ((MemRef MemState Word) × MemState) :=
  let slot : Word := ((row * (4#64)) + (2#64))
  if !((slot < (0x40#64)) = true) then none else
  some ((MemState.ref_AsidTable_mem slot), mem)

def AsidTable_get_tlb_flushes (mem : MemState) (row : Word) : Option (Word × MemState) :=
  let slot : Word := ((row * (4#64)) + (3#64))
  if !((slot < (0x40#64)) = true) then none else
  some ((mem.AsidTable_mem slot), mem)

def AsidTable_set_tlb_flushes (mem : MemState) (row : Word) (val : Word) : Option (Unit × MemState) :=
  let slot : Word := ((row * (4#64)) + (3#64))
  if !((slot < (0x40#64)) = true) then none else
  let mem : MemState := mem.set_AsidTable_mem slot val
  some ((), mem)

def AsidTable_ref_tlb_flushes (mem : MemState) (row : Word) : Option ((MemRef MemState Word) × MemState) :=
  let slot : Word := ((row * (4#64)) + (3#64))
  if !((slot < (0x40#64)) = true) then none else
  some ((MemState.ref_AsidTable_mem slot), mem)

def register_address_space (mem : MemState) (slot : Word) (root_pa : Word) : Option (Word × MemState) :=
  let root_ppn : Word := (root_pa >>> (12#64))
  if !((SatpCsr_ppn_Fits root_ppn) = true) then none else
  if !((SatpCsr_asid_Fits slot) = true) then none else
  let satp0 : Word := (SatpCsr_set_ppn (0#64) root_ppn)
  let satp1 : Word := (SatpCsr_set_asid satp0 slot)
  let satp_final : Word := (SatpCsr_set_mode satp1 SV39_MODE_VAL)
  match AsidTable_set_active mem slot (1#64) with
  | none => none
  | some ((), mem) =>
    match AsidTable_set_root_pt_pa mem slot root_pa with
    | none => none
    | some ((), mem) =>
      match AsidTable_set_satp_cached mem slot satp_final with
      | none => none
      | some ((), mem) =>
        some (satp_final, mem)

def record_tlb_shootdown (mem : MemState) (slot : Word) : Option (Word × MemState) :=
  match AsidTable_ref_tlb_flushes mem slot with
  | none => none
  | some (__res_0, mem) =>
    let cnt_ptr : (MemRef MemState Word) := __res_0
    let mem : MemState := (cnt_ptr).set mem (((cnt_ptr).get mem) + (1#64))
    some (((cnt_ptr).get mem), mem)

/- =========================================================================
   Extracted Proof Obligations (`must`, Preconditions, Postconditions, UB-Free)
   ========================================================================= -/

/-- [RETURN_POSTCOND] at 13:5: Postcondition 'SatpCsr_ppn_Fits(val)' at return -/
abbrev SatpCsr_get_ppn_ob_0_Prop : Prop :=
  ∀ (word : Word) (extracted : Word),
    ((extracted == (word &&& (0xfffffffffff#64))) = true) → ((SatpCsr_ppn_Fits extracted) = true)

/-- [UB_SHIFT] at 27:26: Shift amount < 64 in 'word >> 44' -/
abbrev SatpCsr_get_asid_ob_0_Prop : Prop :=
  (((0x2c#64) < (0x40#64)) = true)

/-- [RETURN_POSTCOND] at 28:5: Postcondition 'SatpCsr_asid_Fits(val)' at return -/
abbrev SatpCsr_get_asid_ob_1_Prop : Prop :=
  ∀ (word : Word) (extracted : Word),
    ((extracted == ((word >>> (0x2c#64)) &&& (0xffff#64))) = true) → ((SatpCsr_asid_Fits extracted) = true)

/-- [UB_SHIFT] at 33:32: Shift amount < 64 in 'val << 44' -/
abbrev SatpCsr_set_asid_ob_0_Prop : Prop :=
  ∀ (word : Word) (val : Word) (cleared : Word),
    ((SatpCsr_asid_Fits val) = true) → ((cleared == (word &&& (0xf0000fffffffffff#64))) = true) → (((0x2c#64) < (0x40#64)) = true)

/-- [UB_SHIFT] at 42:26: Shift amount < 64 in 'word >> 60' -/
abbrev SatpCsr_get_mode_ob_0_Prop : Prop :=
  (((0x3c#64) < (0x40#64)) = true)

/-- [RETURN_POSTCOND] at 43:5: Postcondition 'SatpCsr_mode_Fits(val)' at return -/
abbrev SatpCsr_get_mode_ob_1_Prop : Prop :=
  ∀ (word : Word) (extracted : Word),
    ((extracted == ((word >>> (0x3c#64)) &&& (15#64))) = true) → ((SatpCsr_mode_Fits extracted) = true)

/-- [UB_SHIFT] at 48:32: Shift amount < 64 in 'val << 60' -/
abbrev SatpCsr_set_mode_ob_0_Prop : Prop :=
  ∀ (word : Word) (val : Word) (cleared : Word),
    ((SatpCsr_mode_Fits val) = true) → ((cleared == (word &&& (0xfffffffffffffff#64))) = true) → (((0x3c#64) < (0x40#64)) = true)

/-- [RETURN_POSTCOND] at 58:5: Postcondition 'Sv39Leaf_valid_Fits(val)' at return -/
abbrev Sv39Leaf_get_valid_ob_0_Prop : Prop :=
  ∀ (word : Word) (extracted : Word),
    ((extracted == (word &&& (1#64))) = true) → ((Sv39Leaf_valid_Fits extracted) = true)

/-- [UB_SHIFT] at 72:26: Shift amount < 64 in 'word >> 1' -/
abbrev Sv39Leaf_get_read_ob_0_Prop : Prop :=
  (((1#64) < (0x40#64)) = true)

/-- [RETURN_POSTCOND] at 73:5: Postcondition 'Sv39Leaf_read_Fits(val)' at return -/
abbrev Sv39Leaf_get_read_ob_1_Prop : Prop :=
  ∀ (word : Word) (extracted : Word),
    ((extracted == ((word >>> (1#64)) &&& (1#64))) = true) → ((Sv39Leaf_read_Fits extracted) = true)

/-- [UB_SHIFT] at 78:32: Shift amount < 64 in 'val << 1' -/
abbrev Sv39Leaf_set_read_ob_0_Prop : Prop :=
  ∀ (word : Word) (val : Word) (cleared : Word),
    ((Sv39Leaf_read_Fits val) = true) → ((cleared == (word &&& (0xfffffffffffffffd#64))) = true) → (((1#64) < (0x40#64)) = true)

/-- [UB_SHIFT] at 87:26: Shift amount < 64 in 'word >> 2' -/
abbrev Sv39Leaf_get_write_ob_0_Prop : Prop :=
  (((2#64) < (0x40#64)) = true)

/-- [RETURN_POSTCOND] at 88:5: Postcondition 'Sv39Leaf_write_Fits(val)' at return -/
abbrev Sv39Leaf_get_write_ob_1_Prop : Prop :=
  ∀ (word : Word) (extracted : Word),
    ((extracted == ((word >>> (2#64)) &&& (1#64))) = true) → ((Sv39Leaf_write_Fits extracted) = true)

/-- [UB_SHIFT] at 93:32: Shift amount < 64 in 'val << 2' -/
abbrev Sv39Leaf_set_write_ob_0_Prop : Prop :=
  ∀ (word : Word) (val : Word) (cleared : Word),
    ((Sv39Leaf_write_Fits val) = true) → ((cleared == (word &&& (0xfffffffffffffffb#64))) = true) → (((2#64) < (0x40#64)) = true)

/-- [UB_SHIFT] at 102:26: Shift amount < 64 in 'word >> 3' -/
abbrev Sv39Leaf_get_exec_ob_0_Prop : Prop :=
  (((3#64) < (0x40#64)) = true)

/-- [RETURN_POSTCOND] at 103:5: Postcondition 'Sv39Leaf_exec_Fits(val)' at return -/
abbrev Sv39Leaf_get_exec_ob_1_Prop : Prop :=
  ∀ (word : Word) (extracted : Word),
    ((extracted == ((word >>> (3#64)) &&& (1#64))) = true) → ((Sv39Leaf_exec_Fits extracted) = true)

/-- [UB_SHIFT] at 108:32: Shift amount < 64 in 'val << 3' -/
abbrev Sv39Leaf_set_exec_ob_0_Prop : Prop :=
  ∀ (word : Word) (val : Word) (cleared : Word),
    ((Sv39Leaf_exec_Fits val) = true) → ((cleared == (word &&& (0xfffffffffffffff7#64))) = true) → (((3#64) < (0x40#64)) = true)

/-- [UB_SHIFT] at 117:26: Shift amount < 64 in 'word >> 4' -/
abbrev Sv39Leaf_get_user_ob_0_Prop : Prop :=
  (((4#64) < (0x40#64)) = true)

/-- [RETURN_POSTCOND] at 118:5: Postcondition 'Sv39Leaf_user_Fits(val)' at return -/
abbrev Sv39Leaf_get_user_ob_1_Prop : Prop :=
  ∀ (word : Word) (extracted : Word),
    ((extracted == ((word >>> (4#64)) &&& (1#64))) = true) → ((Sv39Leaf_user_Fits extracted) = true)

/-- [UB_SHIFT] at 123:32: Shift amount < 64 in 'val << 4' -/
abbrev Sv39Leaf_set_user_ob_0_Prop : Prop :=
  ∀ (word : Word) (val : Word) (cleared : Word),
    ((Sv39Leaf_user_Fits val) = true) → ((cleared == (word &&& (0xffffffffffffffef#64))) = true) → (((4#64) < (0x40#64)) = true)

/-- [UB_SHIFT] at 132:26: Shift amount < 64 in 'word >> 5' -/
abbrev Sv39Leaf_get_global_ob_0_Prop : Prop :=
  (((5#64) < (0x40#64)) = true)

/-- [RETURN_POSTCOND] at 133:5: Postcondition 'Sv39Leaf_global_Fits(val)' at return -/
abbrev Sv39Leaf_get_global_ob_1_Prop : Prop :=
  ∀ (word : Word) (extracted : Word),
    ((extracted == ((word >>> (5#64)) &&& (1#64))) = true) → ((Sv39Leaf_global_Fits extracted) = true)

/-- [UB_SHIFT] at 138:32: Shift amount < 64 in 'val << 5' -/
abbrev Sv39Leaf_set_global_ob_0_Prop : Prop :=
  ∀ (word : Word) (val : Word) (cleared : Word),
    ((Sv39Leaf_global_Fits val) = true) → ((cleared == (word &&& (0xffffffffffffffdf#64))) = true) → (((5#64) < (0x40#64)) = true)

/-- [UB_SHIFT] at 147:26: Shift amount < 64 in 'word >> 6' -/
abbrev Sv39Leaf_get_accessed_ob_0_Prop : Prop :=
  (((6#64) < (0x40#64)) = true)

/-- [RETURN_POSTCOND] at 148:5: Postcondition 'Sv39Leaf_accessed_Fits(val)' at return -/
abbrev Sv39Leaf_get_accessed_ob_1_Prop : Prop :=
  ∀ (word : Word) (extracted : Word),
    ((extracted == ((word >>> (6#64)) &&& (1#64))) = true) → ((Sv39Leaf_accessed_Fits extracted) = true)

/-- [UB_SHIFT] at 153:32: Shift amount < 64 in 'val << 6' -/
abbrev Sv39Leaf_set_accessed_ob_0_Prop : Prop :=
  ∀ (word : Word) (val : Word) (cleared : Word),
    ((Sv39Leaf_accessed_Fits val) = true) → ((cleared == (word &&& (0xffffffffffffffbf#64))) = true) → (((6#64) < (0x40#64)) = true)

/-- [UB_SHIFT] at 162:26: Shift amount < 64 in 'word >> 7' -/
abbrev Sv39Leaf_get_dirty_ob_0_Prop : Prop :=
  (((7#64) < (0x40#64)) = true)

/-- [RETURN_POSTCOND] at 163:5: Postcondition 'Sv39Leaf_dirty_Fits(val)' at return -/
abbrev Sv39Leaf_get_dirty_ob_1_Prop : Prop :=
  ∀ (word : Word) (extracted : Word),
    ((extracted == ((word >>> (7#64)) &&& (1#64))) = true) → ((Sv39Leaf_dirty_Fits extracted) = true)

/-- [UB_SHIFT] at 168:32: Shift amount < 64 in 'val << 7' -/
abbrev Sv39Leaf_set_dirty_ob_0_Prop : Prop :=
  ∀ (word : Word) (val : Word) (cleared : Word),
    ((Sv39Leaf_dirty_Fits val) = true) → ((cleared == (word &&& (0xffffffffffffff7f#64))) = true) → (((7#64) < (0x40#64)) = true)

/-- [UB_SHIFT] at 177:26: Shift amount < 64 in 'word >> 10' -/
abbrev Sv39Leaf_get_ppn_ob_0_Prop : Prop :=
  (((10#64) < (0x40#64)) = true)

/-- [RETURN_POSTCOND] at 178:5: Postcondition 'Sv39Leaf_ppn_Fits(val)' at return -/
abbrev Sv39Leaf_get_ppn_ob_1_Prop : Prop :=
  ∀ (word : Word) (extracted : Word),
    ((extracted == ((word >>> (10#64)) &&& (0xfffffffffff#64))) = true) → ((Sv39Leaf_ppn_Fits extracted) = true)

/-- [UB_SHIFT] at 183:32: Shift amount < 64 in 'val << 10' -/
abbrev Sv39Leaf_set_ppn_ob_0_Prop : Prop :=
  ∀ (word : Word) (val : Word) (cleared : Word),
    ((Sv39Leaf_ppn_Fits val) = true) → ((cleared == (word &&& (0xffc00000000003ff#64))) = true) → (((10#64) < (0x40#64)) = true)

/-- [INTERNAL_MUST] at 199:5: Assertion 'must(slot < 64)' -/
abbrev AsidTable_get_active_ob_0_Prop : Prop :=
  ∀ (row : Word) (slot : Word),
    ((AsidTable_Row row) = true) → ((slot == (row * (4#64))) = true) → ((slot < (0x40#64)) = true)

/-- [UB_BOUNDS] at 200:25: Index in bounds 'slot < 64' for 'AsidTable_mem' -/
abbrev AsidTable_get_active_ob_1_Prop : Prop :=
  ∀ (row : Word) (slot : Word),
    ((AsidTable_Row row) = true) → ((slot == (row * (4#64))) = true) → ((slot < (0x40#64)) = true) → ((slot < (0x40#64)) = true)

/-- [INTERNAL_MUST] at 205:5: Assertion 'must(slot < 64)' -/
abbrev AsidTable_set_active_ob_0_Prop : Prop :=
  ∀ (row : Word) (slot : Word),
    ((AsidTable_Row row) = true) → ((slot == (row * (4#64))) = true) → ((slot < (0x40#64)) = true)

/-- [UB_BOUNDS] at 206:18: Index in bounds 'slot < 64' for 'AsidTable_mem' -/
abbrev AsidTable_set_active_ob_1_Prop : Prop :=
  ∀ (row : Word) (slot : Word),
    ((AsidTable_Row row) = true) → ((slot == (row * (4#64))) = true) → ((slot < (0x40#64)) = true) → ((slot < (0x40#64)) = true)

/-- [INTERNAL_MUST] at 211:5: Assertion 'must(slot < 64)' -/
abbrev AsidTable_ref_active_ob_0_Prop : Prop :=
  ∀ (row : Word) (slot : Word),
    ((AsidTable_Row row) = true) → ((slot == (row * (4#64))) = true) → ((slot < (0x40#64)) = true)

/-- [UB_BOUNDS] at 212:26: Index in bounds 'slot < 64' for 'AsidTable_mem' -/
abbrev AsidTable_ref_active_ob_1_Prop : Prop :=
  ∀ (row : Word) (slot : Word),
    ((AsidTable_Row row) = true) → ((slot == (row * (4#64))) = true) → ((slot < (0x40#64)) = true) → ((slot < (0x40#64)) = true)

/-- [INTERNAL_MUST] at 217:5: Assertion 'must(slot < 64)' -/
abbrev AsidTable_get_root_pt_pa_ob_0_Prop : Prop :=
  ∀ (row : Word) (slot : Word),
    ((AsidTable_Row row) = true) → ((slot == ((row * (4#64)) + (1#64))) = true) → ((slot < (0x40#64)) = true)

/-- [UB_BOUNDS] at 218:25: Index in bounds 'slot < 64' for 'AsidTable_mem' -/
abbrev AsidTable_get_root_pt_pa_ob_1_Prop : Prop :=
  ∀ (row : Word) (slot : Word),
    ((AsidTable_Row row) = true) → ((slot == ((row * (4#64)) + (1#64))) = true) → ((slot < (0x40#64)) = true) → ((slot < (0x40#64)) = true)

/-- [INTERNAL_MUST] at 223:5: Assertion 'must(slot < 64)' -/
abbrev AsidTable_set_root_pt_pa_ob_0_Prop : Prop :=
  ∀ (row : Word) (val : Word) (slot : Word),
    ((AsidTable_Row row) = true) → ((PageAligned4K val) = true) → ((slot == ((row * (4#64)) + (1#64))) = true) → ((slot < (0x40#64)) = true)

/-- [UB_BOUNDS] at 224:18: Index in bounds 'slot < 64' for 'AsidTable_mem' -/
abbrev AsidTable_set_root_pt_pa_ob_1_Prop : Prop :=
  ∀ (row : Word) (val : Word) (slot : Word),
    ((AsidTable_Row row) = true) → ((PageAligned4K val) = true) → ((slot == ((row * (4#64)) + (1#64))) = true) → ((slot < (0x40#64)) = true) → ((slot < (0x40#64)) = true)

/-- [INTERNAL_MUST] at 229:5: Assertion 'must(slot < 64)' -/
abbrev AsidTable_get_satp_cached_ob_0_Prop : Prop :=
  ∀ (row : Word) (slot : Word),
    ((AsidTable_Row row) = true) → ((slot == ((row * (4#64)) + (2#64))) = true) → ((slot < (0x40#64)) = true)

/-- [UB_BOUNDS] at 230:25: Index in bounds 'slot < 64' for 'AsidTable_mem' -/
abbrev AsidTable_get_satp_cached_ob_1_Prop : Prop :=
  ∀ (row : Word) (slot : Word),
    ((AsidTable_Row row) = true) → ((slot == ((row * (4#64)) + (2#64))) = true) → ((slot < (0x40#64)) = true) → ((slot < (0x40#64)) = true)

/-- [INTERNAL_MUST] at 235:5: Assertion 'must(slot < 64)' -/
abbrev AsidTable_set_satp_cached_ob_0_Prop : Prop :=
  ∀ (row : Word) (slot : Word),
    ((AsidTable_Row row) = true) → ((slot == ((row * (4#64)) + (2#64))) = true) → ((slot < (0x40#64)) = true)

/-- [UB_BOUNDS] at 236:18: Index in bounds 'slot < 64' for 'AsidTable_mem' -/
abbrev AsidTable_set_satp_cached_ob_1_Prop : Prop :=
  ∀ (row : Word) (slot : Word),
    ((AsidTable_Row row) = true) → ((slot == ((row * (4#64)) + (2#64))) = true) → ((slot < (0x40#64)) = true) → ((slot < (0x40#64)) = true)

/-- [INTERNAL_MUST] at 241:5: Assertion 'must(slot < 64)' -/
abbrev AsidTable_ref_satp_cached_ob_0_Prop : Prop :=
  ∀ (row : Word) (slot : Word),
    ((AsidTable_Row row) = true) → ((slot == ((row * (4#64)) + (2#64))) = true) → ((slot < (0x40#64)) = true)

/-- [UB_BOUNDS] at 242:26: Index in bounds 'slot < 64' for 'AsidTable_mem' -/
abbrev AsidTable_ref_satp_cached_ob_1_Prop : Prop :=
  ∀ (row : Word) (slot : Word),
    ((AsidTable_Row row) = true) → ((slot == ((row * (4#64)) + (2#64))) = true) → ((slot < (0x40#64)) = true) → ((slot < (0x40#64)) = true)

/-- [INTERNAL_MUST] at 247:5: Assertion 'must(slot < 64)' -/
abbrev AsidTable_get_tlb_flushes_ob_0_Prop : Prop :=
  ∀ (row : Word) (slot : Word),
    ((AsidTable_Row row) = true) → ((slot == ((row * (4#64)) + (3#64))) = true) → ((slot < (0x40#64)) = true)

/-- [UB_BOUNDS] at 248:25: Index in bounds 'slot < 64' for 'AsidTable_mem' -/
abbrev AsidTable_get_tlb_flushes_ob_1_Prop : Prop :=
  ∀ (row : Word) (slot : Word),
    ((AsidTable_Row row) = true) → ((slot == ((row * (4#64)) + (3#64))) = true) → ((slot < (0x40#64)) = true) → ((slot < (0x40#64)) = true)

/-- [INTERNAL_MUST] at 253:5: Assertion 'must(slot < 64)' -/
abbrev AsidTable_set_tlb_flushes_ob_0_Prop : Prop :=
  ∀ (row : Word) (slot : Word),
    ((AsidTable_Row row) = true) → ((slot == ((row * (4#64)) + (3#64))) = true) → ((slot < (0x40#64)) = true)

/-- [UB_BOUNDS] at 254:18: Index in bounds 'slot < 64' for 'AsidTable_mem' -/
abbrev AsidTable_set_tlb_flushes_ob_1_Prop : Prop :=
  ∀ (row : Word) (slot : Word),
    ((AsidTable_Row row) = true) → ((slot == ((row * (4#64)) + (3#64))) = true) → ((slot < (0x40#64)) = true) → ((slot < (0x40#64)) = true)

/-- [INTERNAL_MUST] at 259:5: Assertion 'must(slot < 64)' -/
abbrev AsidTable_ref_tlb_flushes_ob_0_Prop : Prop :=
  ∀ (row : Word) (slot : Word),
    ((AsidTable_Row row) = true) → ((slot == ((row * (4#64)) + (3#64))) = true) → ((slot < (0x40#64)) = true)

/-- [UB_BOUNDS] at 260:26: Index in bounds 'slot < 64' for 'AsidTable_mem' -/
abbrev AsidTable_ref_tlb_flushes_ob_1_Prop : Prop :=
  ∀ (row : Word) (slot : Word),
    ((AsidTable_Row row) = true) → ((slot == ((row * (4#64)) + (3#64))) = true) → ((slot < (0x40#64)) = true) → ((slot < (0x40#64)) = true)

/-- [UB_SHIFT] at 264:28: Shift amount < 64 in 'root_pa >> 12' -/
abbrev register_address_space_ob_0_Prop : Prop :=
  ∀ (slot : Word) (root_pa : Word),
    ((AsidTable_Row slot) = true) → ((PageAligned4K root_pa) = true) → (((12#64) < (0x40#64)) = true)

/-- [INTERNAL_MUST] at 265:5: Assertion 'must(SatpCsr_ppn_Fits(root_ppn))' -/
abbrev register_address_space_ob_1_Prop : Prop :=
  ∀ (slot : Word) (root_pa : Word) (root_ppn : Word),
    ((AsidTable_Row slot) = true) → ((PageAligned4K root_pa) = true) → ((root_ppn == (root_pa >>> (12#64))) = true) → ((SatpCsr_ppn_Fits root_ppn) = true)

/-- [INTERNAL_MUST] at 266:5: Assertion 'must(SatpCsr_asid_Fits(slot))' -/
abbrev register_address_space_ob_2_Prop : Prop :=
  ∀ (slot : Word) (root_pa : Word) (root_ppn : Word),
    ((AsidTable_Row slot) = true) → ((PageAligned4K root_pa) = true) → ((root_ppn == (root_pa >>> (12#64))) = true) → ((SatpCsr_ppn_Fits root_ppn) = true) → ((SatpCsr_asid_Fits slot) = true)

/-- [CALL_PRECOND] at 267:32: Precondition 'SatpCsr_ppn_Fits(val)' for call to 'SatpCsr_set_ppn' -/
abbrev register_address_space_ob_3_Prop : Prop :=
  ∀ (slot : Word) (root_pa : Word) (root_ppn : Word),
    ((AsidTable_Row slot) = true) → ((PageAligned4K root_pa) = true) → ((root_ppn == (root_pa >>> (12#64))) = true) → ((SatpCsr_ppn_Fits root_ppn) = true) → ((SatpCsr_asid_Fits slot) = true) → ((SatpCsr_ppn_Fits root_ppn) = true)

/-- [CALL_PRECOND] at 268:33: Precondition 'SatpCsr_asid_Fits(val)' for call to 'SatpCsr_set_asid' -/
abbrev register_address_space_ob_4_Prop : Prop :=
  ∀ (slot : Word) (root_pa : Word) (root_ppn : Word) (satp0 : Word),
    ((AsidTable_Row slot) = true) → ((PageAligned4K root_pa) = true) → ((root_ppn == (root_pa >>> (12#64))) = true) → ((SatpCsr_ppn_Fits root_ppn) = true) → ((SatpCsr_asid_Fits slot) = true) → ((satp0 == (SatpCsr_set_ppn (0#64) root_ppn)) = true) → ((SatpCsr_asid_Fits slot) = true)

/-- [CALL_PRECOND] at 269:38: Precondition 'SatpCsr_mode_Fits(val)' for call to 'SatpCsr_set_mode' -/
abbrev register_address_space_ob_5_Prop : Prop :=
  ∀ (slot : Word) (root_pa : Word) (root_ppn : Word) (satp0 : Word) (satp1 : Word),
    ((AsidTable_Row slot) = true) → ((PageAligned4K root_pa) = true) → ((root_ppn == (root_pa >>> (12#64))) = true) → ((SatpCsr_ppn_Fits root_ppn) = true) → ((SatpCsr_asid_Fits slot) = true) → ((satp0 == (SatpCsr_set_ppn (0#64) root_ppn)) = true) → ((satp1 == (SatpCsr_set_asid satp0 slot)) = true) → ((SatpCsr_mode_Fits SV39_MODE_VAL) = true)

/-- [CALL_PRECOND] at 270:25: Precondition 'AsidTable_Row(row)' for call to 'AsidTable_set_active' -/
abbrev register_address_space_ob_6_Prop : Prop :=
  ∀ (slot : Word) (root_pa : Word) (root_ppn : Word) (satp0 : Word) (satp1 : Word) (satp_final : Word),
    ((AsidTable_Row slot) = true) → ((PageAligned4K root_pa) = true) → ((root_ppn == (root_pa >>> (12#64))) = true) → ((SatpCsr_ppn_Fits root_ppn) = true) → ((SatpCsr_asid_Fits slot) = true) → ((satp0 == (SatpCsr_set_ppn (0#64) root_ppn)) = true) → ((satp1 == (SatpCsr_set_asid satp0 slot)) = true) → ((satp_final == (SatpCsr_set_mode satp1 SV39_MODE_VAL)) = true) → ((AsidTable_Row slot) = true)

/-- [CALL_PRECOND] at 271:29: Precondition 'AsidTable_Row(row)' for call to 'AsidTable_set_root_pt_pa' -/
abbrev register_address_space_ob_7_Prop : Prop :=
  ∀ (slot : Word) (root_pa : Word) (root_ppn : Word) (satp0 : Word) (satp1 : Word) (satp_final : Word),
    ((AsidTable_Row slot) = true) → ((PageAligned4K root_pa) = true) → ((root_ppn == (root_pa >>> (12#64))) = true) → ((SatpCsr_ppn_Fits root_ppn) = true) → ((SatpCsr_asid_Fits slot) = true) → ((satp0 == (SatpCsr_set_ppn (0#64) root_ppn)) = true) → ((satp1 == (SatpCsr_set_asid satp0 slot)) = true) → ((satp_final == (SatpCsr_set_mode satp1 SV39_MODE_VAL)) = true) → ((AsidTable_Row slot) = true)

/-- [CALL_PRECOND] at 271:29: Precondition 'PageAligned4K(val)' for call to 'AsidTable_set_root_pt_pa' -/
abbrev register_address_space_ob_8_Prop : Prop :=
  ∀ (slot : Word) (root_pa : Word) (root_ppn : Word) (satp0 : Word) (satp1 : Word) (satp_final : Word),
    ((AsidTable_Row slot) = true) → ((PageAligned4K root_pa) = true) → ((root_ppn == (root_pa >>> (12#64))) = true) → ((SatpCsr_ppn_Fits root_ppn) = true) → ((SatpCsr_asid_Fits slot) = true) → ((satp0 == (SatpCsr_set_ppn (0#64) root_ppn)) = true) → ((satp1 == (SatpCsr_set_asid satp0 slot)) = true) → ((satp_final == (SatpCsr_set_mode satp1 SV39_MODE_VAL)) = true) → ((PageAligned4K root_pa) = true)

/-- [CALL_PRECOND] at 272:30: Precondition 'AsidTable_Row(row)' for call to 'AsidTable_set_satp_cached' -/
abbrev register_address_space_ob_9_Prop : Prop :=
  ∀ (slot : Word) (root_pa : Word) (root_ppn : Word) (satp0 : Word) (satp1 : Word) (satp_final : Word),
    ((AsidTable_Row slot) = true) → ((PageAligned4K root_pa) = true) → ((root_ppn == (root_pa >>> (12#64))) = true) → ((SatpCsr_ppn_Fits root_ppn) = true) → ((SatpCsr_asid_Fits slot) = true) → ((satp0 == (SatpCsr_set_ppn (0#64) root_ppn)) = true) → ((satp1 == (SatpCsr_set_asid satp0 slot)) = true) → ((satp_final == (SatpCsr_set_mode satp1 SV39_MODE_VAL)) = true) → ((AsidTable_Row slot) = true)

/-- [CALL_PRECOND] at 277:50: Precondition 'AsidTable_Row(row)' for call to 'AsidTable_ref_tlb_flushes' -/
abbrev record_tlb_shootdown_ob_0_Prop : Prop :=
  ∀ (slot : Word),
    ((AsidTable_Row slot) = true) → ((AsidTable_Row slot) = true)

/-- Complete module proof gate: every obligation must be inhabited without `sorry`. -/
structure ProofSuite : Prop where
  SatpCsr_get_ppn_ob_0_holds : SatpCsr_get_ppn_ob_0_Prop
  SatpCsr_get_asid_ob_0_holds : SatpCsr_get_asid_ob_0_Prop
  SatpCsr_get_asid_ob_1_holds : SatpCsr_get_asid_ob_1_Prop
  SatpCsr_set_asid_ob_0_holds : SatpCsr_set_asid_ob_0_Prop
  SatpCsr_get_mode_ob_0_holds : SatpCsr_get_mode_ob_0_Prop
  SatpCsr_get_mode_ob_1_holds : SatpCsr_get_mode_ob_1_Prop
  SatpCsr_set_mode_ob_0_holds : SatpCsr_set_mode_ob_0_Prop
  Sv39Leaf_get_valid_ob_0_holds : Sv39Leaf_get_valid_ob_0_Prop
  Sv39Leaf_get_read_ob_0_holds : Sv39Leaf_get_read_ob_0_Prop
  Sv39Leaf_get_read_ob_1_holds : Sv39Leaf_get_read_ob_1_Prop
  Sv39Leaf_set_read_ob_0_holds : Sv39Leaf_set_read_ob_0_Prop
  Sv39Leaf_get_write_ob_0_holds : Sv39Leaf_get_write_ob_0_Prop
  Sv39Leaf_get_write_ob_1_holds : Sv39Leaf_get_write_ob_1_Prop
  Sv39Leaf_set_write_ob_0_holds : Sv39Leaf_set_write_ob_0_Prop
  Sv39Leaf_get_exec_ob_0_holds : Sv39Leaf_get_exec_ob_0_Prop
  Sv39Leaf_get_exec_ob_1_holds : Sv39Leaf_get_exec_ob_1_Prop
  Sv39Leaf_set_exec_ob_0_holds : Sv39Leaf_set_exec_ob_0_Prop
  Sv39Leaf_get_user_ob_0_holds : Sv39Leaf_get_user_ob_0_Prop
  Sv39Leaf_get_user_ob_1_holds : Sv39Leaf_get_user_ob_1_Prop
  Sv39Leaf_set_user_ob_0_holds : Sv39Leaf_set_user_ob_0_Prop
  Sv39Leaf_get_global_ob_0_holds : Sv39Leaf_get_global_ob_0_Prop
  Sv39Leaf_get_global_ob_1_holds : Sv39Leaf_get_global_ob_1_Prop
  Sv39Leaf_set_global_ob_0_holds : Sv39Leaf_set_global_ob_0_Prop
  Sv39Leaf_get_accessed_ob_0_holds : Sv39Leaf_get_accessed_ob_0_Prop
  Sv39Leaf_get_accessed_ob_1_holds : Sv39Leaf_get_accessed_ob_1_Prop
  Sv39Leaf_set_accessed_ob_0_holds : Sv39Leaf_set_accessed_ob_0_Prop
  Sv39Leaf_get_dirty_ob_0_holds : Sv39Leaf_get_dirty_ob_0_Prop
  Sv39Leaf_get_dirty_ob_1_holds : Sv39Leaf_get_dirty_ob_1_Prop
  Sv39Leaf_set_dirty_ob_0_holds : Sv39Leaf_set_dirty_ob_0_Prop
  Sv39Leaf_get_ppn_ob_0_holds : Sv39Leaf_get_ppn_ob_0_Prop
  Sv39Leaf_get_ppn_ob_1_holds : Sv39Leaf_get_ppn_ob_1_Prop
  Sv39Leaf_set_ppn_ob_0_holds : Sv39Leaf_set_ppn_ob_0_Prop
  AsidTable_get_active_ob_0_holds : AsidTable_get_active_ob_0_Prop
  AsidTable_get_active_ob_1_holds : AsidTable_get_active_ob_1_Prop
  AsidTable_set_active_ob_0_holds : AsidTable_set_active_ob_0_Prop
  AsidTable_set_active_ob_1_holds : AsidTable_set_active_ob_1_Prop
  AsidTable_ref_active_ob_0_holds : AsidTable_ref_active_ob_0_Prop
  AsidTable_ref_active_ob_1_holds : AsidTable_ref_active_ob_1_Prop
  AsidTable_get_root_pt_pa_ob_0_holds : AsidTable_get_root_pt_pa_ob_0_Prop
  AsidTable_get_root_pt_pa_ob_1_holds : AsidTable_get_root_pt_pa_ob_1_Prop
  AsidTable_set_root_pt_pa_ob_0_holds : AsidTable_set_root_pt_pa_ob_0_Prop
  AsidTable_set_root_pt_pa_ob_1_holds : AsidTable_set_root_pt_pa_ob_1_Prop
  AsidTable_get_satp_cached_ob_0_holds : AsidTable_get_satp_cached_ob_0_Prop
  AsidTable_get_satp_cached_ob_1_holds : AsidTable_get_satp_cached_ob_1_Prop
  AsidTable_set_satp_cached_ob_0_holds : AsidTable_set_satp_cached_ob_0_Prop
  AsidTable_set_satp_cached_ob_1_holds : AsidTable_set_satp_cached_ob_1_Prop
  AsidTable_ref_satp_cached_ob_0_holds : AsidTable_ref_satp_cached_ob_0_Prop
  AsidTable_ref_satp_cached_ob_1_holds : AsidTable_ref_satp_cached_ob_1_Prop
  AsidTable_get_tlb_flushes_ob_0_holds : AsidTable_get_tlb_flushes_ob_0_Prop
  AsidTable_get_tlb_flushes_ob_1_holds : AsidTable_get_tlb_flushes_ob_1_Prop
  AsidTable_set_tlb_flushes_ob_0_holds : AsidTable_set_tlb_flushes_ob_0_Prop
  AsidTable_set_tlb_flushes_ob_1_holds : AsidTable_set_tlb_flushes_ob_1_Prop
  AsidTable_ref_tlb_flushes_ob_0_holds : AsidTable_ref_tlb_flushes_ob_0_Prop
  AsidTable_ref_tlb_flushes_ob_1_holds : AsidTable_ref_tlb_flushes_ob_1_Prop
  register_address_space_ob_0_holds : register_address_space_ob_0_Prop
  register_address_space_ob_1_holds : register_address_space_ob_1_Prop
  register_address_space_ob_2_holds : register_address_space_ob_2_Prop
  register_address_space_ob_3_holds : register_address_space_ob_3_Prop
  register_address_space_ob_4_holds : register_address_space_ob_4_Prop
  register_address_space_ob_5_holds : register_address_space_ob_5_Prop
  register_address_space_ob_6_holds : register_address_space_ob_6_Prop
  register_address_space_ob_7_holds : register_address_space_ob_7_Prop
  register_address_space_ob_8_holds : register_address_space_ob_8_Prop
  register_address_space_ob_9_holds : register_address_space_ob_9_Prop
  record_tlb_shootdown_ob_0_holds : record_tlb_shootdown_ob_0_Prop

end Sv39MmuGrown
