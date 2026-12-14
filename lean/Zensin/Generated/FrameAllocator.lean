/- Auto-generated Lean 4 formal model and proof obligations for `FrameAllocator`.
   Every `must(...)`, contract boundary, and UB-safety check in `.zs` becomes
   an explicit Lean 4 theorem obligation below. -/

namespace FrameAllocator

abbrev Word := BitVec 64

abbrev RAM_BASE : Word := (0x80000000#64)
abbrev BITMAP_WORDS : Word := (4#64)
abbrev TOTAL_FRAMES : Word := (0x100#64)
abbrev ALLOC_OOM : Word := (0#64)

/- Contiguous memory state record -/
structure MemState where
  frame_bitmap : Word → Word

abbrev ValidFrameIndex (idx : Word) : Bool :=
  (idx < TOTAL_FRAMES)

abbrev PageAlignedOrNull (addr : Word) : Bool :=
  ((addr == (0#64)) || ((RAM_BASE <= addr) && ((addr &&& (0xfff#64)) == (0#64))))

/- =========================================================================
   Extracted Proof Obligations (`must`, Preconditions, Postconditions, UB-Free)
   ========================================================================= -/

/-- [UB_SHIFT] at 22:18: Shift amount < 64 in '1 << bit_pos' -/
abbrev set_bit_via_ref_ob_0_Prop : Prop :=
  ∀ (bit_pos : Word) (h0 : ((bit_pos < (0x40#64)) = true)),
    ((bit_pos < (0x40#64)) = true)

/-- [INTERNAL_MUST] at 24:5: Assertion 'must(@slot & mask != 0)' -/
abbrev set_bit_via_ref_ob_1_Prop : Prop :=
  ∀ (slot : Word) (bit_pos : Word) (mask : Word) (h0 : ((bit_pos < (0x40#64)) = true)) (h1 : ((mask == ((1#64) <<< bit_pos)) = true)),
    (((slot &&& mask) != (0#64)) = true)

/-- [UB_SHIFT] at 29:18: Shift amount < 64 in '1 << bit_pos' -/
abbrev clear_bit_via_ref_ob_0_Prop : Prop :=
  ∀ (bit_pos : Word) (h0 : ((bit_pos < (0x40#64)) = true)),
    ((bit_pos < (0x40#64)) = true)

/-- [INTERNAL_MUST] at 31:5: Assertion 'must(@slot & mask == 0)' -/
abbrev clear_bit_via_ref_ob_1_Prop : Prop :=
  ∀ (slot : Word) (bit_pos : Word) (mask : Word) (h0 : ((bit_pos < (0x40#64)) = true)) (h1 : ((mask == ((1#64) <<< bit_pos)) = true)),
    (((slot &&& mask) == (0#64)) = true)

/-- [UB_SHIFT] at 35:30: Shift amount < 64 in 'frame_idx >> 6' -/
abbrev is_frame_allocated_ob_0_Prop : Prop :=
  ∀ (frame_idx : Word) (h0 : ((ValidFrameIndex frame_idx) = true)),
    (((6#64) < (0x40#64)) = true)

/-- [INTERNAL_MUST] at 37:5: Assertion 'must(word_idx < BITMAP_WORDS)' -/
abbrev is_frame_allocated_ob_1_Prop : Prop :=
  ∀ (frame_idx : Word) (word_idx : Word) (bit_pos : Word) (h0 : ((ValidFrameIndex frame_idx) = true)) (h1 : ((word_idx == (frame_idx >>> (6#64))) = true)) (h2 : ((bit_pos == (frame_idx &&& (0x3f#64))) = true)),
    ((word_idx < BITMAP_WORDS) = true)

/-- [INTERNAL_MUST] at 38:5: Assertion 'must(bit_pos < 64)' -/
abbrev is_frame_allocated_ob_2_Prop : Prop :=
  ∀ (frame_idx : Word) (word_idx : Word) (bit_pos : Word) (h0 : ((ValidFrameIndex frame_idx) = true)) (h1 : ((word_idx == (frame_idx >>> (6#64))) = true)) (h2 : ((bit_pos == (frame_idx &&& (0x3f#64))) = true)) (h3 : ((word_idx < BITMAP_WORDS) = true)),
    ((bit_pos < (0x40#64)) = true)

/-- [UB_BOUNDS] at 39:28: Index in bounds 'word_idx < 4' for 'frame_bitmap' -/
abbrev is_frame_allocated_ob_3_Prop : Prop :=
  ∀ (frame_idx : Word) (word_idx : Word) (bit_pos : Word) (h0 : ((ValidFrameIndex frame_idx) = true)) (h1 : ((word_idx == (frame_idx >>> (6#64))) = true)) (h2 : ((bit_pos == (frame_idx &&& (0x3f#64))) = true)) (h3 : ((word_idx < BITMAP_WORDS) = true)) (h4 : ((bit_pos < (0x40#64)) = true)),
    ((word_idx < (4#64)) = true)

/-- [UB_SHIFT] at 40:19: Shift amount < 64 in 'word >> bit_pos' -/
abbrev is_frame_allocated_ob_4_Prop : Prop :=
  ∀ (mem : MemState) (frame_idx : Word) (word_idx : Word) (bit_pos : Word) (word : Word) (h0 : ((ValidFrameIndex frame_idx) = true)) (h1 : ((word_idx == (frame_idx >>> (6#64))) = true)) (h2 : ((bit_pos == (frame_idx &&& (0x3f#64))) = true)) (h3 : ((word_idx < BITMAP_WORDS) = true)) (h4 : ((bit_pos < (0x40#64)) = true)) (h5 : ((word == (mem.frame_bitmap word_idx)) = true)),
    ((bit_pos < (0x40#64)) = true)

/-- [UB_SHIFT] at 44:30: Shift amount < 64 in 'frame_idx >> 6' -/
abbrev alloc_specific_frame_ob_0_Prop : Prop :=
  ∀ (frame_idx : Word) (h0 : ((ValidFrameIndex frame_idx) = true)),
    (((6#64) < (0x40#64)) = true)

/-- [INTERNAL_MUST] at 46:5: Assertion 'must(word_idx < BITMAP_WORDS)' -/
abbrev alloc_specific_frame_ob_1_Prop : Prop :=
  ∀ (frame_idx : Word) (word_idx : Word) (bit_pos : Word) (h0 : ((ValidFrameIndex frame_idx) = true)) (h1 : ((word_idx == (frame_idx >>> (6#64))) = true)) (h2 : ((bit_pos == (frame_idx &&& (0x3f#64))) = true)),
    ((word_idx < BITMAP_WORDS) = true)

/-- [INTERNAL_MUST] at 47:5: Assertion 'must(bit_pos < 64)' -/
abbrev alloc_specific_frame_ob_2_Prop : Prop :=
  ∀ (frame_idx : Word) (word_idx : Word) (bit_pos : Word) (h0 : ((ValidFrameIndex frame_idx) = true)) (h1 : ((word_idx == (frame_idx >>> (6#64))) = true)) (h2 : ((bit_pos == (frame_idx &&& (0x3f#64))) = true)) (h3 : ((word_idx < BITMAP_WORDS) = true)),
    ((bit_pos < (0x40#64)) = true)

/-- [UB_BOUNDS] at 49:28: Index in bounds 'word_idx < 4' for 'frame_bitmap' -/
abbrev alloc_specific_frame_ob_3_Prop : Prop :=
  ∀ (frame_idx : Word) (word_idx : Word) (bit_pos : Word) (h0 : ((ValidFrameIndex frame_idx) = true)) (h1 : ((word_idx == (frame_idx >>> (6#64))) = true)) (h2 : ((bit_pos == (frame_idx &&& (0x3f#64))) = true)) (h3 : ((word_idx < BITMAP_WORDS) = true)) (h4 : ((bit_pos < (0x40#64)) = true)),
    ((word_idx < (4#64)) = true)

/-- [UB_SHIFT] at 50:15: Shift amount < 64 in 'word >> bit_pos' -/
abbrev alloc_specific_frame_ob_4_Prop : Prop :=
  ∀ (mem : MemState) (frame_idx : Word) (word_idx : Word) (bit_pos : Word) (word : Word) (h0 : ((ValidFrameIndex frame_idx) = true)) (h1 : ((word_idx == (frame_idx >>> (6#64))) = true)) (h2 : ((bit_pos == (frame_idx &&& (0x3f#64))) = true)) (h3 : ((word_idx < BITMAP_WORDS) = true)) (h4 : ((bit_pos < (0x40#64)) = true)) (h5 : ((word == (mem.frame_bitmap word_idx)) = true)),
    ((bit_pos < (0x40#64)) = true)

/-- [RETURN_POSTCOND] at 51:9: Postcondition 'PageAlignedOrNull(phys_addr)' at return -/
abbrev alloc_specific_frame_ob_5_Prop : Prop :=
  ∀ (mem : MemState) (frame_idx : Word) (word_idx : Word) (bit_pos : Word) (word : Word) (h0 : ((ValidFrameIndex frame_idx) = true)) (h1 : ((word_idx == (frame_idx >>> (6#64))) = true)) (h2 : ((bit_pos == (frame_idx &&& (0x3f#64))) = true)) (h3 : ((word_idx < BITMAP_WORDS) = true)) (h4 : ((bit_pos < (0x40#64)) = true)) (h5 : ((word == (mem.frame_bitmap word_idx)) = true)) (h6 : ((((word >>> bit_pos) &&& (1#64)) != (0#64)) = true)),
    ((PageAlignedOrNull ALLOC_OOM) = true)

/-- [UB_BOUNDS] at 54:39: Index in bounds 'word_idx < 4' for 'frame_bitmap' -/
abbrev alloc_specific_frame_ob_6_Prop : Prop :=
  ∀ (mem : MemState) (frame_idx : Word) (word_idx : Word) (bit_pos : Word) (word : Word) (h0 : ((ValidFrameIndex frame_idx) = true)) (h1 : ((word_idx == (frame_idx >>> (6#64))) = true)) (h2 : ((bit_pos == (frame_idx &&& (0x3f#64))) = true)) (h3 : ((word_idx < BITMAP_WORDS) = true)) (h4 : ((bit_pos < (0x40#64)) = true)) (h5 : ((word == (mem.frame_bitmap word_idx)) = true)) (h6 : ((!(((word >>> bit_pos) &&& (1#64)) != (0#64))) = true)),
    ((word_idx < (4#64)) = true)

/-- [CALL_PRECOND] at 55:20: Precondition 'bit_pos < 64' for call to 'set_bit_via_ref' -/
abbrev alloc_specific_frame_ob_7_Prop : Prop :=
  ∀ (mem : MemState) (frame_idx : Word) (word_idx : Word) (bit_pos : Word) (word : Word) (h0 : ((ValidFrameIndex frame_idx) = true)) (h1 : ((word_idx == (frame_idx >>> (6#64))) = true)) (h2 : ((bit_pos == (frame_idx &&& (0x3f#64))) = true)) (h3 : ((word_idx < BITMAP_WORDS) = true)) (h4 : ((bit_pos < (0x40#64)) = true)) (h5 : ((word == (mem.frame_bitmap word_idx)) = true)) (h6 : ((!(((word >>> bit_pos) &&& (1#64)) != (0#64))) = true)),
    ((bit_pos < (0x40#64)) = true)

/-- [UB_SHIFT] at 57:38: Shift amount < 64 in 'frame_idx << 12' -/
abbrev alloc_specific_frame_ob_8_Prop : Prop :=
  ∀ (mem : MemState) (frame_idx : Word) (word_idx : Word) (bit_pos : Word) (word : Word) (h0 : ((ValidFrameIndex frame_idx) = true)) (h1 : ((word_idx == (frame_idx >>> (6#64))) = true)) (h2 : ((bit_pos == (frame_idx &&& (0x3f#64))) = true)) (h3 : ((word_idx < BITMAP_WORDS) = true)) (h4 : ((bit_pos < (0x40#64)) = true)) (h5 : ((word == (mem.frame_bitmap word_idx)) = true)) (h6 : ((!(((word >>> bit_pos) &&& (1#64)) != (0#64))) = true)),
    (((12#64) < (0x40#64)) = true)

/-- [INTERNAL_MUST] at 58:5: Assertion 'must(addr >= RAM_BASE)' -/
abbrev alloc_specific_frame_ob_9_Prop : Prop :=
  ∀ (mem : MemState) (frame_idx : Word) (word_idx : Word) (bit_pos : Word) (word : Word) (addr : Word) (h0 : ((ValidFrameIndex frame_idx) = true)) (h1 : ((word_idx == (frame_idx >>> (6#64))) = true)) (h2 : ((bit_pos == (frame_idx &&& (0x3f#64))) = true)) (h3 : ((word_idx < BITMAP_WORDS) = true)) (h4 : ((bit_pos < (0x40#64)) = true)) (h5 : ((word == (mem.frame_bitmap word_idx)) = true)) (h6 : ((!(((word >>> bit_pos) &&& (1#64)) != (0#64))) = true)) (h7 : ((addr == (RAM_BASE + (frame_idx <<< (12#64)))) = true)),
    ((RAM_BASE <= addr) = true)

/-- [INTERNAL_MUST] at 59:5: Assertion 'must(addr & 0xFFF == 0)' -/
abbrev alloc_specific_frame_ob_10_Prop : Prop :=
  ∀ (mem : MemState) (frame_idx : Word) (word_idx : Word) (bit_pos : Word) (word : Word) (addr : Word) (h0 : ((ValidFrameIndex frame_idx) = true)) (h1 : ((word_idx == (frame_idx >>> (6#64))) = true)) (h2 : ((bit_pos == (frame_idx &&& (0x3f#64))) = true)) (h3 : ((word_idx < BITMAP_WORDS) = true)) (h4 : ((bit_pos < (0x40#64)) = true)) (h5 : ((word == (mem.frame_bitmap word_idx)) = true)) (h6 : ((!(((word >>> bit_pos) &&& (1#64)) != (0#64))) = true)) (h7 : ((addr == (RAM_BASE + (frame_idx <<< (12#64)))) = true)) (h8 : ((RAM_BASE <= addr) = true)),
    (((addr &&& (0xfff#64)) == (0#64)) = true)

/-- [RETURN_POSTCOND] at 60:5: Postcondition 'PageAlignedOrNull(phys_addr)' at return -/
abbrev alloc_specific_frame_ob_11_Prop : Prop :=
  ∀ (mem : MemState) (frame_idx : Word) (word_idx : Word) (bit_pos : Word) (word : Word) (addr : Word) (h0 : ((ValidFrameIndex frame_idx) = true)) (h1 : ((word_idx == (frame_idx >>> (6#64))) = true)) (h2 : ((bit_pos == (frame_idx &&& (0x3f#64))) = true)) (h3 : ((word_idx < BITMAP_WORDS) = true)) (h4 : ((bit_pos < (0x40#64)) = true)) (h5 : ((word == (mem.frame_bitmap word_idx)) = true)) (h6 : ((!(((word >>> bit_pos) &&& (1#64)) != (0#64))) = true)) (h7 : ((addr == (RAM_BASE + (frame_idx <<< (12#64)))) = true)) (h8 : ((RAM_BASE <= addr) = true)) (h9 : (((addr &&& (0xfff#64)) == (0#64)) = true)),
    ((PageAlignedOrNull addr) = true)

/-- [LOOP_INV_INIT] at 65:41: Loop invariant holds on entry: 'w <= BITMAP_WORDS' -/
abbrev alloc_first_free_ob_0_Prop : Prop :=
  ∀ (w : Word) (h0 : ((w == (0#64)) = true)),
    ((w <= BITMAP_WORDS) = true)

/-- [UB_BOUNDS] at 66:32: Index in bounds 'w < 4' for 'frame_bitmap' -/
abbrev alloc_first_free_ob_1_Prop : Prop :=
  ∀ (w : Word) (h0 : ((w <= BITMAP_WORDS) = true)) (h1 : ((w < BITMAP_WORDS) = true)),
    ((w < (4#64)) = true)

/-- [LOOP_INV_INIT] at 69:39: Loop invariant holds on entry: 'b <= 64' -/
abbrev alloc_first_free_ob_2_Prop : Prop :=
  ∀ (mem : MemState) (w : Word) (bits : Word) (b : Word) (h0 : ((w <= BITMAP_WORDS) = true)) (h1 : ((w < BITMAP_WORDS) = true)) (h2 : ((bits == (mem.frame_bitmap w)) = true)) (h3 : ((bits != (0xffffffffffffffff#64)) = true)) (h4 : ((b == (0#64)) = true)),
    ((b <= (0x40#64)) = true)

/-- [LOOP_INV_INIT] at 69:48: Loop invariant holds on entry: 'w < BITMAP_WORDS' -/
abbrev alloc_first_free_ob_3_Prop : Prop :=
  ∀ (mem : MemState) (w : Word) (bits : Word) (b : Word) (h0 : ((w <= BITMAP_WORDS) = true)) (h1 : ((w < BITMAP_WORDS) = true)) (h2 : ((bits == (mem.frame_bitmap w)) = true)) (h3 : ((bits != (0xffffffffffffffff#64)) = true)) (h4 : ((b == (0#64)) = true)),
    ((w < BITMAP_WORDS) = true)

/-- [UB_SHIFT] at 70:27: Shift amount < 64 in 'bits >> b' -/
abbrev alloc_first_free_ob_4_Prop : Prop :=
  ∀ (w : Word) (bits : Word) (b : Word) (h0 : ((w <= BITMAP_WORDS) = true)) (h1 : ((w < BITMAP_WORDS) = true)) (h2 : ((bits != (0xffffffffffffffff#64)) = true)) (h3 : ((b <= (0x40#64)) = true)) (h4 : ((w < BITMAP_WORDS) = true)) (h5 : ((b < (0x40#64)) = true)),
    ((b < (0x40#64)) = true)

/-- [UB_BOUNDS] at 71:49: Index in bounds 'w < 4' for 'frame_bitmap' -/
abbrev alloc_first_free_ob_5_Prop : Prop :=
  ∀ (w : Word) (bits : Word) (b : Word) (h0 : ((w <= BITMAP_WORDS) = true)) (h1 : ((w < BITMAP_WORDS) = true)) (h2 : ((bits != (0xffffffffffffffff#64)) = true)) (h3 : ((b <= (0x40#64)) = true)) (h4 : ((w < BITMAP_WORDS) = true)) (h5 : ((b < (0x40#64)) = true)) (h6 : ((((bits >>> b) &&& (1#64)) == (0#64)) = true)),
    ((w < (4#64)) = true)

/-- [CALL_PRECOND] at 72:36: Precondition 'bit_pos < 64' for call to 'set_bit_via_ref' -/
abbrev alloc_first_free_ob_6_Prop : Prop :=
  ∀ (w : Word) (bits : Word) (b : Word) (h0 : ((w <= BITMAP_WORDS) = true)) (h1 : ((w < BITMAP_WORDS) = true)) (h2 : ((bits != (0xffffffffffffffff#64)) = true)) (h3 : ((b <= (0x40#64)) = true)) (h4 : ((w < BITMAP_WORDS) = true)) (h5 : ((b < (0x40#64)) = true)) (h6 : ((((bits >>> b) &&& (1#64)) == (0#64)) = true)),
    ((b < (0x40#64)) = true)

/-- [UB_SHIFT] at 73:40: Shift amount < 64 in 'w << 6' -/
abbrev alloc_first_free_ob_7_Prop : Prop :=
  ∀ (w : Word) (bits : Word) (b : Word) (h0 : ((w <= BITMAP_WORDS) = true)) (h1 : ((w < BITMAP_WORDS) = true)) (h2 : ((bits != (0xffffffffffffffff#64)) = true)) (h3 : ((b <= (0x40#64)) = true)) (h4 : ((w < BITMAP_WORDS) = true)) (h5 : ((b < (0x40#64)) = true)) (h6 : ((((bits >>> b) &&& (1#64)) == (0#64)) = true)),
    (((6#64) < (0x40#64)) = true)

/-- [INTERNAL_MUST] at 74:21: Assertion 'must(frame_idx < TOTAL_FRAMES)' -/
abbrev alloc_first_free_ob_8_Prop : Prop :=
  ∀ (w : Word) (bits : Word) (b : Word) (frame_idx : Word) (h0 : ((w <= BITMAP_WORDS) = true)) (h1 : ((w < BITMAP_WORDS) = true)) (h2 : ((bits != (0xffffffffffffffff#64)) = true)) (h3 : ((b <= (0x40#64)) = true)) (h4 : ((w < BITMAP_WORDS) = true)) (h5 : ((b < (0x40#64)) = true)) (h6 : ((((bits >>> b) &&& (1#64)) == (0#64)) = true)) (h7 : ((frame_idx == ((w <<< (6#64)) + b)) = true)),
    ((frame_idx < TOTAL_FRAMES) = true)

/-- [UB_SHIFT] at 75:54: Shift amount < 64 in 'frame_idx << 12' -/
abbrev alloc_first_free_ob_9_Prop : Prop :=
  ∀ (w : Word) (bits : Word) (b : Word) (frame_idx : Word) (h0 : ((w <= BITMAP_WORDS) = true)) (h1 : ((w < BITMAP_WORDS) = true)) (h2 : ((bits != (0xffffffffffffffff#64)) = true)) (h3 : ((b <= (0x40#64)) = true)) (h4 : ((w < BITMAP_WORDS) = true)) (h5 : ((b < (0x40#64)) = true)) (h6 : ((((bits >>> b) &&& (1#64)) == (0#64)) = true)) (h7 : ((frame_idx == ((w <<< (6#64)) + b)) = true)) (h8 : ((frame_idx < TOTAL_FRAMES) = true)),
    (((12#64) < (0x40#64)) = true)

/-- [RETURN_POSTCOND] at 76:21: Postcondition 'PageAlignedOrNull(phys_addr)' at return -/
abbrev alloc_first_free_ob_10_Prop : Prop :=
  ∀ (w : Word) (bits : Word) (b : Word) (frame_idx : Word) (addr : Word) (h0 : ((w <= BITMAP_WORDS) = true)) (h1 : ((w < BITMAP_WORDS) = true)) (h2 : ((bits != (0xffffffffffffffff#64)) = true)) (h3 : ((b <= (0x40#64)) = true)) (h4 : ((w < BITMAP_WORDS) = true)) (h5 : ((b < (0x40#64)) = true)) (h6 : ((((bits >>> b) &&& (1#64)) == (0#64)) = true)) (h7 : ((frame_idx == ((w <<< (6#64)) + b)) = true)) (h8 : ((frame_idx < TOTAL_FRAMES) = true)) (h9 : ((addr == (RAM_BASE + (frame_idx <<< (12#64)))) = true)),
    ((PageAlignedOrNull addr) = true)

/-- [RETURN_POSTCOND] at 83:5: Postcondition 'PageAlignedOrNull(phys_addr)' at return -/
abbrev alloc_first_free_ob_11_Prop : Prop :=
  ∀ (w : Word) (h0 : ((w <= BITMAP_WORDS) = true)) (h1 : ((!(w < BITMAP_WORDS)) = true)),
    ((PageAlignedOrNull ALLOC_OOM) = true)

/-- [UB_SHIFT] at 92:28: Shift amount < 64 in 'offset >> 12' -/
abbrev free_frame_ob_0_Prop : Prop :=
  ∀ (phys_addr : Word) (offset : Word) (h0 : ((RAM_BASE <= phys_addr) = true)) (h1 : (((phys_addr &&& (0xfff#64)) == (0#64)) = true)) (h2 : ((offset == (phys_addr - RAM_BASE)) = true)),
    (((12#64) < (0x40#64)) = true)

/-- [UB_SHIFT] at 96:30: Shift amount < 64 in 'frame_idx >> 6' -/
abbrev free_frame_ob_1_Prop : Prop :=
  ∀ (phys_addr : Word) (offset : Word) (frame_idx : Word) (h0 : ((RAM_BASE <= phys_addr) = true)) (h1 : (((phys_addr &&& (0xfff#64)) == (0#64)) = true)) (h2 : ((offset == (phys_addr - RAM_BASE)) = true)) (h3 : ((frame_idx == (offset >>> (12#64))) = true)) (h4 : ((!(TOTAL_FRAMES <= frame_idx)) = true)),
    (((6#64) < (0x40#64)) = true)

/-- [INTERNAL_MUST] at 98:5: Assertion 'must(word_idx < BITMAP_WORDS)' -/
abbrev free_frame_ob_2_Prop : Prop :=
  ∀ (phys_addr : Word) (offset : Word) (frame_idx : Word) (word_idx : Word) (bit_pos : Word) (h0 : ((RAM_BASE <= phys_addr) = true)) (h1 : (((phys_addr &&& (0xfff#64)) == (0#64)) = true)) (h2 : ((offset == (phys_addr - RAM_BASE)) = true)) (h3 : ((frame_idx == (offset >>> (12#64))) = true)) (h4 : ((!(TOTAL_FRAMES <= frame_idx)) = true)) (h5 : ((word_idx == (frame_idx >>> (6#64))) = true)) (h6 : ((bit_pos == (frame_idx &&& (0x3f#64))) = true)),
    ((word_idx < BITMAP_WORDS) = true)

/-- [INTERNAL_MUST] at 99:5: Assertion 'must(bit_pos < 64)' -/
abbrev free_frame_ob_3_Prop : Prop :=
  ∀ (phys_addr : Word) (offset : Word) (frame_idx : Word) (word_idx : Word) (bit_pos : Word) (h0 : ((RAM_BASE <= phys_addr) = true)) (h1 : (((phys_addr &&& (0xfff#64)) == (0#64)) = true)) (h2 : ((offset == (phys_addr - RAM_BASE)) = true)) (h3 : ((frame_idx == (offset >>> (12#64))) = true)) (h4 : ((!(TOTAL_FRAMES <= frame_idx)) = true)) (h5 : ((word_idx == (frame_idx >>> (6#64))) = true)) (h6 : ((bit_pos == (frame_idx &&& (0x3f#64))) = true)) (h7 : ((word_idx < BITMAP_WORDS) = true)),
    ((bit_pos < (0x40#64)) = true)

/-- [UB_BOUNDS] at 101:28: Index in bounds 'word_idx < 4' for 'frame_bitmap' -/
abbrev free_frame_ob_4_Prop : Prop :=
  ∀ (phys_addr : Word) (offset : Word) (frame_idx : Word) (word_idx : Word) (bit_pos : Word) (h0 : ((RAM_BASE <= phys_addr) = true)) (h1 : (((phys_addr &&& (0xfff#64)) == (0#64)) = true)) (h2 : ((offset == (phys_addr - RAM_BASE)) = true)) (h3 : ((frame_idx == (offset >>> (12#64))) = true)) (h4 : ((!(TOTAL_FRAMES <= frame_idx)) = true)) (h5 : ((word_idx == (frame_idx >>> (6#64))) = true)) (h6 : ((bit_pos == (frame_idx &&& (0x3f#64))) = true)) (h7 : ((word_idx < BITMAP_WORDS) = true)) (h8 : ((bit_pos < (0x40#64)) = true)),
    ((word_idx < (4#64)) = true)

/-- [UB_SHIFT] at 103:15: Shift amount < 64 in 'word >> bit_pos' -/
abbrev free_frame_ob_5_Prop : Prop :=
  ∀ (mem : MemState) (phys_addr : Word) (offset : Word) (frame_idx : Word) (word_idx : Word) (bit_pos : Word) (word : Word) (h0 : ((RAM_BASE <= phys_addr) = true)) (h1 : (((phys_addr &&& (0xfff#64)) == (0#64)) = true)) (h2 : ((offset == (phys_addr - RAM_BASE)) = true)) (h3 : ((frame_idx == (offset >>> (12#64))) = true)) (h4 : ((!(TOTAL_FRAMES <= frame_idx)) = true)) (h5 : ((word_idx == (frame_idx >>> (6#64))) = true)) (h6 : ((bit_pos == (frame_idx &&& (0x3f#64))) = true)) (h7 : ((word_idx < BITMAP_WORDS) = true)) (h8 : ((bit_pos < (0x40#64)) = true)) (h9 : ((word == (mem.frame_bitmap word_idx)) = true)),
    ((bit_pos < (0x40#64)) = true)

/-- [UB_BOUNDS] at 107:33: Index in bounds 'word_idx < 4' for 'frame_bitmap' -/
abbrev free_frame_ob_6_Prop : Prop :=
  ∀ (mem : MemState) (phys_addr : Word) (offset : Word) (frame_idx : Word) (word_idx : Word) (bit_pos : Word) (word : Word) (h0 : ((RAM_BASE <= phys_addr) = true)) (h1 : (((phys_addr &&& (0xfff#64)) == (0#64)) = true)) (h2 : ((offset == (phys_addr - RAM_BASE)) = true)) (h3 : ((frame_idx == (offset >>> (12#64))) = true)) (h4 : ((!(TOTAL_FRAMES <= frame_idx)) = true)) (h5 : ((word_idx == (frame_idx >>> (6#64))) = true)) (h6 : ((bit_pos == (frame_idx &&& (0x3f#64))) = true)) (h7 : ((word_idx < BITMAP_WORDS) = true)) (h8 : ((bit_pos < (0x40#64)) = true)) (h9 : ((word == (mem.frame_bitmap word_idx)) = true)) (h10 : ((!(((word >>> bit_pos) &&& (1#64)) == (0#64))) = true)),
    ((word_idx < (4#64)) = true)

/-- [CALL_PRECOND] at 108:22: Precondition 'bit_pos < 64' for call to 'clear_bit_via_ref' -/
abbrev free_frame_ob_7_Prop : Prop :=
  ∀ (mem : MemState) (phys_addr : Word) (offset : Word) (frame_idx : Word) (word_idx : Word) (bit_pos : Word) (word : Word) (h0 : ((RAM_BASE <= phys_addr) = true)) (h1 : (((phys_addr &&& (0xfff#64)) == (0#64)) = true)) (h2 : ((offset == (phys_addr - RAM_BASE)) = true)) (h3 : ((frame_idx == (offset >>> (12#64))) = true)) (h4 : ((!(TOTAL_FRAMES <= frame_idx)) = true)) (h5 : ((word_idx == (frame_idx >>> (6#64))) = true)) (h6 : ((bit_pos == (frame_idx &&& (0x3f#64))) = true)) (h7 : ((word_idx < BITMAP_WORDS) = true)) (h8 : ((bit_pos < (0x40#64)) = true)) (h9 : ((word == (mem.frame_bitmap word_idx)) = true)) (h10 : ((!(((word >>> bit_pos) &&& (1#64)) == (0#64))) = true)),
    ((bit_pos < (0x40#64)) = true)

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
