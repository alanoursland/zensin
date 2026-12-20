/- The bit reader of examples/zlib_inflate.zs (`in_byte`, `read_bits`) reads the bits that
   the specification's `Deflate.readBits` reads (RFC 1951 §3.1.1).

   Copyright (c) 2026 Alan Oursland. MIT License, see LICENSE at the repository root. -/
import Gen.ZlibInflate
import Deflate

namespace Proofs.ZlibInflate

open Gen.ZlibInflate Deflate Deflate.Proofs Deflate.Relation

/-- The word whose value is `n`. -/
abbrev w (n : Nat) : Word := BitVec.ofNat 64 n

/-- The module's input buffer holds `inp`. A `u8` array is read through a mask, so only
    the low byte of each word matters. -/
structure InputIs (m : MemState) (inp : List UInt8) : Prop where
  small : inp.length ≤ 2 ^ 20
  len : m.in_len 0#64 = w inp.length
  byte : ∀ i (h : i < inp.length), m.input (w i) &&& 255#64 = w inp[i].toNat

theorem InputIs.of_eq {m m' : MemState} {inp : List UInt8} (h : InputIs m inp)
    (h1 : m'.in_len = m.in_len) (h2 : m'.input = m.input) : InputIs m' inp :=
  ⟨h.small, h1 ▸ h.len, h2 ▸ h.byte⟩

/-! ## Words -/

theorem w_toNat {n : Nat} (h : n < 2 ^ 64) : (w n).toNat = n := by
  simp [w, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem w_add (a b : Nat) : w a + w b = w (a + b) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, Nat.add_mod]

theorem w_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : w a = w b) : a = b := by
  have := congrArg BitVec.toNat h; rwa [w_toNat ha, w_toNat hb] at this

theorem w_lt {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : (w a < w b) = decide (a < b) := by
  simp [BitVec.lt_def, w_toNat ha, w_toNat hb]

theorem w_le {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : (w a ≤ w b) = decide (a ≤ b) := by
  simp [BitVec.le_def, w_toNat ha, w_toNat hb]

theorem w_beq {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : (w a == w b) = decide (a = b) := by
  by_cases h : a = b
  · subst h; simp
  · simp [h]; exact fun e => h (w_inj ha hb e)

theorem w_shr3 (q : Nat) (h : q < 2 ^ 64) : w q >>> 3#64 = w (q / 8) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, w_toNat h,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self q 8) h)]

theorem w_and7 (q : Nat) (h : q < 2 ^ 64) : w q &&& 7#64 = w (q % 8) := by
  apply BitVec.eq_of_toNat_eq
  have : q % 8 < 2 ^ 64 := by omega
  simp only [BitVec.toNat_and, w_toNat h, w_toNat this]
  rw [show (7#64).toNat = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

/-- One bit of a byte, as the reader extracts it. -/
theorem w_bit (b i : Nat) (hb : b < 256) (hi : i < 8) :
    (w b >>> w i) &&& 1#64 = w (if b.testBit i then 1 else 0) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : b < 2 ^ 64 := by omega
  have h2 : i < 2 ^ 64 := by omega
  rw [BitVec.ushiftRight_eq', BitVec.toNat_and, BitVec.toNat_ushiftRight, w_toNat h1, w_toNat h2]
  rw [show (1#64).toNat = 1 from rfl]
  rw [w_toNat (by split <;> omega)]
  simp only [Nat.testBit, Nat.and_comm 1]
  rw [Nat.and_one_is_mod]
  split <;> rename_i h <;> simp_all

/-- Adding a bit above the low `i` bits. -/
theorem w_or_shift (a bit i : Nat) (ha : a < 2 ^ i) (hbit : bit ≤ 1) (hi : i < 16) :
    w a ||| (w bit <<< w i) = w (a + 2 ^ i * bit) := by
  apply BitVec.eq_of_toNat_eq
  have hp : 2 ^ i < 2 ^ 16 := Nat.pow_lt_pow_right (by decide) hi
  have h16 : (2 : Nat) ^ 16 < 2 ^ 64 := by decide
  have hbit' : 2 ^ i * bit ≤ 2 ^ i := by
    calc 2 ^ i * bit ≤ 2 ^ i * 1 := Nat.mul_le_mul_left _ hbit
      _ = 2 ^ i := Nat.mul_one _
  rw [BitVec.shiftLeft_eq', BitVec.toNat_or, BitVec.toNat_shiftLeft, w_toNat (by omega), w_toNat (by omega),
    w_toNat (by omega), w_toNat (by omega), Nat.shiftLeft_eq, Nat.mul_comm bit,
    Nat.mod_eq_of_lt (by omega), Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt ha, Nat.add_comm]

/-! ## The bits of the input -/

theorem length_bitsOf (inp : List UInt8) : (bitsOf inp).length = 8 * inp.length := by
  induction inp with
  | nil => rfl
  | cons b rest ih =>
    simp only [bitsOf, List.flatMap_cons, List.length_append, List.length_map,
      List.length_range] at ih ⊢
    rw [ih]; simp; omega

theorem getElem_bitsOf : ∀ (inp : List UInt8) (q : Nat) (h : q < (bitsOf inp).length),
    (bitsOf inp)[q] = (inp[q / 8]'(by rw [length_bitsOf] at h; omega)).toNat.testBit (q % 8)
  | [], q, h => by simp [bitsOf] at h
  | b :: rest, q, h => by
    have hr := getElem_bitsOf rest
    simp only [bitsOf, List.flatMap_cons] at h hr ⊢
    by_cases hq : q < 8
    · rw [List.getElem_append_left (by simp; omega)]
      simp [Nat.div_eq_of_lt hq, Nat.mod_eq_of_lt hq]
    · have hl : ((List.range 8).map fun i => b.toNat.testBit i).length = 8 := by simp
      rw [List.getElem_append_right (by omega)]
      simp only [hl]
      rw [hr (q - 8) (by rw [List.length_append, hl] at h; omega)]
      have e1 : (q - 8) / 8 = q / 8 - 1 := by omega
      have e2 : (q - 8) % 8 = q % 8 := by omega
      have e3 : q / 8 = (q / 8 - 1) + 1 := by omega
      simp only [e1, e2]
      conv => rhs; rw [List.getElem_cons]
      split
      · omega
      · rfl

/-! ## The specification's reader -/

/-- The number that bits spell, least significant first (§3.1.1). -/
def lsbVal : List Bool → Nat
  | [] => 0
  | b :: rest => (if b then 1 else 0) + 2 * lsbVal rest

theorem lsbVal_lt : ∀ (l : List Bool), lsbVal l < 2 ^ l.length
  | [] => by simp [lsbVal]
  | b :: rest => by
    have := lsbVal_lt rest
    simp only [lsbVal, List.length_cons, Nat.pow_succ]
    split <;> omega

theorem lsbVal_append_single : ∀ (l : List Bool) (b : Bool),
    lsbVal (l ++ [b]) = lsbVal l + 2 ^ l.length * (if b then 1 else 0)
  | [], b => by simp [lsbVal]
  | a :: rest, b => by
    simp only [List.cons_append, lsbVal, lsbVal_append_single rest b, List.length_cons,
      Nat.pow_succ]
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm 2 (2 ^ rest.length)]
    omega

theorem lsbBits_lsbVal : ∀ (l : List Bool), lsbBits l.length (lsbVal l) = l
  | [] => rfl
  | b :: rest => by rw [List.length_cons, lsbVal, lsbBits_bit, lsbBits_lsbVal rest]

theorem readBits_run (n : Nat) (bits : List Bool) (pos : Nat) (h : n ≤ bits.length) :
    (readBits n).run ⟨bits, pos⟩ = .ok (lsbVal (bits.take n), ⟨bits.drop n, pos + n⟩) := by
  have hl : (bits.take n).length = n := by simp; omega
  have hv : lsbVal (bits.take n) < 2 ^ n := by have := lsbVal_lt (bits.take n); rwa [hl] at this
  have hp := readBits_parses n (lsbVal (bits.take n)) hv
  have := hp ⟨bits, pos⟩ (bits.drop n) (by
    show bits = _ ++ _
    have e := lsbBits_lsbVal (bits.take n)
    rw [hl] at e
    rw [e, List.take_append_drop])
  rw [this, length_lsbBits]

theorem readBits_short (n : Nat) (bits : List Bool) (pos : Nat) (h : bits.length < n) :
    ∃ e, (readBits n).run ⟨bits, pos⟩ = .error e := by
  match hr : (readBits n).run ⟨bits, pos⟩ with
  | .error e => exact ⟨e, rfl⟩
  | .ok (v, r') =>
    obtain ⟨w', hb, _, _, hw⟩ := readBits_spells n _ _ _ hr
    have := congrArg List.length hb
    simp [hw, length_lsbBits] at this
    omega

/-! ## The implementation's reader -/

theorem in_byte_eq {m : MemState} {inp : List UInt8} (hi : InputIs m inp) (j : Nat)
    (hj : j < inp.length) : in_byte m (w j) = some (w inp[j].toNat, m) := by
  have hlen := hi.small
  have hlt : w j < (0x100000#64) := by
    rw [BitVec.lt_def, w_toNat (by omega)]; simp; omega
  simp [in_byte, IN_CAP, hlt, hi.byte j hj]

/-- One bit of the input, as `read_bits` extracts it. -/
theorem read_bit_eq {m : MemState} {inp : List UInt8} (hi : InputIs m inp) (q : Nat)
    (hq : q < (bitsOf inp).length) :
    (do let (b, m') ← in_byte m (w q >>> 3#64)
        pure ((b >>> (w q &&& 7#64)) &&& 1#64, m') : Option (Word × MemState)) =
      some (w (if (bitsOf inp)[q] then 1 else 0), m) := by
  have hlen := hi.small
  rw [length_bitsOf] at hq
  have hq64 : q < 2 ^ 64 := by omega
  rw [w_shr3 q hq64, in_byte_eq hi (q / 8) (by omega), w_and7 q hq64, getElem_bitsOf]
  simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  rw [w_bit _ _ (UInt8.toNat_lt _) (Nat.mod_lt _ (by decide))]

theorem take_succ_bits {l : List Bool} {i : Nat} (h : i < l.length) :
    l.take (i + 1) = l.take i ++ [l[i]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem h]; rfl

theorem read_bits_loop {m : MemState} {inp : List UInt8} (hi : InputIs m inp) (pos n : Nat)
    (hn : n ≤ 16) (hle : pos + n ≤ 8 * inp.length) :
    ∀ k i fuel, i + k = n → k < fuel →
      read_bits.__loop_0 (w n) (w pos) fuel m (w (lsbVal (((bitsOf inp).drop pos).take i))) (w i) =
        some (.next (m, w (lsbVal (((bitsOf inp).drop pos).take n)), w n)) := by
  have hlen := hi.small
  intro k
  induction k with
  | zero =>
    intro i fuel hi0 hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    simp only [Nat.add_zero] at hi0
    subst hi0
    rw [read_bits.__loop_0.eq_2]
    simp
  | succ k ih =>
    intro i fuel hik hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hin : i < n := by omega
    have hq : pos + i < (bitsOf inp).length := by rw [length_bitsOf]; omega
    have hq64 : pos + i < 2 ^ 64 := by omega
    rw [read_bits.__loop_0.eq_2]
    have hc : (w i < w n) = true := by rw [w_lt (by omega) (by omega)]; simp [hin]
    have hj : (pos + i) / 8 < inp.length := by rw [length_bitsOf] at hq; omega
    simp only [hc, ite_true, w_add, w_shr3 _ hq64, in_byte_eq hi _ hj, w_and7 _ hq64]
    rw [w_bit _ _ (UInt8.toNat_lt _) (Nat.mod_lt _ (by decide)), ← getElem_bitsOf _ _ hq]
    have hdl : i < ((bitsOf inp).drop pos).length := by simp; omega
    have hv := lsbVal_lt (((bitsOf inp).drop pos).take i)
    have htl : (((bitsOf inp).drop pos).take i).length = i := by simp; omega
    rw [htl] at hv
    rw [w_or_shift _ _ _ hv (by split <;> omega) (by omega)]
    have e : (bitsOf inp)[pos + i] = ((bitsOf inp).drop pos)[i] := by simp
    rw [e]
    have := ih (i + 1) f (by omega) (by omega)
    rw [take_succ_bits hdl, lsbVal_append_single, htl] at this
    simpa using this

/-- The specification's reader `r` and the module agree: `m` holds the input `inp`, and both
    are at the same bit. `base` bits of the input come before the stream that `r` reads (a
    zlib header, for instance), so `r.pos` counts from there. -/
structure Reading (m : MemState) (inp : List UInt8) (base : Nat) (r : Reader) : Prop where
  input : InputIs m inp
  bits : r.bits = (bitsOf inp).drop (base + r.pos)
  pos : m.bitpos 0#64 = w (base + r.pos)
  le : base + r.pos ≤ 8 * inp.length

theorem w_mul8 (a : Nat) (h : a ≤ 2 ^ 20) : w a * 8#64 = w (8 * a) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, w_toNat (by omega), w_toNat (by omega)]
  simp; omega

theorem read_bits_top {m : MemState} {inp : List UInt8} {pos n : Nat} (hi : InputIs m inp)
    (hp : m.bitpos 0#64 = w pos) (hpl : pos ≤ 8 * inp.length) (hn : n ≤ 16) (fuel : Nat)
    (hf : n < fuel) :
    read_bits m (w n) fuel =
      if 8 * inp.length < pos + n then some (ERR, m)
      else some (w (lsbVal (((bitsOf inp).drop pos).take n)), m.set_bitpos 0#64 (w (pos + n))) := by
  have hlen := hi.small
  unfold read_bits
  simp only [hp, hi.len, w_mul8 _ hlen, w_add, w_lt (show 8 * inp.length < 2 ^ 64 by omega)
    (show pos + n < 2 ^ 64 by omega)]
  by_cases hc : 8 * inp.length < pos + n
  · simp [hc]
  · have hl0 := read_bits_loop hi pos n hn (by omega) n 0 fuel (by omega) hf
    simp only [List.take_zero, lsbVal] at hl0
    simp only [hc, decide_false, Bool.false_eq_true]
    rw [show (0#64) = w 0 from rfl] at *
    simp [hl0]

theorem read_bits_ok {m : MemState} {inp : List UInt8} {base : Nat} {r r' : Reader} {n v : Nat}
    (h : Reading m inp base r) (hn : n ≤ 16) {fuel : Nat} (hf : n < fuel)
    (hr : (readBits n).run r = .ok (v, r')) :
    read_bits m (w n) fuel = some (w v, m.set_bitpos 0#64 (w (base + r'.pos))) ∧
      Reading (m.set_bitpos 0#64 (w (base + r'.pos))) inp base r' := by
  obtain ⟨bits, pos⟩ := r
  have hb : bits = (bitsOf inp).drop (base + pos) := h.bits
  have hpos : m.bitpos 0#64 = w (base + pos) := h.pos
  have hle : base + pos ≤ 8 * inp.length := h.le
  have hl := length_bitsOf inp
  by_cases hc : n ≤ bits.length
  · rw [readBits_run n bits pos hc] at hr
    cases hr
    have hbl : bits.length = 8 * inp.length - (base + pos) := by rw [hb]; simp [hl]
    rw [read_bits_top h.input hpos hle hn fuel hf, ite_eq_right_iff.mpr (by omega)]
    refine ⟨by rw [hb, Nat.add_assoc], ⟨h.input.of_eq rfl rfl, ?_, ?_, ?_⟩⟩
    · show bits.drop n = _
      rw [hb, List.drop_drop]; congr 1; show _ = base + (pos + n); omega
    · simp [MemState.set_bitpos]
    · show base + (pos + n) ≤ _; omega
  · obtain ⟨e, he⟩ := readBits_short n bits pos (by omega)
    rw [he] at hr; cases hr

theorem read_bits_fail {m : MemState} {inp : List UInt8} {base : Nat} {r : Reader} {n : Nat}
    {e : Error} (h : Reading m inp base r) (hn : n ≤ 16) {fuel : Nat} (hf : n < fuel)
    (hr : (readBits n).run r = .error e) : read_bits m (w n) fuel = some (ERR, m) := by
  obtain ⟨bits, pos⟩ := r
  have hb : bits = (bitsOf inp).drop (base + pos) := h.bits
  have hpos : m.bitpos 0#64 = w (base + pos) := h.pos
  have hle : base + pos ≤ 8 * inp.length := h.le
  have hl := length_bitsOf inp
  by_cases hc : n ≤ bits.length
  · rw [readBits_run n bits pos hc] at hr; cases hr
  · have hbl : bits.length = 8 * inp.length - (base + pos) := by rw [hb]; simp [hl]
    rw [read_bits_top h.input hpos hle hn fuel hf, ite_eq_left_iff.mpr (by omega)]

end Proofs.ZlibInflate
