/- `stored` in examples/zlib_inflate.zs reads a stored block as `Deflate.storedBlock` does
   (RFC 1951 §3.2.4).

   Copyright (c) 2026 Alan Oursland. MIT License, see LICENSE at the repository root. -/
import ZlibInflateCodes

namespace Proofs.ZlibInflate

open Gen.ZlibInflate Deflate Deflate.Proofs Deflate.Relation

/-- What a stored block leaves alone: the decoding tables. -/
structure Keeps' (m m' : MemState) : Prop where
  hcount : m'.hcount = m.hcount
  hsym : m'.hsym = m.hsym
  out_start : m'.out_start = m.out_start

/-! ## Byte boundaries -/

theorem nat_and_not7 (x : Nat) (h : x < 2 ^ 64) : x &&& (2 ^ 64 - 1 - 7) = x / 8 * 8 := by
  have e1 : x / 8 * 8 = (x >>> 3) <<< 3 := by
    rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have e2 : (2 ^ 64 - 1 - 7 : Nat) = (2 ^ 61 - 1) <<< 3 := by decide
  rw [e1, e2]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one,
    Nat.testBit_shiftRight]
  by_cases h3 : 3 ≤ i
  · by_cases h64 : i < 64
    · simp [h3, show i - 3 < 61 by omega, show 3 + (i - 3) = i by omega]
    · have : x.testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [h3, this, show ¬ (i - 3 < 61) by omega, show 3 + (i - 3) = i by omega]
  · simp [h3]

/-- `(x + 7) & ~7` rounds `x` up to a multiple of 8. -/
theorem w_round8 (x : Nat) (h : x + 7 < 2 ^ 64) :
    (w x + 7#64) &&& ~~~(7#64) = w ((x + 7) / 8 * 8) := by
  rw [show (7#64) = w 7 from rfl, w_add]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_not, w_toNat h,
    w_toNat (show (x + 7) / 8 * 8 < 2 ^ 64 by omega)]
  exact nat_and_not7 _ h

theorem bitsOf_append (a b : List UInt8) : bitsOf (a ++ b) = bitsOf a ++ bitsOf b :=
  List.flatMap_append

theorem drop_bitsOf : ∀ (inp : List UInt8) (S : Nat), (bitsOf inp).drop (8 * S) = bitsOf (inp.drop S)
  | inp, 0 => by simp
  | [], S + 1 => by simp [bitsOf]
  | b :: rest, S + 1 => by
    have hl : ((List.range 8).map fun i => b.toNat.testBit i).length = 8 := by simp
    show (((List.range 8).map fun i => b.toNat.testBit i) ++ bitsOf rest).drop (8 * (S + 1)) = _
    rw [show 8 * (S + 1) = 8 + 8 * S by omega, ← List.drop_drop, List.drop_left' hl, drop_bitsOf rest S]
    rfl

/-! ## The specification, unfolded -/

theorem storedBlock_eq (out : Array UInt8) (r : Reader) :
    (storedBlock out).run r =
      match (readBits 16).run ⟨r.bits.drop ((8 - r.pos % 8) % 8), r.pos + (8 - r.pos % 8) % 8⟩ with
      | .error e => .error e
      | .ok (len, r₁) =>
        match (readBits 16).run r₁ with
        | .error e => .error e
        | .ok (nlen, r₂) =>
          if nlen != 65535 - len then .error .storedLengthMismatch
          else (readBytes out len).run r₂ := by
  unfold storedBlock skipToByte
  have hmod : ∀ g : Reader → Reader, (modify g : Decoder Unit).run r = .ok ((), g r) :=
    fun _ => rfl
  simp only [run_bind, hmod]
  cases h1 : (readBits 16).run ⟨r.bits.drop ((8 - r.pos % 8) % 8), r.pos + (8 - r.pos % 8) % 8⟩ with
  | error e => rfl
  | ok p =>
    obtain ⟨len, r₁⟩ := p
    simp only
    cases h2 : (readBits 16).run r₁ with
    | error e => rfl
    | ok q =>
      obtain ⟨nlen, r₂⟩ := q
      simp only
      split <;> rfl

theorem readBytes_short : ∀ (n : Nat) (out : Array UInt8) (bits : List Bool) (pos : Nat),
    bits.length < 8 * n → ∃ e, (readBytes out n).run ⟨bits, pos⟩ = .error e
  | 0, _, _, _, h => by omega
  | n + 1, out, bits, pos, h => by
    unfold readBytes
    rw [run_bind]
    by_cases hb : 8 ≤ bits.length
    · rw [readBits_run 8 bits pos hb]
      exact readBytes_short n _ _ _ (by simp; omega)
    · obtain ⟨e, he⟩ := readBits_short 8 bits pos (by omega)
      rw [he]; exact ⟨e, rfl⟩

theorem readBits_pos {n v : Nat} {r r' : Reader} (h : (readBits n).run r = .ok (v, r')) :
    r'.pos = r.pos + n := by
  obtain ⟨bits, pos⟩ := r
  by_cases hc : n ≤ bits.length
  · rw [readBits_run n bits pos hc] at h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.2]
  · obtain ⟨e, he⟩ := readBits_short n bits pos (by omega)
    rw [he] at h; cases h

/-! ## The copy -/

theorem WinIs.push {m : MemState} {a : Array UInt8} (h : WinIs m a) (b : UInt8)
    (ha : a.size < 2 ^ 63) : WinIs (m.set_window (w a.size) (w b.toNat)) (a.push b) := by
  intro i hi
  rw [Array.size_push] at hi
  rw [Array.getElem_push]
  by_cases hi' : i = a.size
  · subst hi'; simp [MemState.set_window]
  · have hlt : i < a.size := by omega
    have : w i ≠ w a.size := w_ne (by omega) (by omega) hi'
    simp [MemState.set_window, this, hlt, h i hlt]

theorem stored_loop {m₀ : MemState} {inp : List UInt8} (hi : InputIs m₀ inp) (out : Array UInt8)
    {S len : Nat} (hS : S + len ≤ inp.length) (hcap : out.size + len ≤ 2 ^ 23) :
    ∀ k K fuel (m : MemState), K + k = len → k < fuel → m.input = m₀.input → m.in_len = m₀.in_len →
    WinIs m (out ++ (inp.drop S |>.take K).toArray) →
    ∃ W, stored.__loop_2 (w len) (w S) (w out.size) fuel m (w K) =
        some (.next ({ m with window := W }, w len)) ∧
      WinIs { m with window := W } (out ++ (inp.drop S |>.take len).toArray) := by
  have hsm := hi.small
  intro k
  induction k with
  | zero =>
    intro K fuel m hK hf _ _ hw
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    simp only [Nat.add_zero] at hK; subst hK
    refine ⟨m.window, ?_, hw⟩
    rw [stored.__loop_2.eq_2]; simp
  | succ k ih =>
    intro K fuel m hK hf hin hil hw
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    rw [stored.__loop_2.eq_2]
    have hgo : w K < w len := by
      rw [BitVec.lt_def, w_toNat (by omega), w_toNat (by omega)]; omega
    have hi' : InputIs m inp := hi.of_eq hil hin
    simp only [hgo, ite_true]
    rw [w_add, in_byte_eq hi' (S + K) (by omega), w_add, show (1#64) = w 1 from rfl, w_add]
    have hsz : (out ++ (inp.drop S |>.take K).toArray).size = out.size + K := by
      simp; omega
    have hw' : WinIs (m.set_window (w (out.size + K)) (w inp[S + K].toNat))
        (out ++ (inp.drop S |>.take (K + 1)).toArray) := by
      have e : (out ++ (inp.drop S |>.take (K + 1)).toArray) =
          (out ++ (inp.drop S |>.take K).toArray).push inp[S + K] := by
        rw [List.take_add_one, List.getElem?_drop, List.getElem?_eq_getElem (by omega)]
        simp
      have := hw.push inp[S + K] (by omega)
      rw [hsz] at this
      rwa [e]
    obtain ⟨W, hloop, hW⟩ := ih (K + 1) f (m.set_window (w (out.size + K)) (w inp[S + K].toNat))
      (by omega) (by omega) hin hil hw'
    exact ⟨W, by simp only []; rw [hloop]; rfl, hW⟩

/-! ## `stored` -/

/-- A function that rejects: the specification rejects too, or its output is too big. -/
theorem close_err' {spec : Except Error (Array UInt8 × Reader)} {impl : Option (Word × MemState)}
    {P : MemState → Array UInt8 → Reader → Prop} (m' : MemState) (hi : impl = some (ERR, m'))
    (hs : ∀ o r', spec = .ok (o, r') → 2 ^ 23 < o.size ∧ Full m') :
    (∀ o r', spec = .ok (o, r') →
      (o.size ≤ 2 ^ 23 → ∃ m', impl = some (0#64, m') ∧ P m' o r') ∧
      (2 ^ 23 < o.size → ∃ m', impl = some (ERR, m') ∧ Full m')) ∧
    (∀ e, spec = .error e → ∃ m', impl = some (ERR, m')) :=
  ⟨fun o r' h => ⟨fun ho => absurd (hs o r' h).1 (by omega), fun _ => ⟨m', hi, (hs o r' h).2⟩⟩,
    fun _ _ => ⟨m', hi⟩⟩

theorem stored_spec {m : MemState} {inp : List UInt8} {base : Nat} {r : Reader} {out : Array UInt8}
    {fuel : Nat} (hb8 : base % 8 = 0) (hR : Reading m inp base r) (hO : OutIs m out)
    (hf : 65536 < fuel) :
    (∀ o r', (storedBlock out).run r = .ok (o, r') →
      (o.size ≤ 2 ^ 23 →
        ∃ m', stored m fuel = some (0#64, m') ∧ Reading m' inp base r' ∧ OutIs m' o ∧ Keeps' m m') ∧
      (2 ^ 23 < o.size → ∃ m', stored m fuel = some (ERR, m') ∧ Full m')) ∧
    (∀ e, (storedBlock out).run r = .error e → ∃ m', stored m fuel = some (ERR, m')) := by
  obtain ⟨bits, pos⟩ := r
  have hb : bits = (bitsOf inp).drop (base + pos) := hR.bits
  have hpos : m.bitpos 0#64 = w (base + pos) := hR.pos
  have hle : base + pos ≤ 8 * inp.length := hR.le
  have hsm := hR.input.small
  have hoc := hO.cap
  rw [storedBlock_eq]
  simp only
  -- Skip to the byte boundary.
  have hA : (base + pos + 7) / 8 * 8 = base + (pos + (8 - pos % 8) % 8) := by omega
  have hRa : Reading (atPos m (base + (pos + (8 - pos % 8) % 8))) inp base
      ⟨bits.drop ((8 - pos % 8) % 8), pos + (8 - pos % 8) % 8⟩ := by
    refine ⟨hR.input.of_eq rfl rfl, ?_, by simp [MemState.set_bitpos], ?_⟩
    · show bits.drop _ = (bitsOf inp).drop (base + (pos + (8 - pos % 8) % 8))
      rw [hb, List.drop_drop]; congr 1; omega
    · show base + (pos + (8 - pos % 8) % 8) ≤ _; omega
  unfold stored
  simp only [hpos, w_round8 (base + pos) (by omega), hA]
  cases h1 : (readBits 16).run ⟨bits.drop ((8 - pos % 8) % 8), pos + (8 - pos % 8) % 8⟩ with
  | error e =>
    rw [read_bits_fail hRa (by decide) (show 16 < fuel by omega) h1]
    exact close_err' _ rfl (fun o r' h => absurd h (by simp))
  | ok p =>
    obtain ⟨len, r₁⟩ := p
    obtain ⟨hrb, hR₁⟩ := read_bits_ok hRa (by decide) (show 16 < fuel by omega) h1
    have hlen : len < 2 ^ 16 := readBits_lt h1
    simp only [show (0x10#64) = w 16 from rfl, hrb, ne_ERR (show len < 2 ^ 63 by omega),
      Bool.false_eq_true, ite_false]
    cases h2 : (readBits 16).run r₁ with
    | error e =>
      rw [read_bits_fail hR₁ (by decide) (show 16 < fuel by omega) h2]
      exact close_err' _ rfl (fun o r' h => absurd h (by simp))
    | ok q =>
      obtain ⟨nlen, r₂⟩ := q
      obtain ⟨hrb2, hR₂⟩ := read_bits_ok hR₁ (by decide) (show 16 < fuel by omega) h2
      have hnlen : nlen < 2 ^ 16 := readBits_lt h2
      simp only [hrb2, ne_ERR (show nlen < 2 ^ 63 by omega), Bool.false_eq_true, ite_false]
      rw [show (0xffff#64) = w 65535 from rfl, w_sub (by omega) (by omega)]
      by_cases hn : nlen = 65535 - len
      · have hb1 : (w nlen != w (65535 - len)) = false := by
          simp [bne, w_beq (show nlen < 2 ^ 64 by omega) (show 65535 - len < 2 ^ 64 by omega), hn]
        have hb2 : (nlen != 65535 - len) = false := by simp [hn]
        simp only [hb1, hb2, Bool.false_eq_true, ite_false]
        have hp1 := readBits_pos h1
        have hp2 := readBits_pos h2
        simp only at hp1
        obtain ⟨S, hS⟩ : ∃ S, base + r₂.pos = 8 * S := ⟨(base + r₂.pos) / 8, by omega⟩
        have hil := hR₂.input.len
        have hbp := hR₂.pos
        have hl2 : base + r₂.pos ≤ 8 * inp.length := hR₂.le
        have hbits2 : r₂.bits = bitsOf (inp.drop S) := by rw [hR₂.bits, hS, drop_bitsOf]
        simp only [hil, hbp]
        simp only [hS, w_shr3 (8 * S) (by omega), show 8 * S / 8 = S by omega]
        have hnlt : ¬ (w inp.length < w S) := by
          rw [BitVec.lt_def, w_toNat (by omega), w_toNat (by omega)]; omega
        by_cases hshort : inp.length < S + len
        · have hlt2 : w inp.length - w S < w len := by
            rw [w_sub (by omega) (by omega), BitVec.lt_def, w_toNat (by omega), w_toNat (by omega)]
            omega
          simp only [hnlt, hlt2, decide_true, decide_false, Bool.false_or, ite_true]
          obtain ⟨e, he⟩ := readBytes_short len out r₂.bits r₂.pos
            (by rw [hbits2, length_bitsOf, List.length_drop]; omega)
          have he' : (readBytes out len).run r₂ = .error e := he
          rw [he']
          exact close_err' _ rfl (fun o r' h => absurd h (by simp))
        · have hlt2 : ¬ (w inp.length - w S < w len) := by
            rw [w_sub (by omega) (by omega), BitVec.lt_def, w_toNat (by omega), w_toNat (by omega)]
            omega
          simp only [hnlt, hlt2, decide_false, Bool.false_or, Bool.false_eq_true, ite_false]
          have hd : ((inp.drop S).take len).length = len := by simp; omega
          have hsplit : r₂.bits = bitsOf ((inp.drop S).take len) ++ bitsOf (inp.drop (S + len)) := by
            rw [hbits2, ← bitsOf_append]
            congr 1
            conv => lhs; rw [← List.take_append_drop len (inp.drop S)]
            rw [List.drop_drop]
          have hrd := readBytes_parses ((inp.drop S).take len) out r₂ _ hsplit
          rw [hd] at hrd
          rw [hrd]
          have hol : (((atPos m (base + (pos + (8 - pos % 8) % 8))).set_bitpos (0#64)
              (w (base + r₁.pos))).set_bitpos (0#64) (w (base + r₂.pos))).out_len 0#64 = w out.size :=
            hO.len
          rw [hS] at hol
          simp only [hol]
          by_cases hcap : out.size + len ≤ 2 ^ 23
          · have hc1 : ¬ (OUT_CAP < w out.size) := by
              rw [show OUT_CAP = w (2 ^ 23) from rfl, BitVec.lt_def, w_toNat (by omega),
                w_toNat (by omega)]
              omega
            have hc2 : ¬ (OUT_CAP - w out.size < w len) := by
              rw [show OUT_CAP = w (2 ^ 23) from rfl, w_sub (by omega) (by omega), BitVec.lt_def,
                w_toNat (by omega), w_toNat (by omega)]
              omega
            simp only [hc1, hc2, decide_false, Bool.false_or, Bool.false_eq_true, ite_false]
            have hR₂' := hR₂
            rw [hS] at hR₂'
            obtain ⟨W, hloop, hW⟩ := stored_loop (S := S) (len := len) hR₂'.input out (by omega) hcap len 0 fuel _
              (by omega) (by omega) rfl rfl
              (by have e : out ++ ((inp.drop S).take 0).toArray = out := by simp
                  rw [e]; exact hO.win)
            rw [show (0#64) = w 0 from rfl] at hloop ⊢
            rw [hloop]
            refine ⟨fun o r' h => ?_, fun e h => absurd h (by simp)⟩
            simp only [Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨h1', h2'⟩ := h
            subst h1'; subst h2'
            refine ⟨fun _ => ?_, fun hbig => absurd hbig (by simp; omega)⟩
            have hlb : (List.flatMap (fun b => lsbBits 8 b.toNat) ((inp.drop S).take len)).length =
                8 * len := by
              have := length_bitsOf ((inp.drop S).take len); rw [hd] at this; exact this
            refine ⟨_, rfl, ⟨hR₂'.input.of_eq rfl rfl, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨rfl, rfl, rfl⟩⟩
            · show bitsOf (inp.drop (S + len)) = (bitsOf inp).drop (base + (r₂.pos + _))
              rw [hlb, show base + (r₂.pos + 8 * len) = 8 * (S + len) by omega, drop_bitsOf]
            · show _ = w (base + (r₂.pos + _))
              rw [hlb, show (8#64) = w 8 from rfl]
              simp only [w_add, w_mul]
              simp [MemState.set_bitpos]; congr 1; omega
            · show base + (r₂.pos + _) ≤ _
              rw [hlb]; omega
            · simp [MemState.set_bitpos, MemState.set_out_len, w_add, hd]
            · simp; omega
            · intro i hi
              have := hW i (by simpa using hi)
              simpa [MemState.set_bitpos, MemState.set_out_len] using this
          · have hc2 : (OUT_CAP - w out.size < w len) := by
              rw [show OUT_CAP = w (2 ^ 23) from rfl, w_sub (by omega) (by omega), BitVec.lt_def,
                w_toNat (by omega), w_toNat (by omega)]
              omega
            simp only [hc2, decide_true, Bool.or_true, ite_true]
            exact close_err' _ rfl (fun o r' h => ⟨by
              simp only [Except.ok.injEq, Prod.mk.injEq] at h
              rw [← h.1]; simp; omega, full_set _⟩)
      · have hb1 : (w nlen != w (65535 - len)) = true := by
          simp [bne, w_beq (show nlen < 2 ^ 64 by omega) (show 65535 - len < 2 ^ 64 by omega), hn]
        have hb2 : (nlen != 65535 - len) = true := by simp [hn]
        simp only [hb1, hb2, ite_true]
        exact close_err' _ rfl (fun o r' h => absurd h (by simp))

end Proofs.ZlibInflate
