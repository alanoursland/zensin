/- `zlib_decompress` in examples/zlib_inflate.zs decompresses a zlib stream as
   `Deflate.Zlib.decompress` does (RFC 1950).

   Copyright (c) 2026 Alan Oursland. MIT License, see LICENSE at the repository root. -/
import ZlibInflateRaw

namespace Proofs.ZlibInflate

open Gen.ZlibInflate Deflate Deflate.Proofs Deflate.Relation Deflate.Zlib

/-! ## Words -/

theorem w_or_add (a b k : Nat) (hb : b < 2 ^ k) (h : a * 2 ^ k + b < 2 ^ 64) :
    w (a * 2 ^ k) ||| w b = w (a * 2 ^ k + b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, w_toNat (by omega), w_toNat (by omega), w_toNat h, ← Nat.shiftLeft_eq,
    Nat.shiftLeft_add_eq_or_of_lt hb]

theorem w_mod (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : w a % w b = w (a % b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_umod, w_toNat ha, w_toNat hb, w_toNat (by have := Nat.mod_le a b; omega)]

/-! ## Adler-32 -/

/-- The window holds `bytes` from `lo` on. -/
def WinAt (m : MemState) (lo : Nat) (bytes : List UInt8) : Prop :=
  ∀ k (h : k < bytes.length), m.window (w (lo + k)) = w bytes[k].toNat

theorem adlerStep_lt (s : Nat × Nat) (b : UInt8) :
    (adlerStep s b).1 < 65521 ∧ (adlerStep s b).2 < 65521 :=
  ⟨Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide)⟩

theorem foldl_adlerStep_lt : ∀ (bytes : List UInt8) (s : Nat × Nat), s.1 < 65521 → s.2 < 65521 →
    (bytes.foldl adlerStep s).1 < 65521 ∧ (bytes.foldl adlerStep s).2 < 65521
  | [], s, h1, h2 => ⟨h1, h2⟩
  | b :: rest, s, _, _ =>
    foldl_adlerStep_lt rest _ (adlerStep_lt s b).1 (adlerStep_lt s b).2

theorem adler_loop {m : MemState} {lo : Nat} {bytes : List UInt8} (hw : WinAt m lo bytes)
    (hsz : lo + bytes.length < 2 ^ 32) :
    ∀ k j fuel (s : Nat × Nat), j + k = bytes.length → k < fuel → s.1 < 65521 → s.2 < 65521 →
    adler.__loop_0 (w (lo + bytes.length)) fuel m (w s.1) (w s.2) (w (lo + j)) =
      some (.next (m, w ((bytes.drop j).foldl adlerStep s).1,
        w ((bytes.drop j).foldl adlerStep s).2, w (lo + bytes.length))) := by
  intro k
  induction k with
  | zero =>
    intro j fuel s hj hf h1 h2
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    simp only [Nat.add_zero] at hj; subst hj
    rw [adler.__loop_0.eq_2]
    have : ¬ (w (lo + bytes.length) < w (lo + bytes.length)) := by
      rw [BitVec.lt_def]; omega
    simp [this]
  | succ k ih =>
    intro j fuel s hj hf h1 h2
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    rw [adler.__loop_0.eq_2]
    have hgo : w (lo + j) < w (lo + bytes.length) := by
      rw [BitVec.lt_def, w_toNat (by omega), w_toNat (by omega)]; omega
    have hb := hw j (by omega)
    have hbl := UInt8.toNat_lt bytes[j]
    simp only [hgo, ite_true, hb, w_and255 hbl, w_add, show (65521#64) = w 65521 from rfl,
      show (1#64) = w 1 from rfl]
    have hm1 : (s.1 + bytes[j].toNat) % 65521 < 65521 := Nat.mod_lt _ (by decide)
    rw [w_mod (s.1 + bytes[j].toNat) 65521 (by omega) (by decide), w_add,
      w_mod (s.2 + (s.1 + bytes[j].toNat) % 65521) 65521 (by omega) (by decide)]
    have := ih (j + 1) f (adlerStep s bytes[j]) (by omega) (by omega) (adlerStep_lt s _).1
      (adlerStep_lt s _).2
    rw [show lo + j + 1 = lo + (j + 1) by omega]
    simp only [adlerStep, adlerModulus] at this ⊢
    rw [this, List.drop_eq_getElem_cons (show j < bytes.length by omega)]
    rfl

theorem adler_spec {m : MemState} {lo : Nat} {bytes : List UInt8} (hw : WinAt m lo bytes)
    (hsz : lo + bytes.length < 2 ^ 32) {fuel : Nat} (hf : bytes.length < fuel) :
    adler m (w lo) (w (lo + bytes.length)) fuel = some (w (adler32 bytes), m) := by
  unfold adler
  have := adler_loop hw hsz bytes.length 0 fuel (1, 0) (by omega) hf (by decide) (by decide)
  simp only [Nat.add_zero, List.drop_zero] at this
  simp only [show (1#64) = w 1 from rfl, show (0#64) = w 0 from rfl, this]
  have hlt := foldl_adlerStep_lt bytes (1, 0) (by decide) (by decide)
  rw [show (0x10#64) = w 16 from rfl, w_shl _ _ (by decide),
    w_or_add _ _ 16 (by omega) (by omega)]
  rfl

/-! ## Big-endian numbers -/

theorem bigEndian_four (a b c d : UInt8) :
    bigEndian [a, b, c, d] = a.toNat * 2 ^ 24 + b.toNat * 2 ^ 16 + c.toNat * 2 ^ 8 + d.toNat := by
  simp [bigEndian]; omega

theorem or_low (x y k : Nat) (hy : y < 2 ^ k) : x * 2 ^ k ||| y = x * 2 ^ k + y := by
  rw [← Nat.shiftLeft_eq, Nat.shiftLeft_add_eq_or_of_lt hy]

theorem or_mul (x y k : Nat) : x * 2 ^ k ||| y * 2 ^ k = (x ||| y) * 2 ^ k := by
  rw [← Nat.shiftLeft_eq, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_eq, Nat.shiftLeft_or_distrib]

theorem nat_or4 (b0 b1 b2 b3 : Nat) (h1 : b1 < 256) (h2 : b2 < 256) (h3 : b3 < 256) :
    b0 * 2 ^ 24 ||| b1 * 2 ^ 16 ||| b2 * 2 ^ 8 ||| b3 =
      b0 * 2 ^ 24 + b1 * 2 ^ 16 + b2 * 2 ^ 8 + b3 := by
  rw [show b0 * 2 ^ 24 = (b0 * 2 ^ 8) * 2 ^ 16 by rw [Nat.mul_assoc], or_mul,
    or_low _ _ 8 h1,
    show (b0 * 2 ^ 8 + b1) * 2 ^ 16 = ((b0 * 2 ^ 8 + b1) * 2 ^ 8) * 2 ^ 8 by
      rw [Nat.mul_assoc], or_mul, or_low _ _ 8 h2, or_low _ _ 8 h3]
  simp only [Nat.add_mul, Nat.mul_assoc, Nat.reducePow, Nat.reduceMul]

theorem w_or (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : w a ||| w b = w (a ||| b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, w_toNat ha, w_toNat hb, w_toNat (Nat.or_lt_two_pow ha hb)]

theorem be32_spec {m : MemState} {inp : List UInt8} (hi : InputIs m inp) {p : Nat}
    (hp : p + 4 ≤ inp.length) :
    be32 m (w p) = some (w (bigEndian ((inp.drop p).take 4)), m) := by
  unfold be32
  simp only [show (1#64) = w 1 from rfl, show (2#64) = w 2 from rfl, show (3#64) = w 3 from rfl,
    w_add, in_byte_eq hi p (by omega), in_byte_eq hi (p + 1) (by omega),
    in_byte_eq hi (p + 2) (by omega), in_byte_eq hi (p + 3) (by omega)]
  have e : (inp.drop p).take 4 = [inp[p], inp[p + 1], inp[p + 2], inp[p + 3]] := by
    apply List.ext_getElem (by simp; omega)
    intro i hi1 hi2
    simp only [List.getElem_take, List.getElem_drop]
    have : i < 4 := by simpa using hi2
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> rfl
  have h0 := UInt8.toNat_lt inp[p]
  have h1 := UInt8.toNat_lt inp[p + 1]
  have h2 := UInt8.toNat_lt inp[p + 2]
  have h3 := UInt8.toNat_lt inp[p + 3]
  rw [e, bigEndian_four, show (0x18#64) = w 24 from rfl, show (0x10#64) = w 16 from rfl,
    show (8#64) = w 8 from rfl, w_shl _ _ (by decide), w_shl _ _ (by decide),
    w_shl _ _ (by decide), w_or _ _ (by omega) (by omega),
    w_or _ _ (Nat.or_lt_two_pow (by omega) (by omega)) (by omega),
    w_or _ _ (Nat.or_lt_two_pow (Nat.or_lt_two_pow (by omega) (by omega)) (by omega)) (by omega),
    nat_or4 _ _ _ _ h1 h2 h3]

/-! ## Bit fields -/

theorem w_and_low (x k : Nat) (hx : x < 2 ^ 64) (hk : k < 64) :
    w x &&& w (2 ^ k - 1) = w (x % 2 ^ k) := by
  have hp : 2 ^ k ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) (by omega)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, w_toNat hx, w_toNat (by omega),
    w_toNat (by have := Nat.mod_le x (2 ^ k); omega), Nat.and_two_pow_sub_one_eq_mod]

theorem w_shr (q k : Nat) (hq : q < 2 ^ 64) (hk : k < 64) : w q >>> w k = w (q / 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight, w_toNat hq, w_toNat (by omega),
    w_toNat (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hq), Nat.shiftRight_eq_div_pow]


/-! ## The zlib stream -/

/-- How the caller gives `zlib_decompress` the preset dictionary it knows: `have_dict` is 1,
    `dict_n` is its length and the window holds it; or `have_dict` isn't 1 and there is none. -/
def DictIs (m : MemState) (dict_n have_dict : Word) : Option (List UInt8) → Prop
  | none => have_dict ≠ 1#64
  | some d => have_dict = 1#64 ∧ dict_n = w d.length ∧ d.length ≤ 2 ^ 23 ∧ WinAt m 0 d

/-- A result that isn't `OK`. -/
def NonOK (V : Option (Word × MemState)) : Prop := ∃ c m', V = some (c, m') ∧ c ≠ OK

/-- `zlib_decompress` agrees with `Deflate.Zlib.decompress`, up to the output cap: what the
    specification accepts with output that fits, the code accepts, leaving that output in the
    window after the `hl` bytes of history that copies may reach into; and it rejects everything
    else. -/
def ZAgr (hl : Nat) (spec : Except Zlib.Error Decompressed)
    (V : Option (Word × MemState)) : Prop :=
  (∀ e, spec = .error e → NonOK V) ∧
  (∀ d, spec = .ok d →
    (hl + d.output.length ≤ 2 ^ 23 → ∃ m' o, V = some (OK, m') ∧ OutIs m' o ∧
      o.toList.drop hl = d.output ∧ hl ≤ o.size ∧ m'.out_start 0#64 = w hl ∧
      m'.consumed 0#64 = w d.consumed) ∧
    (2 ^ 23 < hl + d.output.length → ∃ m', V = some (FULL, m')))

theorem zagr_of_error {hl : Nat} {spec : Except Zlib.Error Decompressed}
    {V : Option (Word × MemState)} (e : Zlib.Error) (hs : spec = .error e) (hV : NonOK V) :
    ZAgr hl spec V :=
  ⟨fun _ _ => hV, fun d h => by rw [hs] at h; cases h⟩

theorem zagr_full {spec : Except Zlib.Error Decompressed}
    {V : Option (Word × MemState)} {m' : MemState} (hV : V = some (FULL, m')) (hl : Nat)
    (hbig : ∀ d, spec = .ok d → 2 ^ 23 < hl + d.output.length) : ZAgr hl spec V :=
  ⟨fun _ _ => ⟨FULL, m', hV, by decide⟩,
    fun d h => ⟨fun hfit => absurd (hbig d h) (by omega), fun _ => ⟨m', hV⟩⟩⟩

/-- How many bytes of history come before the output: the preset dictionary's, when FDICT
    is set, and none otherwise. -/
def historyLength (dict? : Option (List UInt8)) : List UInt8 → Nat
  | _ :: flg :: _ => if flg.toNat / 32 % 2 = 1 then (dict?.getD []).length else 0
  | _ => 0

theorem foldl_be_lt : ∀ (l : List UInt8) (a : Nat),
    l.foldl (fun n b => n * 256 + b.toNat) a < (a + 1) * 256 ^ l.length
  | [], a => by simp
  | b :: l, a => by
    have hb := UInt8.toNat_lt b
    have ih := foldl_be_lt l (a * 256 + b.toNat)
    have h1 : (a * 256 + b.toNat + 1) * 256 ^ l.length ≤ ((a + 1) * 256) * 256 ^ l.length :=
      Nat.mul_le_mul_right _ (by omega)
    simp only [List.foldl_cons, List.length_cons, Nat.pow_succ]
    rw [Nat.mul_comm (256 ^ l.length) 256, ← Nat.mul_assoc]
    omega

theorem bigEndian_take4_lt (l : List UInt8) : bigEndian (l.take 4) < 2 ^ 32 := by
  have h := foldl_be_lt (l.take 4) 0
  have hp : 256 ^ (l.take 4).length ≤ 256 ^ 4 :=
    Nat.pow_le_pow_right (by decide) (List.length_take_le 4 l)
  unfold bigEndian; simp only [Nat.zero_add, Nat.one_mul] at h
  have : (256 : Nat) ^ 4 = 2 ^ 32 := by decide
  omega

theorem adler32_lt (l : List UInt8) : adler32 l < 2 ^ 32 := by
  have := foldl_adlerStep_lt l (1, 0) (by decide) (by decide)
  simp only [adler32]; omega

theorem bad_ne_OK : BAD ≠ OK := by decide

theorem w_bne {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : (w a != w b) = (a != b) := by
  by_cases h : a = b <;> simp [bne, w_beq ha hb, h]

theorem zlib_agr {m : MemState} {inp : List UInt8} {dict? : Option (List UInt8)}
    {dict_n have_dict : Word} (hsmall : inp.length ≤ 2 ^ 20)
    (hbyte : ∀ i (h : i < inp.length), m.input (w i) &&& 255#64 = w inp[i].toNat)
    (hd : DictIs m dict_n have_dict dict?) {fuel : Nat}
    (hf : 8 * inp.length + 2 ^ 24 + 70000 < fuel) :
    ZAgr (historyLength dict? inp) (decompress dict? inp) (zlib_decompress m (w inp.length) dict_n have_dict fuel) := by
  unfold zlib_decompress decompress
  rcases inp with _ | ⟨cmf, _ | ⟨flg, rest⟩⟩
  · have : w 0 < 2#64 := by decide
    simp only [List.length_nil, this, ite_True_eq_True]
    exact zagr_of_error .truncated rfl ⟨_, _, rfl, bad_ne_OK⟩
  · have : w 1 < 2#64 := by decide
    simp only [List.length_singleton, this, ite_True_eq_True]
    exact zagr_of_error .truncated rfl ⟨_, _, rfl, bad_ne_OK⟩
  have hn : (cmf :: flg :: rest).length = rest.length + 2 := rfl
  have hlen : rest.length + 2 ≤ 2 ^ 20 := hsmall
  have h2 : ¬ (w (rest.length + 2) < 2#64) := by
    rw [show (2#64) = w 2 from rfl, BitVec.lt_def, w_toNat (by omega), w_toNat (by omega)]; omega
  simp only [hn, h2, ite_False_eq_True]
  have hc0 : ((((m.set_in_len 0#64 (w (rest.length + 2))).set_full 0#64 0#64).set_out_len 0#64 0#64).set_out_start 0#64 0#64).input 0#64 &&& 255#64 = w cmf.toNat :=
    hbyte 0 (by simp)
  have hf0 : ((((m.set_in_len 0#64 (w (rest.length + 2))).set_full 0#64 0#64).set_out_len 0#64 0#64).set_out_start 0#64 0#64).input 1#64 &&& 255#64 = w flg.toNat :=
    hbyte 1 (by simp)
  have hc := UInt8.toNat_lt cmf
  have hfl := UInt8.toNat_lt flg
  have hI : InputIs ((((m.set_in_len 0#64 (w (rest.length + 2))).set_full 0#64 0#64).set_out_len 0#64 0#64).set_out_start 0#64 0#64) (cmf :: flg :: rest) :=
    ⟨hsmall, by simp [MemState.set_out_start, MemState.set_out_len, MemState.set_full,
      MemState.set_in_len], hbyte⟩
  have hOL : ((((m.set_in_len 0#64 (w (rest.length + 2))).set_full 0#64 0#64).set_out_len 0#64 0#64).set_out_start 0#64 0#64).out_len 0#64 = 0#64 := by simp
  have hOS : ((((m.set_in_len 0#64 (w (rest.length + 2))).set_full 0#64 0#64).set_out_len 0#64 0#64).set_out_start 0#64 0#64).out_start 0#64 = 0#64 := by simp
  have hWin : ((((m.set_in_len 0#64 (w (rest.length + 2))).set_full 0#64 0#64).set_out_len 0#64 0#64).set_out_start 0#64 0#64).window = m.window := rfl
  generalize (((m.set_in_len 0#64 (w (rest.length + 2))).set_full 0#64 0#64).set_out_len 0#64
    0#64).set_out_start 0#64 0#64 = M0 at hc0 hf0 hI hOL hOS hWin ⊢
  simp only [hc0, hf0]
  have hhdr : (w cmf.toNat <<< 8#64 ||| w flg.toNat) % 31#64 =
      w ((cmf.toNat * 256 + flg.toNat) % 31) := by
    rw [show (8#64) = w 8 from rfl, w_shl _ _ (by decide), w_or_add _ _ 8 hfl (by omega),
      show (31#64) = w 31 from rfl, w_mod _ _ (by omega) (by decide)]
  have hcm : w cmf.toNat &&& 15#64 = w (cmf.toNat % 16) := w_and_low _ 4 (by omega) (by decide)
  have hci : w cmf.toNat >>> 4#64 = w (cmf.toNat / 16) := w_shr _ 4 (by omega) (by decide)
  have hfd : w flg.toNat >>> 5#64 &&& 1#64 = w (flg.toNat / 32 % 2) := by
    rw [show (5#64) = w 5 from rfl, w_shr _ 5 (by omega) (by decide),
      show (1#64) = w (2 ^ 1 - 1) from rfl, w_and_low _ 1 (by omega) (by decide)]
  simp only [hhdr, hcm, hci, hfd]
  by_cases h31 : (cmf.toNat * 256 + flg.toNat) % 31 ≠ 0
  · have e1 : (w ((cmf.toNat * 256 + flg.toNat) % 31) != 0#64) = true := by
      rw [show (0#64) = w 0 from rfl, w_bne (by omega) (by omega)]; simpa using h31
    have e2 : ((cmf.toNat * 256 + flg.toNat) % 31 != 0) = true := by simpa using h31
    simp only [e1, e2, ite_true]
    exact zagr_of_error _ rfl ⟨_, _, rfl, bad_ne_OK⟩
  have e1 : (w ((cmf.toNat * 256 + flg.toNat) % 31) != 0#64) = false := by
    rw [show (0#64) = w 0 from rfl, w_bne (by omega) (by omega)]; simpa using h31
  have e2 : ((cmf.toNat * 256 + flg.toNat) % 31 != 0) = false := by simpa using h31
  simp only [e1, e2, Bool.false_eq_true, ite_false]
  by_cases h8 : cmf.toNat % 16 ≠ 8
  · have e1 : (w (cmf.toNat % 16) != 8#64) = true := by
      rw [show (8#64) = w 8 from rfl, w_bne (by omega) (by omega)]; simpa using h8
    have e2 : (cmf.toNat % 16 != 8) = true := by simpa using h8
    simp only [e1, e2, ite_true]
    exact zagr_of_error _ rfl ⟨_, _, rfl, bad_ne_OK⟩
  have e3 : (w (cmf.toNat % 16) != 8#64) = false := by
    rw [show (8#64) = w 8 from rfl, w_bne (by omega) (by omega)]; simpa using h8
  have e4 : (cmf.toNat % 16 != 8) = false := by simpa using h8
  simp only [e3, e4, Bool.false_eq_true, ite_false]
  by_cases h7 : cmf.toNat / 16 > 7
  · have e5 : (7#64 < w (cmf.toNat / 16)) := (w_lt_iff (a := 7) (by omega) (by omega)).mpr h7
    simp only [e5, h7, ite_True_eq_True, ite_true]
    exact zagr_of_error _ rfl ⟨_, _, rfl, bad_ne_OK⟩
  have e5 : ¬ (7#64 < w (cmf.toNat / 16)) := fun h => h7 ((w_lt_iff (a := 7) (by omega) (by omega)).mp h)
  simp only [e5, h7, ite_False_eq_True, ite_false]
  by_cases hfd1 : flg.toNat / 32 % 2 = 1
  · have hb1 : (w (flg.toNat / 32 % 2) == 1#64) = true := by
      rw [show (1#64) = w 1 from rfl, w_beq (by omega) (by omega)]; simp [hfd1]
    have hs1 : (flg.toNat / 32 % 2 == 1) = true := by simp [hfd1]
    simp only [hb1, hs1, ite_true]
    by_cases hsh : rest.length < 4
    · have e6 : w (rest.length + 2) < 6#64 := (w_lt_iff (b := 6) (by omega) (by omega)).mpr (by omega)
      simp only [e6, ite_True_eq_True]
      rw [show presetDictionary dict? true rest = .error .truncated by simp [presetDictionary, hsh]]
      exact zagr_of_error _ rfl ⟨_, _, rfl, bad_ne_OK⟩
    have e6 : ¬ (w (rest.length + 2) < 6#64) := fun h =>
      hsh (by have := (w_lt_iff (b := 6) (by omega) (by omega)).mp h; omega)
    simp only [e6, ite_False_eq_True]
    cases dict? with
    | none =>
      have e7 : (have_dict != 1#64) = true := by simpa [bne, DictIs] using hd
      simp only [e7, ite_true]
      rw [show presetDictionary none true rest = .error .needDictionary by simp [presetDictionary, hsh]]
      exact zagr_of_error _ rfl ⟨_, _, rfl, bad_ne_OK⟩
    | some D =>
      obtain ⟨rfl, rfl, hDl, hW⟩ := hd
      simp only [bne_self_eq_false, Bool.false_eq_true, ite_false]
      have hB : be32 M0 2#64 = some (w (bigEndian (rest.take 4)), M0) :=
        be32_spec hI (p := 2) (by simp only [List.length_cons]; omega)
      have hW0 : WinAt M0 0 D := fun k hk => hWin ▸ hW k hk
      have hA : adler M0 0#64 (w D.length) fuel = some (w (adler32 D), M0) := by
        have := adler_spec hW0 (by omega) (fuel := fuel) (by omega)
        rw [Nat.zero_add] at this; exact this
      simp only [hB, hA]
      rw [w_bne (by have := bigEndian_take4_lt rest; omega) (by have := adler32_lt D; omega)]
      by_cases hdk : bigEndian (rest.take 4) = adler32 D
      · simp only [hdk, bne_self_eq_false, Bool.false_eq_true, ite_false]
        rw [show presetDictionary (some D) true rest = .ok (D, rest.drop 4) by
          simp [presetDictionary, hsh, hdk]]
        dsimp only
        have hIM : InputIs ((M0.set_out_len 0#64 (w D.length)).set_out_start 0#64 (w D.length))
            (cmf :: flg :: rest) := hI.of_eq rfl rfl
        have hOM : OutIs ((M0.set_out_len 0#64 (w D.length)).set_out_start 0#64 (w D.length))
            D.toArray := by
          refine ⟨by simp [MemState.set_out_start, MemState.set_out_len], by simp; omega, ?_⟩
          intro i hi
          show M0.window (w i) = _
          have := hW i (by simpa using hi)
          rw [Nat.zero_add] at this
          rw [hWin, this]; simp
        have hSM : ((M0.set_out_len 0#64 (w D.length)).set_out_start 0#64 (w D.length)).out_start
            0#64 = w D.length := by simp [MemState.set_out_start]
        have hH : historyLength (some D) (cmf :: flg :: rest) = D.length := by
          simp [historyLength, hfd1]
        rw [hH]
        have hR : Reading (((M0.set_out_len 0#64 (w D.length)).set_out_start 0#64 (w D.length)).set_bitpos 0#64 (w (8 * 6))) (cmf :: flg :: rest) (8 * 6)
            ⟨bitsOf (List.drop 4 rest), 0⟩ :=
          ⟨hIM.of_eq rfl rfl, by rw [Nat.add_zero, drop_bitsOf]; rfl, by simp [MemState.set_bitpos],
            by simp only [List.length_cons]; omega⟩
        have hbl : (bitsOf (List.drop 4 rest)).length + 70000 < fuel := by
          rw [length_bitsOf]; simp only [List.length_cons] at hf; (try simp only [List.length_drop]); omega
        obtain ⟨hok, herr⟩ := blocks_spec (base := 8 * 6) (by omega) hR hOM (fuel := fuel) hbl
        rw [show (6#64) * 8#64 = w (8 * 6) from rfl]
        unfold inflateAfter
        cases hb : Deflate.blocks huffman (D).toArray ⟨bitsOf (List.drop 4 rest), 0⟩ with
        | error e =>
          obtain ⟨m', hm'⟩ := herr e hb
          obtain ⟨c, hc, hne⟩ := failure_ne_OK m'
          simp only [hm', beq_self_eq_true, ite_true, hc]
          exact zagr_of_error _ rfl ⟨c, m', rfl, hne⟩
        | ok p =>
          obtain ⟨o, r'⟩ := p
          have hgrow : (D).toArray.size ≤ o.size := blocks_grows _ _ _ o r' (Nat.le_refl _) hb
          simp only [List.size_toArray] at hgrow
          dsimp only
          by_cases hfit : o.size ≤ 2 ^ 23
          · obtain ⟨m', hm', hR', hO', hS'⟩ := (hok o r' hb).1 hfit
            have hpos := hR'.pos
            have hle := hR'.le
            simp only [hm', ne_ERR (show 0 < 2 ^ 63 by omega), Bool.false_eq_true, ite_false, hpos,
              show (7#64) = w 7 from rfl, w_add]
            rw [w_shr3 _ (by omega), show (8 * 6 + r'.pos + 7) / 8 = 6 + (r'.pos + 7) / 8 by omega]
            have hdrop : List.drop ((r'.pos + 7) / 8) (List.drop 4 rest) =
                List.drop (6 + (r'.pos + 7) / 8) (cmf :: flg :: rest) := by rw [← List.drop_drop]; rfl
            have hL : 6 + (r'.pos + 7) / 8 ≤ rest.length + 2 := by
              simp only [List.length_cons] at hle; omega
            have hdl : (List.drop (6 + (r'.pos + 7) / 8) (cmf :: flg :: rest)).length =
                rest.length + 2 - (6 + (r'.pos + 7) / 8) := by simp
            have hnlt : ¬ (w (rest.length + 2) < w (6 + (r'.pos + 7) / 8)) := by
              rw [w_lt_iff (by omega) (by omega)]; omega
            have hlt4 : (w (rest.length + 2 - (6 + (r'.pos + 7) / 8)) < w 4) ↔
                (rest.length + 2 - (6 + (r'.pos + 7) / 8) < 4) := w_lt_iff (by omega) (by omega)
            rw [hdrop, hdl, show (4#64) = w 4 from rfl, w_sub (by omega) hL]
            simp only [hnlt, hlt4, decide_false, Bool.false_or]
            by_cases htr : rest.length + 2 - (6 + (r'.pos + 7) / 8) < 4
            · simp only [htr, decide_true, ite_true]
              exact zagr_of_error _ rfl ⟨_, _, rfl, bad_ne_OK⟩
            · simp only [htr, decide_false, Bool.false_eq_true, ite_false]
              have hnc : ¬ (OUT_CAP < m'.out_len 0#64) := by
                rw [hO'.len, show OUT_CAP = w (2 ^ 23) from rfl, w_lt_iff (by omega) (by omega)]; omega
              simp only [hnc, ite_False_eq_True]
              rw [be32_spec hR'.input (p := 6 + (r'.pos + 7) / 8) (by simp only [List.length_cons]; omega)]
              dsimp only
              have hwin : WinAt m' (D).length (o.toList.drop (D).length) := by
                intro k hk
                simp only [List.length_drop, Array.length_toList] at hk
                rw [List.getElem_drop, Array.getElem_toList]
                exact hO'.win _ (by omega)
              have hsz : (D).length + (o.toList.drop (D).length).length = o.size := by
                simp only [List.length_drop, Array.length_toList]; omega
              rw [hS', hSM, hO'.len, ← hsz, adler_spec hwin (by omega) (by omega)]
              dsimp only
              rw [w_bne (by have := bigEndian_take4_lt (List.drop (6 + (r'.pos + 7) / 8) (cmf :: flg :: rest)); omega)
                (by have := adler32_lt (o.toList.drop (D).length); omega)]
              by_cases hck : bigEndian (List.take 4 (List.drop (6 + (r'.pos + 7) / 8) (cmf :: flg :: rest))) =
                  adler32 (o.toList.drop (D).length)
              · simp only [hck, bne_self_eq_false, Bool.false_eq_true, ite_false]
                refine ⟨fun e h => (nomatch h), fun d h => ?_⟩
                cases h
                refine ⟨fun _ => ⟨_, o, rfl, hO'.of_eq rfl rfl, rfl, by omega,
                  ?_, ?_⟩, fun hbig => absurd hbig (by rw [hsz]; omega)⟩
                · show m'.out_start 0#64 = _
                  rw [hS', hSM]
                · simp only [MemState.set_consumed, beq_self_eq_true, ite_true, w_add]
                  congr 1
                  (try simp only [List.length_drop])
                  omega
              · have hne : (bigEndian (List.take 4 (List.drop (6 + (r'.pos + 7) / 8) (cmf :: flg :: rest))) !=
                    adler32 (o.toList.drop (D).length)) = true := by simpa [bne] using hck
                simp only [hne, ite_true]
                exact zagr_of_error _ rfl ⟨_, _, rfl, bad_ne_OK⟩
          · obtain ⟨m', hm', hF⟩ := (hok o r' hb).2 (by omega)
            simp only [hm', beq_self_eq_true, ite_true, failure_full hF]
            refine zagr_full rfl (D).length ?_
            intro d h
            split at h
            · cases h
            · split at h
              · cases h
              · cases h; simp only [List.length_drop, Array.length_toList]; omega
      · have hne : (bigEndian (rest.take 4) != adler32 D) = true := by simpa [bne] using hdk
        simp only [hne, ite_true]
        rw [show presetDictionary (some D) true rest = .error .wrongDictionary by
          simp [presetDictionary, hsh, hdk]]
        exact zagr_of_error _ rfl ⟨_, _, rfl, bad_ne_OK⟩
  · have hb1 : (w (flg.toNat / 32 % 2) == 1#64) = false := by
      rw [show (1#64) = w 1 from rfl, w_beq (by omega) (by omega)]; simp [hfd1]
    have hs1 : (flg.toNat / 32 % 2 == 1) = false := by simp [hfd1]
    simp only [hb1, hs1, Bool.false_eq_true, ite_false]
    rw [show presetDictionary dict? false rest = .ok ([], rest) from rfl]
    dsimp only
    have hIM : InputIs M0 (cmf :: flg :: rest) := hI
    have hOM : OutIs M0 ([] : List UInt8).toArray :=
      ⟨by rw [hOL]; rfl, by simp, fun i h => absurd h (by simp)⟩
    have hSM : M0.out_start 0#64 = w ([] : List UInt8).length := hOS
    have hH : historyLength dict? (cmf :: flg :: rest) = ([] : List UInt8).length := by
      simp [historyLength, hfd1]
    rw [hH]
    have hR : Reading ((M0).set_bitpos 0#64 (w (8 * 2))) (cmf :: flg :: rest) (8 * 2)
        ⟨bitsOf (rest), 0⟩ :=
      ⟨hIM.of_eq rfl rfl, by rw [Nat.add_zero, drop_bitsOf]; rfl, by simp [MemState.set_bitpos],
        by simp only [List.length_cons]; omega⟩
    have hbl : (bitsOf (rest)).length + 70000 < fuel := by
      rw [length_bitsOf]; simp only [List.length_cons] at hf; (try simp only [List.length_drop]); omega
    obtain ⟨hok, herr⟩ := blocks_spec (base := 8 * 2) (by omega) hR hOM (fuel := fuel) hbl
    rw [show (2#64) * 8#64 = w (8 * 2) from rfl]
    unfold inflateAfter
    cases hb : Deflate.blocks huffman (([] : List UInt8)).toArray ⟨bitsOf (rest), 0⟩ with
    | error e =>
      obtain ⟨m', hm'⟩ := herr e hb
      obtain ⟨c, hc, hne⟩ := failure_ne_OK m'
      simp only [hm', beq_self_eq_true, ite_true, hc]
      exact zagr_of_error _ rfl ⟨c, m', rfl, hne⟩
    | ok p =>
      obtain ⟨o, r'⟩ := p
      have hgrow : (([] : List UInt8)).toArray.size ≤ o.size := blocks_grows _ _ _ o r' (Nat.le_refl _) hb
      simp only [List.size_toArray] at hgrow
      dsimp only
      by_cases hfit : o.size ≤ 2 ^ 23
      · obtain ⟨m', hm', hR', hO', hS'⟩ := (hok o r' hb).1 hfit
        have hpos := hR'.pos
        have hle := hR'.le
        simp only [hm', ne_ERR (show 0 < 2 ^ 63 by omega), Bool.false_eq_true, ite_false, hpos,
          show (7#64) = w 7 from rfl, w_add]
        rw [w_shr3 _ (by omega), show (8 * 2 + r'.pos + 7) / 8 = 2 + (r'.pos + 7) / 8 by omega]
        have hdrop : List.drop ((r'.pos + 7) / 8) (rest) =
            List.drop (2 + (r'.pos + 7) / 8) (cmf :: flg :: rest) := by rw [← List.drop_drop]; rfl
        have hL : 2 + (r'.pos + 7) / 8 ≤ rest.length + 2 := by
          simp only [List.length_cons] at hle; omega
        have hdl : (List.drop (2 + (r'.pos + 7) / 8) (cmf :: flg :: rest)).length =
            rest.length + 2 - (2 + (r'.pos + 7) / 8) := by simp
        have hnlt : ¬ (w (rest.length + 2) < w (2 + (r'.pos + 7) / 8)) := by
          rw [w_lt_iff (by omega) (by omega)]; omega
        have hlt4 : (w (rest.length + 2 - (2 + (r'.pos + 7) / 8)) < w 4) ↔
            (rest.length + 2 - (2 + (r'.pos + 7) / 8) < 4) := w_lt_iff (by omega) (by omega)
        rw [hdrop, hdl, show (4#64) = w 4 from rfl, w_sub (by omega) hL]
        simp only [hnlt, hlt4, decide_false, Bool.false_or]
        by_cases htr : rest.length + 2 - (2 + (r'.pos + 7) / 8) < 4
        · simp only [htr, decide_true, ite_true]
          exact zagr_of_error _ rfl ⟨_, _, rfl, bad_ne_OK⟩
        · simp only [htr, decide_false, Bool.false_eq_true, ite_false]
          have hnc : ¬ (OUT_CAP < m'.out_len 0#64) := by
            rw [hO'.len, show OUT_CAP = w (2 ^ 23) from rfl, w_lt_iff (by omega) (by omega)]; omega
          simp only [hnc, ite_False_eq_True]
          rw [be32_spec hR'.input (p := 2 + (r'.pos + 7) / 8) (by simp only [List.length_cons]; omega)]
          dsimp only
          have hwin : WinAt m' (([] : List UInt8)).length (o.toList.drop (([] : List UInt8)).length) := by
            intro k hk
            simp only [List.length_drop, Array.length_toList] at hk
            rw [List.getElem_drop, Array.getElem_toList]
            exact hO'.win _ (by omega)
          have hsz : (([] : List UInt8)).length + (o.toList.drop (([] : List UInt8)).length).length = o.size := by
            simp only [List.length_drop, Array.length_toList]; omega
          rw [hS', hSM, hO'.len, ← hsz, adler_spec hwin (by omega) (by omega)]
          dsimp only
          rw [w_bne (by have := bigEndian_take4_lt (List.drop (2 + (r'.pos + 7) / 8) (cmf :: flg :: rest)); omega)
            (by have := adler32_lt (o.toList.drop (([] : List UInt8)).length); omega)]
          by_cases hck : bigEndian (List.take 4 (List.drop (2 + (r'.pos + 7) / 8) (cmf :: flg :: rest))) =
              adler32 (o.toList.drop (([] : List UInt8)).length)
          · simp only [hck, bne_self_eq_false, Bool.false_eq_true, ite_false]
            refine ⟨fun e h => (nomatch h), fun d h => ?_⟩
            cases h
            refine ⟨fun _ => ⟨_, o, rfl, hO'.of_eq rfl rfl, rfl, by omega,
              ?_, ?_⟩, fun hbig => absurd hbig (by rw [hsz]; omega)⟩
            · show m'.out_start 0#64 = _
              rw [hS', hSM]
            · simp only [MemState.set_consumed, beq_self_eq_true, ite_true, w_add]
              congr 1
              (try simp only [List.length_drop])
              omega
          · have hne : (bigEndian (List.take 4 (List.drop (2 + (r'.pos + 7) / 8) (cmf :: flg :: rest))) !=
                adler32 (o.toList.drop (([] : List UInt8)).length)) = true := by simpa [bne] using hck
            simp only [hne, ite_true]
            exact zagr_of_error _ rfl ⟨_, _, rfl, bad_ne_OK⟩
      · obtain ⟨m', hm', hF⟩ := (hok o r' hb).2 (by omega)
        simp only [hm', beq_self_eq_true, ite_true, failure_full hF]
        refine zagr_full rfl (([] : List UInt8)).length ?_
        intro d h
        split at h
        · cases h
        · split at h
          · cases h
          · cases h; simp only [List.length_drop, Array.length_toList]; omega

/-- What `zlib_decompress` reports as decompressed is what the specification decompresses:
    an `OK` result is always right. The output is the window from `out_start` to `out_len`. -/
theorem zlib_decompress_sound {m m' : MemState} {inp : List UInt8} {dict? : Option (List UInt8)}
    {dict_n have_dict : Word} (hsmall : inp.length ≤ 2 ^ 20)
    (hbyte : ∀ i (h : i < inp.length), m.input (w i) &&& 255#64 = w inp[i].toNat)
    (hd : DictIs m dict_n have_dict dict?) {fuel : Nat}
    (hf : 8 * inp.length + 2 ^ 24 + 70000 < fuel)
    (h : zlib_decompress m (w inp.length) dict_n have_dict fuel = some (OK, m')) :
    ∃ d, decompress dict? inp = .ok d ∧ ∃ o, OutIs m' o ∧
      o.toList.drop (historyLength dict? inp) = d.output ∧ historyLength dict? inp ≤ o.size ∧
      m'.out_start 0#64 = w (historyLength dict? inp) ∧ m'.consumed 0#64 = w d.consumed := by
  obtain ⟨herr, hok⟩ := zlib_agr hsmall hbyte hd hf
  cases hs : decompress dict? inp with
  | error e =>
    obtain ⟨c, m'', hc, hne⟩ := herr e hs
    rw [h] at hc; cases hc; exact absurd rfl hne
  | ok d =>
    obtain ⟨hfit, hbig⟩ := hok d hs
    by_cases hd' : historyLength dict? inp + d.output.length ≤ 2 ^ 23
    · obtain ⟨m'', o, hc, hO, hout, hle, hS, hC⟩ := hfit hd'
      rw [h] at hc; cases hc
      exact ⟨d, rfl, o, hO, hout, hle, hS, hC⟩
    · obtain ⟨m'', hc⟩ := hbig (by omega)
      rw [h] at hc
      simp only [Option.some.injEq, Prod.mk.injEq] at hc
      exact absurd hc.1 (by decide)

/-- What the specification decompresses, `zlib_decompress` decompresses, when the output fits
    in the window after the history: the dictionary if FDICT is set, nothing otherwise. -/
theorem zlib_decompress_complete {m : MemState} {inp : List UInt8} {dict? : Option (List UInt8)}
    {dict_n have_dict : Word} (hsmall : inp.length ≤ 2 ^ 20)
    (hbyte : ∀ i (h : i < inp.length), m.input (w i) &&& 255#64 = w inp[i].toNat)
    (hd : DictIs m dict_n have_dict dict?) {fuel : Nat}
    (hf : 8 * inp.length + 2 ^ 24 + 70000 < fuel) {d : Decompressed}
    (hs : decompress dict? inp = .ok d)
    (hfit : historyLength dict? inp + d.output.length ≤ 2 ^ 23) :
    ∃ m' o, zlib_decompress m (w inp.length) dict_n have_dict fuel = some (OK, m') ∧
      OutIs m' o ∧ o.toList.drop (historyLength dict? inp) = d.output ∧
      historyLength dict? inp ≤ o.size ∧ m'.out_start 0#64 = w (historyLength dict? inp) ∧
      m'.consumed 0#64 = w d.consumed :=
  ((zlib_agr hsmall hbyte hd hf).2 d hs).1 hfit

/-- What the specification rejects, `zlib_decompress` rejects. -/
theorem zlib_decompress_rejects {m : MemState} {inp : List UInt8} {dict? : Option (List UInt8)}
    {dict_n have_dict : Word} (hsmall : inp.length ≤ 2 ^ 20)
    (hbyte : ∀ i (h : i < inp.length), m.input (w i) &&& 255#64 = w inp[i].toNat)
    (hd : DictIs m dict_n have_dict dict?) {fuel : Nat}
    (hf : 8 * inp.length + 2 ^ 24 + 70000 < fuel) {e : Zlib.Error}
    (hs : decompress dict? inp = .error e) :
    ∃ c m', zlib_decompress m (w inp.length) dict_n have_dict fuel = some (c, m') ∧ c ≠ OK :=
  (zlib_agr hsmall hbyte hd hf).1 e hs

/-- `BAD` from `zlib_decompress` means the specification rejects the stream. (`FULL` means
    the output ran out of room; the stream may be valid or not.) -/
theorem zlib_decompress_bad {m m' : MemState} {inp : List UInt8} {dict? : Option (List UInt8)}
    {dict_n have_dict : Word} (hsmall : inp.length ≤ 2 ^ 20)
    (hbyte : ∀ i (h : i < inp.length), m.input (w i) &&& 255#64 = w inp[i].toNat)
    (hd : DictIs m dict_n have_dict dict?) {fuel : Nat}
    (hf : 8 * inp.length + 2 ^ 24 + 70000 < fuel)
    (h : zlib_decompress m (w inp.length) dict_n have_dict fuel = some (BAD, m')) :
    ∃ e, decompress dict? inp = .error e := by
  obtain ⟨-, hok⟩ := zlib_agr hsmall hbyte hd hf
  cases hs : decompress dict? inp with
  | error e => exact ⟨e, rfl⟩
  | ok d =>
    obtain ⟨hfit, hbig⟩ := hok d hs
    by_cases hd' : historyLength dict? inp + d.output.length ≤ 2 ^ 23
    · obtain ⟨m'', o, hc, -⟩ := hfit hd'
      rw [h] at hc
      simp only [Option.some.injEq, Prod.mk.injEq] at hc
      exact absurd hc.1 (by decide)
    · obtain ⟨m'', hc⟩ := hbig (by omega)
      rw [h] at hc
      simp only [Option.some.injEq, Prod.mk.injEq] at hc
      exact absurd hc.1 (by decide)

end Proofs.ZlibInflate
