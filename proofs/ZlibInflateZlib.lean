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

end Proofs.ZlibInflate
