/- `fixed` in examples/zlib_inflate.zs makes the tables of the fixed codes
   (RFC 1951 §3.2.6), as `build` makes them from `Deflate.fixedLiteralLengths` and
   `Deflate.fixedDistanceLengths`.

   Copyright (c) 2026 Alan Oursland. MIT License, see LICENSE at the repository root. -/
import ZlibInflateStored

namespace Proofs.ZlibInflate

open Gen.ZlibInflate Deflate Deflate.Proofs Deflate.Relation

/-- The module's input, bit position and output are as in `m`: what making a table leaves
    alone. -/
structure KeepsIO (m m' : MemState) : Prop where
  input : m'.input = m.input
  in_len : m'.in_len = m.in_len
  bitpos : m'.bitpos = m.bitpos
  window : m'.window = m.window
  out_len : m'.out_len = m.out_len
  out_start : m'.out_start = m.out_start

theorem KeepsIO.trans {a b c : MemState} (h1 : KeepsIO a b) (h2 : KeepsIO b c) : KeepsIO a c :=
  ⟨h2.input.trans h1.input, h2.in_len.trans h1.in_len, h2.bitpos.trans h1.bitpos,
    h2.window.trans h1.window, h2.out_len.trans h1.out_len, h2.out_start.trans h1.out_start⟩

theorem Reading.of_io {m m' : MemState} {inp : List UInt8} {base : Nat} {r : Reader}
    (h : Reading m inp base r) (k : KeepsIO m m') : Reading m' inp base r :=
  ⟨h.input.of_eq k.in_len k.input, h.bits, k.bitpos ▸ h.pos, h.le⟩

theorem OutIs.of_io {m m' : MemState} {out : Array UInt8} (h : OutIs m out) (k : KeepsIO m m') :
    OutIs m' out :=
  h.of_eq k.out_len k.window

/-! ## The fixed lengths -/

/-- The length that `fixed` gives literal/length symbol `s`. -/
def fixedLen (s : Nat) : Nat :=
  if 256 ≤ s ∧ s < 280 then 7 else if 144 ≤ s ∧ s < 256 then 9 else 8

theorem fixedLen_eq : ∀ s : Fin 288, fixedLen s.val = fixedLiteralLengths.getD s.val 0 := by
  decide +kernel

theorem fixedLiteralLengths_length : fixedLiteralLengths.length = 288 := by
  unfold fixedLiteralLengths; simp only [List.length_append, List.length_replicate]

theorem fixedDistanceLengths_length : fixedDistanceLengths.length = 32 := by decide

set_option maxRecDepth 100000 in
theorem usable_fixedLit : Usable fixedLiteralLengths :=
  ⟨by decide +kernel, by decide +kernel, by rw [fixedLiteralLengths_length]; decide⟩

theorem usable_fixedDist : Usable fixedDistanceLengths :=
  ⟨by decide, by decide +kernel, by decide⟩

set_option maxRecDepth 100000 in
theorem allowed_fixedLit :
    kraftSum fixedLiteralLengths ≤ 2 ^ 15 ∧ allowedLengths .literalLength fixedLiteralLengths = true := by
  decide +kernel

theorem allowed_fixedDist :
    kraftSum fixedDistanceLengths ≤ 2 ^ 15 ∧ allowedLengths .distance fixedDistanceLengths = true := by
  decide +kernel

/-! ## The loops -/

theorem fixed_loop0 : ∀ k K fuel (m : MemState), K + k = 288 → k < fuel →
    (∀ s, s < K → m.lens (w s) = w (fixedLen s)) →
    ∃ L, fixed.__loop_0 fuel m (w K) = some (.next ({ m with lens := L }, w 288)) ∧
      ∀ s, s < 288 → L (w s) = w (fixedLen s) := by
  intro k
  induction k with
  | zero =>
    intro K fuel m hK hf hl
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    simp only [Nat.add_zero] at hK; subst hK
    refine ⟨m.lens, ?_, hl⟩
    rw [fixed.__loop_0.eq_2]; simp
  | succ k ih =>
    intro K fuel m hK hf hl
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    rw [fixed.__loop_0.eq_2]
    have hgo : w K < (0x120#64) := by
      rw [show (0x120#64) = w 288 from rfl, BitVec.lt_def, w_toNat (by omega), w_toNat (by omega)]
      omega
    simp only [hgo, ite_true]
    simp only [show (0x90#64) = w 144 from rfl, show (0x100#64) = w 256 from rfl,
      show (0x118#64) = w 280 from rfl, w_le (show 144 < 2 ^ 64 by omega) (show K < 2 ^ 64 by omega),
      w_le (show 256 < 2 ^ 64 by omega) (show K < 2 ^ 64 by omega),
      w_lt (show K < 2 ^ 64 by omega) (show 256 < 2 ^ 64 by omega),
      w_lt (show K < 2 ^ 64 by omega) (show 280 < 2 ^ 64 by omega), show (1#64) = w 1 from rfl, w_add,
      decide_eq_true_eq]
    have step : ∀ v, v = fixedLen K →
        (∃ L, fixed.__loop_0 f (m.set_lens (w K) (w v)) (w (K + 1)) =
          some (.next ({ m with lens := L }, w 288)) ∧ ∀ s, s < 288 → L (w s) = w (fixedLen s)) := by
      intro v hv
      have hl' : ∀ s, s < K + 1 → (m.set_lens (w K) (w v)).lens (w s) = w (fixedLen s) := by
        intro s hs
        by_cases hsK : s = K
        · subst hsK; simp [MemState.set_lens, hv]
        · have : w s ≠ w K := w_ne (by omega) (by omega) hsK
          simp [MemState.set_lens, this, hl s (by omega)]
      obtain ⟨L, hloop, hL⟩ := ih (K + 1) f _ (by omega) (by omega) hl'
      exact ⟨L, by rw [hloop]; rfl, hL⟩
    by_cases h1 : 144 ≤ K ∧ K < 256 <;> by_cases h2 : 256 ≤ K ∧ K < 280
    · omega
    · simp only [h1.1, h1.2, decide_true, Bool.and_self, ite_true, show ¬ 256 ≤ K by omega,
        decide_false, Bool.false_and, Bool.false_eq_true, ite_false]
      exact step 9 (by simp [fixedLen, h1, h2])
    · simp only [h2.1, h2.2, show ¬ 144 ≤ K ∨ ¬ K < 256 by omega, decide_true, Bool.and_self,
        ite_true, show ¬ K < 256 by omega, decide_false, Bool.and_false, Bool.false_eq_true,
        ite_false]
      exact step 7 (by simp [fixedLen, h2])
    · have e1 : (decide (144 ≤ K) && decide (K < 256)) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
      have e2 : (decide (256 ≤ K) && decide (K < 280)) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
      simp only [e1, e2, Bool.false_eq_true, ite_false]
      exact step 8 (by simp [fixedLen, h1, h2])

theorem fixed_loop3 : ∀ k K fuel (m : MemState), K + k = 32 → k < fuel →
    (∀ s, s < K → m.lens (w s) = w 5) →
    ∃ L, fixed.__loop_3 fuel m (w K) = some (.next ({ m with lens := L }, w 32)) ∧
      (∀ s, s < 32 → L (w s) = w 5) ∧ (∀ i, (∀ s, s < 32 → i ≠ w s) → L i = m.lens i) := by
  intro k
  induction k with
  | zero =>
    intro K fuel m hK hf hl
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    simp only [Nat.add_zero] at hK; subst hK
    refine ⟨m.lens, ?_, hl, fun _ _ => rfl⟩
    rw [fixed.__loop_3.eq_2]; simp
  | succ k ih =>
    intro K fuel m hK hf hl
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    rw [fixed.__loop_3.eq_2]
    have hgo : w K < (0x20#64) := by
      rw [show (0x20#64) = w 32 from rfl, BitVec.lt_def, w_toNat (by omega), w_toNat (by omega)]
      omega
    simp only [hgo, ite_true, show (1#64) = w 1 from rfl, w_add, show (5#64) = w 5 from rfl]
    have hl' : ∀ s, s < K + 1 → (m.set_lens (w K) (w 5)).lens (w s) = w 5 := by
      intro s hs
      by_cases hsK : s = K
      · subst hsK; simp [MemState.set_lens]
      · have : w s ≠ w K := w_ne (by omega) (by omega) hsK
        simp [MemState.set_lens, this, hl s (by omega)]
    obtain ⟨L, hloop, hL, hu⟩ := ih (K + 1) f _ (by omega) (by omega) hl'
    refine ⟨L, by rw [hloop]; rfl, hL, fun i hi => ?_⟩
    rw [hu i hi]
    have : i ≠ w K := hi K (by omega)
    simp [MemState.set_lens, this]

/-- A table in row `c` survives a `build` of another row. -/
theorem TableFor.of_frame {m : MemState} {c : Nat} {lens : List Nat} (hT : TableFor m c lens)
    (hc : c < 3) (hsize : lens.length ≤ 288) {H Y : Word → Word} {c' : Nat} (hc' : c' < 3)
    (hne : c ≠ c')
    (hH : ∀ i, (∀ j, j < 16 → i ≠ w (16 * c' + j)) → H i = m.hcount i)
    (hY : ∀ i, (∀ j, j < 288 → i ≠ w (288 * c' + j)) → Y i = m.hsym i) {N : Word → Word} :
    TableFor { m with hcount := H, next := N, hsym := Y } c lens := by
  refine ⟨fun l h1 h2 => ?_, fun t l ht hl => ?_⟩
  · show H _ = _
    rw [hH _ (fun j hj => w_ne (by omega) (by omega) (by
      rcases Nat.lt_or_gt_of_ne hne with h | h <;> omega))]
    exact hT.count l h1 h2
  · show Y _ = _
    have hlt := count_take_lt ht
    have hoc := offs_add_count_le lens hl
    rw [hY _ (fun j hj => w_ne (by omega) (by omega) (by
      rcases Nat.lt_or_gt_of_ne hne with h | h <;> omega))]
    exact hT.sym t l ht hl

theorem fixed_spec (m : MemState) {fuel : Nat} (hf : 300 < fuel) :
    ∃ m', fixed m fuel = some (0#64, m') ∧ TableFor m' 0 fixedLiteralLengths ∧
      TableFor m' 1 fixedDistanceLengths ∧ KeepsIO m m' := by
  have hlit := fixedLiteralLengths_length
  have hdist := fixedDistanceLengths_length
  obtain ⟨L, hl0, hL⟩ := fixed_loop0 288 0 fuel m (by omega) (by omega) (fun s h => absurd h (by omega))
  have hLens : LensAt { m with lens := L } 0 fixedLiteralLengths := by
    intro s h
    show L _ = _
    rw [Nat.zero_add, hL s (by omega), fixedLen_eq ⟨s, by omega⟩, ← List.getElem_eq_getD 0]
  obtain ⟨m2, hb2, hT2⟩ := build_spec (m := { m with lens := L }) (c := 0) (base := 0)
    .literalLength (by decide) (by omega) (by omega) usable_fixedLit.le15 hLens (fuel := fuel)
    (by omega)
  rw [if_pos allowed_fixedLit] at hb2
  obtain ⟨H2, N2, Y2, rfl, hT2', hH2, hY2⟩ := hT2 allowed_fixedLit
  obtain ⟨L3, hl3, hL3, _⟩ := fixed_loop3 32 0 fuel
    ({ m with lens := L, hcount := H2, next := N2, hsym := Y2 } : MemState) (by omega) (by omega)
    (fun s h => absurd h (by omega))
  have hLens3 : LensAt { m with lens := L3, hcount := H2, next := N2, hsym := Y2 } 0
      fixedDistanceLengths := by
    intro s h
    show L3 _ = _
    rw [Nat.zero_add, hL3 s (by omega)]
    simp only [fixedDistanceLengths, List.getElem_replicate]
  obtain ⟨m4, hb4, hT4⟩ := build_spec (m := { m with lens := L3, hcount := H2, next := N2, hsym := Y2 })
    (c := 1) (base := 0) .distance (by decide) (by omega) (by omega) usable_fixedDist.le15 hLens3
    (fuel := fuel) (by omega)
  rw [if_pos allowed_fixedDist] at hb4
  obtain ⟨H4, N4, Y4, rfl, hT4', hH4, hY4⟩ := hT4 allowed_fixedDist
  refine ⟨_, ?_, ?_, hT4', ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  · unfold fixed
    have hl0' : fixed.__loop_0 fuel m 0#64 = some (.next ({ m with lens := L }, w 288)) := hl0
    have hb2' : build { m with lens := L } 0#64 0#64 0x120#64 KIND_LIT fuel =
        some (0#64, { m with lens := L, hcount := H2, next := N2, hsym := Y2 }) := by
      rw [← hb2, hlit]; rfl
    have hl3' : fixed.__loop_3 fuel { m with lens := L, hcount := H2, next := N2, hsym := Y2 } 0#64 =
        some (.next ({ m with lens := L3, hcount := H2, next := N2, hsym := Y2 }, w 32)) := hl3
    have hb4' : build { m with lens := L3, hcount := H2, next := N2, hsym := Y2 } 1#64 0#64 0x20#64
        KIND_DIST fuel = some (0#64, { m with lens := L3, hcount := H4, next := N4, hsym := Y4 }) := by
      rw [← hb4, hdist]; rfl
    simp only [hl0', hb2', hl3', hb4']
  · have h0 : TableFor { m with lens := L3, hcount := H2, next := N2, hsym := Y2 } 0
        fixedLiteralLengths := hT2'.of_eq rfl rfl
    exact h0.of_frame (by decide) (by omega) (c' := 1) (by decide) (by decide) hH4 hY4

end Proofs.ZlibInflate
