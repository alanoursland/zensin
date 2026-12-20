/- `dynamic` in examples/zlib_inflate.zs reads a dynamic block's header as
   `Deflate.dynamicCodes` does, and leaves the tables of the two codes it defines
   (RFC 1951 §3.2.7).

   Copyright (c) 2026 Alan Oursland. MIT License, see LICENSE at the repository root. -/
import ZlibInflateFixed

namespace Proofs.ZlibInflate

open Gen.ZlibInflate Deflate Deflate.Proofs Deflate.Relation

/-! ## The specification, unfolded -/

section
variable (sr : SymbolReader) (c : Code)

/-- With nothing owed, the repeated value doesn't matter. -/
theorem codeLengths_value (prev : Option Nat) : ∀ (n v v' : Nat),
    codeLengths sr c prev n v 0 = codeLengths sr c prev n v' 0
  | 0, _, _ => by simp [codeLengths]
  | _ + 1, _, _ => by simp [codeLengths]

/-- What a repeat still owes comes first. -/
theorem codeLengths_owed : ∀ (k n : Nat) (prev : Option Nat) (v : Nat) (r : Reader),
    (codeLengths sr c prev n v (k + 1)).run r =
      if k + 1 ≤ n then
        match (codeLengths sr c (some v) (n - (k + 1)) v 0).run r with
        | .ok (ls, r') => .ok (List.replicate (k + 1) v ++ ls, r')
        | .error e => .error e
      else .error .repeatOverrun
  | k, 0, prev, v, r => by simp [codeLengths]; rfl
  | 0, n + 1, prev, v, r => by
    simp only [codeLengths, run_bind, show 0 + 1 ≤ n + 1 by omega, ite_true,
      show n + 1 - (0 + 1) = n by omega]
    cases (codeLengths sr c (some v) n v 0).run r with
    | error e => rfl
    | ok p => obtain ⟨ls, r'⟩ := p; simp; rfl
  | k + 1, n + 1, prev, v, r => by
    simp only [codeLengths, run_bind]
    rw [codeLengths_owed k n (some v) v r]
    by_cases hk : k + 1 ≤ n
    · simp only [hk, ite_true, show k + 1 + 1 ≤ n + 1 by omega,
        show n + 1 - (k + 1 + 1) = n - (k + 1) by omega]
      cases (codeLengths sr c (some v) (n - (k + 1)) v 0).run r with
      | error e => rfl
      | ok p => obtain ⟨ls, r'⟩ := p; simp [List.replicate_succ]; rfl
    · simp only [hk, ite_false, show ¬ (k + 1 + 1 ≤ n + 1) by omega]

/-- One symbol of the code-length code. -/
theorem codeLengths_step (prev : Option Nat) (n : Nat) (r : Reader) :
    (codeLengths sr c prev (n + 1) 0 0).run r =
      match (sr.read c).run r with
      | .error e => .error e
      | .ok (sym, r₁) =>
        if sym < 16 then
          match (codeLengths sr c (some sym) n 0 0).run r₁ with
          | .ok (ls, r') => .ok (sym :: ls, r')
          | .error e => .error e
        else
          match (repeatOf prev sym).run r₁ with
          | .error e => .error e
          | .ok ((value, count), r₂) =>
            match (codeLengths sr c (some value) n value (count - 1)).run r₂ with
            | .ok (ls, r') => .ok (value :: ls, r')
            | .error e => .error e := by
  simp only [codeLengths, run_bind]
  cases (sr.read c).run r with
  | error e => rfl
  | ok p =>
    obtain ⟨sym, r₁⟩ := p
    simp only
    split
    · simp only [run_bind]
      cases (codeLengths sr c (some sym) n 0 0).run r₁ with
      | error e => rfl
      | ok q => obtain ⟨ls, r'⟩ := q; rfl
    · simp only [run_bind]
      cases (repeatOf prev sym).run r₁ with
      | error e => rfl
      | ok q =>
        obtain ⟨⟨value, count⟩, r₂⟩ := q
        simp only
        cases (codeLengths sr c (some value) n value (count - 1)).run r₂ with
        | error e => rfl
        | ok q' => obtain ⟨ls, r'⟩ := q'; rfl

theorem codeLengths_length : ∀ (n : Nat) (prev : Option Nat) (v owed : Nat) (r : Reader) ls r',
    (codeLengths sr c prev n v owed).run r = .ok (ls, r') → ls.length = n
  | 0, prev, v, 0, r, ls, r', h => by
    simp only [codeLengths, StateT.run_pure, Pure.pure, Except.pure, run_StateT_pure,
      Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.1]; rfl
  | 0, prev, v, k + 1, r, ls, r', h => by
    rw [codeLengths_owed] at h; simp at h
  | n + 1, prev, v, k + 1, r, ls, r', h => by
    simp only [codeLengths, run_bind] at h
    split at h
    · rename_i ls' r₁ h₁
      simp only [StateT.run_pure, Pure.pure, Except.pure, run_StateT_pure, Except.ok.injEq,
        Prod.mk.injEq] at h
      rw [← h.1, List.length_cons, codeLengths_length n _ _ _ r ls' r₁ h₁]
    · cases h
  | n + 1, prev, v, 0, r, ls, r', h => by
    rw [codeLengths_value sr c prev (n + 1) v 0, codeLengths_step] at h
    split at h
    · cases h
    · rename_i sym r₁ _
      split at h
      · split at h
        · rename_i ls' r'' h₁
          simp only [Except.ok.injEq, Prod.mk.injEq] at h
          rw [← h.1, List.length_cons, codeLengths_length n _ _ _ r₁ ls' r'' h₁]
        · cases h
      · split at h
        · cases h
        · split at h
          · rename_i ls' r'' h₁
            simp only [Except.ok.injEq, Prod.mk.injEq] at h
            rw [← h.1, List.length_cons, codeLengths_length n _ _ _ _ ls' r'' h₁]
          · cases h

end

theorem repeatOf_16 (prev : Option Nat) (r : Reader) :
    (repeatOf prev 16).run r =
      match prev with
      | none => .error .repeatWithoutPrevious
      | some p =>
        match (readBits 2).run r with
        | .ok (x, r') => .ok ((p, 3 + x), r')
        | .error e => .error e := by
  cases prev with
  | none => rfl
  | some p =>
    simp only [repeatOf, run_bind]
    cases (readBits 2).run r with
    | error e => rfl
    | ok q => obtain ⟨x, r'⟩ := q; rfl

theorem repeatOf_17 (prev : Option Nat) (r : Reader) :
    (repeatOf prev 17).run r =
      match (readBits 3).run r with
      | .ok (x, r') => .ok ((0, 3 + x), r')
      | .error e => .error e := by
  simp only [repeatOf, run_bind]
  cases (readBits 3).run r with
  | error e => rfl
  | ok q => obtain ⟨x, r'⟩ := q; rfl

theorem repeatOf_18 (prev : Option Nat) (r : Reader) :
    (repeatOf prev 18).run r =
      match (readBits 7).run r with
      | .ok (x, r') => .ok ((0, 11 + x), r')
      | .error e => .error e := by
  simp only [repeatOf, run_bind]
  cases (readBits 7).run r with
  | error e => rfl
  | ok q => obtain ⟨x, r'⟩ := q; rfl

/-! ## The code-length code -/

/-- The module's input and output are as in `m`: what reading a block header leaves alone,
    apart from the bit position. -/
structure SameIO (m m' : MemState) : Prop where
  input : m'.input = m.input
  in_len : m'.in_len = m.in_len
  window : m'.window = m.window
  out_len : m'.out_len = m.out_len

theorem SameIO.refl (m : MemState) : SameIO m m := ⟨rfl, rfl, rfl, rfl⟩

theorem SameIO.trans {a b c : MemState} (h1 : SameIO a b) (h2 : SameIO b c) : SameIO a c :=
  ⟨h2.input.trans h1.input, h2.in_len.trans h1.in_len, h2.window.trans h1.window,
    h2.out_len.trans h1.out_len⟩

theorem getD_set! (A : Array Nat) (j s v : Nat) (hj : j < A.size) :
    (A.set! j v).toList.getD s 0 = if j = s then v else A.toList.getD s 0 := by
  simp [Array.set!, List.getD_eq_getElem?_getD, List.getElem?_set]
  split <;> simp_all

theorem cl_order_eq : ∀ i : Fin 19, cl_order (w i.val) = w (codeLengthOrder.getD i.val 0) := by
  decide

theorem codeLengthOrder_lt : ∀ i : Fin 19, codeLengthOrder.getD i.val 0 < 19 := by decide

theorem dyn_loop3 : ∀ k K fuel (m : MemState), K + k = 19 → k < fuel →
    (∀ s, s < K → m.lens (w s) = w 0) →
    ∃ L, dynamic.__loop_3 fuel m (w K) = some (.next ({ m with lens := L }, w 19)) ∧
      ∀ s, s < 19 → L (w s) = w 0 := by
  intro k
  induction k with
  | zero =>
    intro K fuel m hK hf hl
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    simp only [Nat.add_zero] at hK; subst hK
    refine ⟨m.lens, ?_, hl⟩
    rw [dynamic.__loop_3.eq_2]; simp
  | succ k ih =>
    intro K fuel m hK hf hl
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    rw [dynamic.__loop_3.eq_2]
    have hgo : w K < (0x13#64) := by
      rw [show (0x13#64) = w 19 from rfl, BitVec.lt_def, w_toNat (by omega), w_toNat (by omega)]
      omega
    simp only [hgo, ite_true, show (1#64) = w 1 from rfl, w_add, show (0#64) = w 0 from rfl]
    have hl' : ∀ s, s < K + 1 → (m.set_lens (w K) (w 0)).lens (w s) = w 0 := by
      intro s hs
      by_cases hsK : s = K
      · subst hsK; simp [MemState.set_lens]
      · have : w s ≠ w K := w_ne (by omega) (by omega) hsK
        simp [MemState.set_lens, this, hl s (by omega)]
    obtain ⟨L, hloop, hL⟩ := ih (K + 1) f _ (by omega) (by omega) hl'
    exact ⟨L, by rw [hloop]; rfl, hL⟩

theorem dyn_loop5 {inp : List UInt8} {base : Nat} (hclen : Nat) (hh : hclen ≤ 19) :
    ∀ k i fuel (m : MemState) (A : Array Nat) (r : Reader), i + k = hclen → k + 20 < fuel →
    A.size = 19 → (∀ s, s < 19 → m.lens (w s) = w (A.toList.getD s 0)) →
    Reading m inp base r →
    (∀ A' r', (codeLengthLengths A ((codeLengthOrder.take hclen).drop i)).run r = .ok (A', r') →
      ∃ m', dynamic.__loop_5 (w hclen) fuel m (w i) = some (.next (m', w hclen)) ∧
        A'.size = 19 ∧ (∀ s, s < 19 → m'.lens (w s) = w (A'.toList.getD s 0)) ∧
        Reading m' inp base r' ∧ SameIO m m') ∧
    (∀ e, (codeLengthLengths A ((codeLengthOrder.take hclen).drop i)).run r = .error e →
      ∃ m', dynamic.__loop_5 (w hclen) fuel m (w i) = some (.done (ERR, m'))) := by
  intro k
  induction k with
  | zero =>
    intro i fuel m A r hi hf hA hl hR
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    simp only [Nat.add_zero] at hi; subst hi
    have hd : (codeLengthOrder.take i).drop i = [] := by simp
    rw [hd]
    refine ⟨fun A' r' h => ?_, fun e h => by simp [codeLengthLengths] at h; cases h⟩
    simp only [codeLengthLengths, StateT.run_pure, Pure.pure, Except.pure, run_StateT_pure,
      Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨m, ?_, hA, hl, hR, SameIO.refl m⟩
    rw [dynamic.__loop_5.eq_2]; simp
  | succ k ih =>
    intro i fuel m A r hi hf hA hl hR
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hlen : (codeLengthOrder.take hclen).length = hclen := by
      simp [show codeLengthOrder.length = 19 from rfl]; omega
    have hd : (codeLengthOrder.take hclen).drop i =
        codeLengthOrder.getD i 0 :: (codeLengthOrder.take hclen).drop (i + 1) := by
      rw [List.drop_eq_getElem_cons (by omega)]
      have hi19 : i < codeLengthOrder.length := by
        rw [show codeLengthOrder.length = 19 from rfl]; omega
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi19]
    have hord : codeLengthOrder.getD i 0 < 19 := codeLengthOrder_lt ⟨i, by omega⟩
    rw [hd, dynamic.__loop_5.eq_2]
    have hgo : w i < w hclen := by
      rw [BitVec.lt_def, w_toNat (by omega), w_toNat (by omega)]; omega
    simp only [hgo, ite_true]
    simp only [codeLengthLengths, run_bind]
    cases h3 : (readBits 3).run r with
    | error e =>
      rw [read_bits_fail hR (by decide) (show 3 < f by omega) h3]
      refine ⟨fun A' r' h => by simp at h, fun _ _ => ⟨m, by simp⟩⟩
    | ok p =>
      obtain ⟨v, r₁⟩ := p
      obtain ⟨hrb, hR₁⟩ := read_bits_ok hR (by decide) (show 3 < f by omega) h3
      have hv : v < 2 ^ 3 := readBits_lt h3
      simp only [show (3#64) = w 3 from rfl, hrb, ne_ERR (show v < 2 ^ 63 by omega),
        Bool.false_eq_true, ite_false, cl_order_eq ⟨i, by omega⟩, show (1#64) = w 1 from rfl, w_add]
      have hA' : (A.set! (codeLengthOrder.getD i 0) v).size = 19 := by simp [hA]
      have hl' : ∀ s, s < 19 →
          ((m.set_bitpos 0#64 (w (base + r₁.pos))).set_lens (w (codeLengthOrder.getD i 0)) (w v)).lens
            (w s) = w ((A.set! (codeLengthOrder.getD i 0) v).toList.getD s 0) := by
        intro s hs
        rw [getD_set! A _ s v (by omega)]
        by_cases hj : codeLengthOrder.getD i 0 = s
        · subst hj; simp [MemState.set_lens]
        · have : w s ≠ w (codeLengthOrder.getD i 0) := w_ne (by omega) (by omega) (Ne.symm hj)
          have hs' : s ≠ codeLengthOrder.getD i 0 := Ne.symm hj
          simp only [hj, MemState.set_lens, MemState.set_bitpos,
            beq_w (show s < 2 ^ 64 by omega) (show codeLengthOrder.getD i 0 < 2 ^ 64 by omega),
            hs', decide_false, Bool.false_eq_true, ite_false]
          exact hl s hs
      have hR₁' : Reading ((m.set_bitpos 0#64 (w (base + r₁.pos))).set_lens
          (w (codeLengthOrder.getD i 0)) (w v)) inp base r₁ :=
        ⟨hR₁.input.of_eq rfl rfl, hR₁.bits, hR₁.pos, hR₁.le⟩
      obtain ⟨hok, herr⟩ := ih (i + 1) f _ _ r₁ (by omega) (by omega) hA' hl' hR₁'
      refine ⟨fun A' r' h => ?_, fun e h => ?_⟩
      · obtain ⟨m', hloop, h1, h2, h3, h4⟩ := hok A' r' h
        exact ⟨m', by rw [hloop], h1, h2, h3, ⟨h4.input, h4.in_len, h4.window, h4.out_len⟩⟩
      · obtain ⟨m', hloop⟩ := herr e h
        exact ⟨m', by rw [hloop]⟩

/-! ## The repeat -/

theorem dyn_loop15 (v stop : Nat) (hstop : stop ≤ 316) : ∀ k j fuel (m : MemState), j + k = stop →
    k < fuel →
    ∃ L, dynamic.__loop_9.__loop_15 (w v) (w stop) fuel m (w j) =
        some (.next ({ m with lens := L }, w stop)) ∧
      (∀ t, j ≤ t → t < stop → L (w t) = w v) ∧
      (∀ i, (∀ t, j ≤ t → t < stop → i ≠ w t) → L i = m.lens i) := by
  intro k
  induction k with
  | zero =>
    intro j fuel m hj hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    simp only [Nat.add_zero] at hj; subst hj
    refine ⟨m.lens, ?_, fun t h1 h2 => by omega, fun _ _ => rfl⟩
    rw [dynamic.__loop_9.__loop_15.eq_2]; simp
  | succ k ih =>
    intro j fuel m hj hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    rw [dynamic.__loop_9.__loop_15.eq_2]
    have hgo : w j < w stop := by
      rw [BitVec.lt_def, w_toNat (by omega), w_toNat (by omega)]; omega
    simp only [hgo, ite_true, show (1#64) = w 1 from rfl, w_add]
    obtain ⟨L, hloop, hL, hu⟩ := ih (j + 1) f (m.set_lens (w j) (w v)) (by omega) (by omega)
    refine ⟨L, by rw [hloop]; rfl, fun t h1 h2 => ?_, fun i hi => ?_⟩
    · by_cases ht : t = j
      · subst ht
        rw [hu _ (fun t' h1' h2' => w_ne (by omega) (by omega) (by omega))]
        simp [MemState.set_lens]
      · exact hL t (by omega) h2
    · rw [hu i (fun t h1 h2 => hi t (by omega) h2)]
      have : i ≠ w j := hi j (Nat.le_refl _) (by omega)
      simp [MemState.set_lens, this]

end Proofs.ZlibInflate
