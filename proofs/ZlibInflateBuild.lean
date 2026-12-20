/- `build` in examples/zlib_inflate.zs makes the tables that `decode` reads (`TableFor`) from
   the lengths in `lens`, and rejects exactly the lengths that `Deflate.checkedCode` rejects.

   Copyright (c) 2026 Alan Oursland. MIT License, see LICENSE at the repository root. -/
import ZlibInflateHuffman

namespace Proofs.ZlibInflate

open Gen.ZlibInflate Deflate Deflate.Proofs Deflate.Relation

theorem w_ne {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : a ≠ b) : w a ≠ w b :=
  fun e => h (w_inj ha hb e)

theorem beq_w {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : (w a == w b) = decide (a = b) :=
  w_beq ha hb

/-! ## Zeroing the counts -/

theorem build_loop0 (row : Nat) (hrow : row ≤ 32) : ∀ k l fuel (m : MemState), l + k = 16 →
    k < fuel → ∃ H, build.__loop_0 (w row) fuel m (w l) = some (.next ({ m with hcount := H }, w 16)) ∧
      (∀ j, l ≤ j → j < 16 → H (w (row + j)) = 0) ∧
      (∀ i, (∀ j, l ≤ j → j < 16 → i ≠ w (row + j)) → H i = m.hcount i) := by
  intro k
  induction k with
  | zero =>
    intro l fuel m hl hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    simp only [Nat.add_zero] at hl; subst hl
    refine ⟨m.hcount, ?_, fun j h1 h2 => by omega, fun i _ => rfl⟩
    rw [build.__loop_0.eq_2]
    simp
  | succ k ih =>
    intro l fuel m hl hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    rw [build.__loop_0.eq_2]
    have hgo : w l < (0x10#64) := by
      rw [show (0x10#64) = w 16 from rfl, BitVec.lt_def, w_toNat (by omega), w_toNat (by omega)]
      omega
    simp only [hgo, ite_true]
    rw [show (1#64) = w 1 from rfl, w_add, w_add]
    obtain ⟨H, hloop, hz, hu⟩ := ih (l + 1) f (m.set_hcount (w (row + l)) 0#64) (by omega) (by omega)
    refine ⟨H, by rw [hloop]; rfl, fun j h1 h2 => ?_, fun i hi => ?_⟩
    · by_cases hj : j = l
      · subst hj
        rw [hu]
        · simp [MemState.set_hcount]
        · intro j' h1' h2'
          exact w_ne (by omega) (by omega) (by omega)
      · exact hz j (by omega) h2
    · rw [hu i (fun j h1 h2 => hi j (by omega) h2)]
      have : i ≠ w (row + l) := hi l (Nat.le_refl _) (by omega)
      simp [MemState.set_hcount, this]

/-! ## Counting the lengths -/

/-- `lens[base ..]` holds the lengths `ls`. -/
def LensAt (m : MemState) (base : Nat) (ls : List Nat) : Prop :=
  ∀ s (h : s < ls.length), m.lens (w (base + s)) = w ls[s]

theorem w_and15 {x : Nat} (h : x ≤ 15) : w x &&& 15#64 = w x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, w_toNat (by omega), show (15#64).toNat = 2 ^ 4 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem count_take_succ {ls : List Nat} {s : Nat} (h : s < ls.length) (j : Nat) :
    (ls.take (s + 1)).count j = (ls.take s).count j + (if ls[s] = j then 1 else 0) := by
  rw [List.take_add_one, List.getElem?_eq_getElem h, Option.toList_some, List.count_append,
    List.count_singleton]
  simp [beq_iff_eq]

theorem build_loop2 (row base : Nat) (ls : List Nat) (hrow : row ≤ 32) (hbase : base + ls.length ≤ 320)
    (h15 : ∀ l ∈ ls, l ≤ 15) : ∀ k S fuel (m : MemState), S + k = ls.length → k < fuel →
    LensAt m base ls → (∀ j, j < 16 → m.hcount (w (row + j)) = w ((ls.take S).count j)) →
    ∃ H, build.__loop_2 (w base) (w ls.length) (w row) fuel m (w S) =
        some (.next ({ m with hcount := H }, w ls.length)) ∧
      (∀ j, j < 16 → H (w (row + j)) = w (ls.count j)) ∧
      (∀ i, (∀ j, j < 16 → i ≠ w (row + j)) → H i = m.hcount i) := by
  intro k
  induction k with
  | zero =>
    intro S fuel m hS hf _ hc
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    simp only [Nat.add_zero] at hS; subst hS
    refine ⟨m.hcount, ?_, fun j hj => by rw [hc j hj, List.take_length], fun i _ => rfl⟩
    rw [build.__loop_2.eq_2]
    simp
  | succ k ih =>
    intro S fuel m hS hf hl hc
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hSl : S < ls.length := by omega
    have hx := h15 _ (List.getElem_mem hSl)
    rw [build.__loop_2.eq_2]
    have hgo : w S < w ls.length := by
      rw [BitVec.lt_def, w_toNat (by omega), w_toNat (by omega)]; omega
    simp only [hgo, ite_true]
    rw [w_add, hl S hSl, w_and15 hx, w_add, hc _ (by omega), show (1#64) = w 1 from rfl, w_add,
      w_add]
    have hc' : ∀ j, j < 16 →
        (m.set_hcount (w (row + ls[S])) (w ((ls.take S).count ls[S] + 1))).hcount (w (row + j)) =
          w ((ls.take (S + 1)).count j) := by
      intro j hj
      rw [count_take_succ hSl]
      by_cases hj' : ls[S] = j
      · subst hj'; simp [MemState.set_hcount]
      · have : w (row + j) ≠ w (row + ls[S]) := w_ne (by omega) (by omega) (by omega)
        simp [MemState.set_hcount, this, hj', hc j hj]
    obtain ⟨H, hloop, hcnt, hout⟩ := ih (S + 1) f
      (m.set_hcount (w (row + ls[S])) (w ((ls.take S).count ls[S] + 1))) (by omega) (by omega)
      hl hc'
    refine ⟨H, by rw [hloop]; rfl, hcnt, fun i hi => ?_⟩
    rw [hout i hi]
    have : i ≠ w (row + ls[S]) := hi _ (by omega)
    simp [MemState.set_hcount, this]

/-! ## The Kraft sum -/

/-- The code space that lengths 1 to `l - 1` use, in units of 2^-15. -/
def kraftUpTo (ls : List Nat) : Nat → Nat
  | 0 => 0
  | l + 1 => kraftUpTo ls l + (if l = 0 then 0 else ls.count l * 2 ^ (15 - l))

theorem kraftUpTo_cons (x : Nat) (xs : List Nat) : ∀ l,
    kraftUpTo (x :: xs) l = kraftUpTo xs l + (if 0 < x ∧ x < l then 2 ^ (15 - x) else 0)
  | 0 => by simp [kraftUpTo]
  | l + 1 => by
    simp only [kraftUpTo, kraftUpTo_cons x xs l, List.count_cons, beq_iff_eq]
    by_cases hl : l = 0
    · subst hl; simp; omega
    · by_cases hx : x = l
      · subst hx; simp [hl, Nat.pos_of_ne_zero hl, Nat.add_mul]; omega
      · by_cases h2 : 0 < x ∧ x < l
        · have : 0 < x ∧ x < l + 1 := ⟨h2.1, by omega⟩
          simp only [hl, hx, h2, this, ite_false, Nat.add_zero]; omega
        · have : ¬(0 < x ∧ x < l + 1) := by omega
          simp only [hl, hx, h2, this, ite_false, Nat.add_zero]

theorem kraftUpTo_16 : ∀ (ls : List Nat), (∀ l ∈ ls, l ≤ 15) → kraftUpTo ls 16 = kraftSum ls
  | [], _ => by decide
  | x :: xs, h => by
    rw [kraftUpTo_cons, kraftUpTo_16 xs (fun l hl => h l (by simp [hl]))]
    have hx := h x (by simp)
    simp only [kraftSum, List.map_cons, List.sum_cons]
    by_cases h0 : x = 0
    · simp [h0]
    · have : 0 < x ∧ x < 16 := ⟨Nat.pos_of_ne_zero h0, by omega⟩
      simp [h0, this]; omega

theorem kraftUpTo_le (ls : List Nat) : ∀ l, kraftUpTo ls l ≤ 2 ^ 14 * offs ls l
  | 0 => by simp [kraftUpTo, offs_zero]
  | l + 1 => by
    have ih := kraftUpTo_le ls l
    rw [kraftUpTo, offs_succ, blCount]
    by_cases hl : l = 0
    · subst hl; simp [kraftUpTo, offs_zero]
    · simp only [hl, ite_false]
      have : 2 ^ (15 - l) ≤ 2 ^ 14 := Nat.pow_le_pow_right (by decide) (by omega)
      have := Nat.mul_le_mul_left (ls.count l) this
      rw [Nat.mul_add]; omega

theorem w_shl (a s : Nat) (hs : s < 2 ^ 64) : w a <<< w s = w (a * 2 ^ s) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, w_toNat hs]
  simp [Nat.shiftLeft_eq, Nat.mul_mod]

theorem build_loop4 (row : Nat) (ls : List Nat) (m : MemState)
    (hc : ∀ j, 1 ≤ j → j < 16 → m.hcount (w (row + j)) = w (ls.count j)) :
    ∀ k L fuel, L + k = 16 → 1 ≤ L → k < fuel →
    build.__loop_4 (w row) fuel m (w L) (w (kraftUpTo ls L)) (w (offs ls L)) =
      some (.next (m, w 16, w (kraftUpTo ls 16), w (offs ls 16))) := by
  intro k
  induction k with
  | zero =>
    intro L fuel hL _ hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    simp only [Nat.add_zero] at hL; subst hL
    rw [build.__loop_4.eq_2]; simp
  | succ k ih =>
    intro L fuel hL hL1 hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    rw [build.__loop_4.eq_2]
    have hgo : w L < (0x10#64) := by
      rw [show (0x10#64) = w 16 from rfl, BitVec.lt_def, w_toNat (by omega), w_toNat (by omega)]
      omega
    simp only [hgo, ite_true]
    rw [w_add row L, hc L hL1 (by omega), show (15#64) = w 15 from rfl, w_sub (by omega) (by omega),
      w_shl _ _ (by omega)]
    simp only [w_add]
    have e1 : kraftUpTo ls L + ls.count L * 2 ^ (15 - L) = kraftUpTo ls (L + 1) := by
      simp [kraftUpTo, show L ≠ 0 by omega]
    have e2 : offs ls L + ls.count L = offs ls (L + 1) := by
      simp [offs_succ, blCount, show L ≠ 0 by omega]
    rw [e1, e2]
    exact ih (L + 1) f (by omega) (by omega) (by omega)

/-! ## Where each length starts -/

theorem build_loop6 (row : Nat) (ls : List Nat) (hrow : row ≤ 32) (hsize : ls.length ≤ 288) :
    ∀ k L fuel (m : MemState), L + k = 15 → 1 ≤ L → k < fuel →
    (∀ j, 1 ≤ j → j < 16 → m.hcount (w (row + j)) = w (ls.count j)) →
    (∀ j, 1 ≤ j → j ≤ L → m.next (w j) = w (offs ls j)) →
    ∃ N, build.__loop_6 (w row) fuel m (w L) = some (.next ({ m with next := N }, w 15)) ∧
      ∀ j, 1 ≤ j → j ≤ 15 → N (w j) = w (offs ls j) := by
  intro k
  induction k with
  | zero =>
    intro L fuel m hL _ hf _ hn
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    simp only [Nat.add_zero] at hL; subst hL
    refine ⟨m.next, ?_, hn⟩
    rw [build.__loop_6.eq_2]; simp
  | succ k ih =>
    intro L fuel m hL hL1 hf hc hn
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    rw [build.__loop_6.eq_2]
    have hgo : w L < (15#64) := by
      rw [show (15#64) = w 15 from rfl, BitVec.lt_def, w_toNat (by omega), w_toNat (by omega)]
      omega
    simp only [hgo, ite_true]
    rw [show (1#64) = w 1 from rfl, w_add row L, hc L hL1 (by omega), hn L hL1 (Nat.le_refl _)]
    simp only [w_add]
    have e : offs ls L + ls.count L = offs ls (L + 1) := by
      simp [offs_succ, blCount, show L ≠ 0 by omega]
    rw [e]
    have hn' : ∀ j, 1 ≤ j → j ≤ L + 1 →
        (m.set_next (w (L + 1)) (w (offs ls (L + 1)))).next (w j) = w (offs ls j) := by
      intro j h1 h2
      by_cases hj : j = L + 1
      · subst hj; simp [MemState.set_next]
      · have : w j ≠ w (L + 1) := w_ne (by omega) (by omega) hj
        simp [MemState.set_next, this, hn j h1 (by omega)]
    obtain ⟨N, hloop, hN⟩ := ih (L + 1) f (m.set_next (w (L + 1)) (w (offs ls (L + 1))))
      (by omega) (by omega) (by omega) hc hn'
    exact ⟨N, by rw [hloop]; rfl, hN⟩

/-! ## Placing the symbols -/

theorem offs_mono (ls : List Nat) {a b : Nat} (h : a ≤ b) : offs ls a ≤ offs ls b := by
  unfold offs
  apply List.countP_mono_left
  intro x _ hx
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hx ⊢
  omega

/-- Two symbols never get the same place in the sorted table. -/
theorem slot_ne {ls : List Nat} {t S l l' : Nat} (hts : t < S) (ht : ls[t]? = some l')
    (hS : ls[S]? = some l) (hl' : l' ≠ 0) (hl : l ≠ 0) :
    offs ls l' + (ls.take t).count l' ≠ offs ls l + (ls.take S).count l := by
  rcases Nat.lt_trichotomy l' l with hlt | rfl | hgt
  · have h1 := count_take_lt ht
    have h2 := offs_mono ls (show l' + 1 ≤ l by omega)
    rw [offs_succ, blCount, if_neg hl'] at h2
    omega
  · have := count_take_lt_take hts ht; omega
  · have h1 := count_take_lt hS
    have h2 := offs_mono ls (show l + 1 ≤ l' by omega)
    rw [offs_succ, blCount, if_neg hl] at h2
    omega

theorem build_loop8 (c base : Nat) (ls : List Nat) (hc3 : c < 3) (hbase : base + ls.length ≤ 320)
    (hsize : ls.length ≤ 288) (h15 : ∀ l ∈ ls, l ≤ 15) :
    ∀ k S fuel (m : MemState), S + k = ls.length → k < fuel → LensAt m base ls →
    (∀ l, 1 ≤ l → l ≤ 15 → m.next (w l) = w (offs ls l + (ls.take S).count l)) →
    (∀ t l, t < S → ls[t]? = some l → l ≠ 0 →
      m.hsym (w (288 * c + (offs ls l + (ls.take t).count l))) = w t) →
    ∃ N Y, build.__loop_8 (w c) (w base) (w ls.length) fuel m (w S) =
        some (.next ({ m with next := N, hsym := Y }, w ls.length)) ∧
      (∀ t l, ls[t]? = some l → l ≠ 0 → Y (w (288 * c + (offs ls l + (ls.take t).count l))) = w t) ∧
      (∀ i, (∀ j, j < 288 → i ≠ w (288 * c + j)) → Y i = m.hsym i) := by
  intro k
  induction k with
  | zero =>
    intro S fuel m hS hf _ _ hy
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    simp only [Nat.add_zero] at hS; subst hS
    refine ⟨m.next, m.hsym, ?_, fun t l ht hl => hy t l
      (List.getElem?_eq_some_iff.mp ht).1 ht hl, fun i _ => rfl⟩
    rw [build.__loop_8.eq_2]; simp
  | succ k ih =>
    intro S fuel m hS hf hl hn hy
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hSl : S < ls.length := by omega
    have hx := h15 _ (List.getElem_mem hSl)
    rw [build.__loop_8.eq_2]
    have hgo : w S < w ls.length := by
      rw [BitVec.lt_def, w_toNat (by omega), w_toNat (by omega)]; omega
    simp only [hgo, ite_true]
    rw [w_add base S, hl S hSl, w_and15 hx]
    by_cases h0 : ls[S] = 0
    · -- A length of zero: no code, nothing to place.
      have hne : ¬ (w ls[S] != 0#64) = true := by rw [h0]; decide
      simp only [hne, ite_false, Bool.false_eq_true]
      rw [show (1#64) = w 1 from rfl, w_add]
      have hn' : ∀ l, 1 ≤ l → l ≤ 15 → m.next (w l) = w (offs ls l + (ls.take (S + 1)).count l) := by
        intro l h1 h2; rw [hn l h1 h2, count_take_succ hSl]; simp [h0, show 0 ≠ l by omega]
      have hy' : ∀ t l, t < S + 1 → ls[t]? = some l → l ≠ 0 →
          m.hsym (w (288 * c + (offs ls l + (ls.take t).count l))) = w t := by
        intro t l ht htl hl0
        by_cases hts : t = S
        · subst hts; rw [List.getElem?_eq_getElem hSl, h0] at htl; cases htl; exact absurd rfl hl0
        · exact hy t l (by omega) htl hl0
      obtain ⟨N, Y, hloop, hY, hout⟩ := ih (S + 1) f m (by omega) (by omega) hl hn' hy'
      exact ⟨N, Y, hloop, hY, hout⟩
    · -- Length l: the symbol goes at the next free place for l.
      have hS' : ls[S]? = some ls[S] := List.getElem?_eq_getElem hSl
      have hne : (w ls[S] != 0#64) = true := by
        rw [show (0#64) = w 0 from rfl]
        simp [bne, w_beq (show ls[S] < 2 ^ 64 by omega) (show 0 < 2 ^ 64 by omega), h0]
      simp only [hne, ite_true]
      have hl1 : 1 ≤ ls[S] := by omega
      rw [hn ls[S] hl1 hx]
      have hlt := count_take_lt hS'
      have hoc := offs_add_count_le ls h0
      have hk : ¬ ((0x120#64) ≤ w (offs ls ls[S] + (ls.take S).count ls[S])) := by
        rw [show (0x120#64) = w 288 from rfl, BitVec.le_def, w_toNat (by omega), w_toNat (by omega)]
        omega
      simp only [hk, ite_False_eq_True]
      rw [show (0x120#64) = w 288 from rfl, w_mul, w_add, show c * 288 = 288 * c by omega,
        show (1#64) = w 1 from rfl, w_add, w_add S]
      let m₁ := (m.set_hsym (w (288 * c + (offs ls ls[S] + (ls.take S).count ls[S]))) (w S)).set_next
        (w ls[S]) (w (offs ls ls[S] + (ls.take S).count ls[S] + 1))
      have hn' : ∀ l, 1 ≤ l → l ≤ 15 → m₁.next (w l) = w (offs ls l + (ls.take (S + 1)).count l) := by
        intro l h1 h2
        rw [count_take_succ hSl]
        by_cases hj : ls[S] = l
        · subst hj; simp [m₁, MemState.set_next, Nat.add_assoc]
        · have : w l ≠ w ls[S] := w_ne (by omega) (by omega) (Ne.symm hj)
          simp [m₁, MemState.set_next, this, hj, hn l h1 h2]
      have hy' : ∀ t l, t < S + 1 → ls[t]? = some l → l ≠ 0 →
          m₁.hsym (w (288 * c + (offs ls l + (ls.take t).count l))) = w t := by
        intro t l ht htl hl0
        by_cases hts : t = S
        · subst hts; rw [hS'] at htl; cases htl
          simp [m₁, MemState.set_next, MemState.set_hsym]
        · have hne' := slot_ne (show t < S by omega) htl hS' hl0 h0
          have hoc' := offs_add_count_le ls hl0
          have hlt' := count_take_lt htl
          have : w (288 * c + (offs ls l + (ls.take t).count l)) ≠
              w (288 * c + (offs ls ls[S] + (ls.take S).count ls[S])) :=
            w_ne (by omega) (by omega) (by omega)
          simp [m₁, MemState.set_next, MemState.set_hsym, this, hy t l (by omega) htl hl0]
      obtain ⟨N, Y, hloop, hY, hout⟩ := ih (S + 1) f m₁ (by omega) (by omega) hl hn' hy'
      refine ⟨N, Y, by rw [hloop]; rfl, hY, fun i hi => ?_⟩
      rw [hout i hi]
      have : i ≠ w (288 * c + (offs ls ls[S] + (ls.take S).count ls[S])) := hi _ (by omega)
      simp [m₁, MemState.set_next, MemState.set_hsym, this]

end Proofs.ZlibInflate
