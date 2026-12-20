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

/-! ## The whole of `build` -/

theorem filter_len (ls : List Nat) (h15 : ∀ l ∈ ls, l ≤ 15) :
    (ls.filter (· != 0)).length = offs ls 16 := by
  unfold offs
  rw [← List.countP_eq_length_filter]
  apply List.countP_congr
  intro x hx
  have := h15 x hx
  simp; omega

theorem filter_count1 (ls : List Nat) : (ls.filter (· != 0)).count 1 = ls.count 1 := by
  induction ls with
  | nil => rfl
  | cons x xs ih => by_cases hx : x = 0 <;> simp [List.filter_cons, hx, List.count_cons, ih]

theorem filter_one (ls : List Nat) (h15 : ∀ l ∈ ls, l ≤ 15) :
    ls.filter (· != 0) = [1] ↔ offs ls 16 = 1 ∧ ls.count 1 = 1 := by
  rw [← filter_len ls h15, ← filter_count1]
  constructor
  · intro h; rw [h]; simp
  · rintro ⟨h1, h2⟩
    obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp h1
    rw [hx] at h2 ⊢
    simp [List.count_cons] at h2
    simp; omega

theorem filter_nil (ls : List Nat) (h15 : ∀ l ∈ ls, l ≤ 15) :
    ls.filter (· != 0) = [] ↔ offs ls 16 = 0 := by
  rw [← filter_len ls h15, List.length_eq_zero_iff]

/-- The word that names an alphabet in `build`'s `kind`. -/
def kindW : Alphabet → Word
  | .codeLength => KIND_CL
  | .literalLength => KIND_LIT
  | .distance => KIND_DIST

/-- `build` accepts exactly the lengths that `checkedCode` accepts, and then leaves the table
    that `decode` reads in row `c`, changing nothing else but `next`. -/
theorem build_spec {m : MemState} {c base : Nat} {ls : List Nat} (a : Alphabet)
    (hc3 : c < 3) (hbase : base + ls.length ≤ 320) (hsize : ls.length ≤ 288)
    (h15 : ∀ l ∈ ls, l ≤ 15) (hl : LensAt m base ls) {fuel : Nat} (hf : 288 < fuel) :
    ∃ m', build m (w c) (w base) (w ls.length) (kindW a) fuel =
        (if kraftSum ls ≤ 2 ^ 15 ∧ allowedLengths a ls = true then some (0#64, m')
          else some (ERR, m')) ∧
      (kraftSum ls ≤ 2 ^ 15 ∧ allowedLengths a ls = true →
        ∃ H N Y, m' = { m with hcount := H, next := N, hsym := Y } ∧ TableFor m' c ls ∧
          (∀ i, (∀ j, j < 16 → i ≠ w (16 * c + j)) → H i = m.hcount i) ∧
          (∀ i, (∀ j, j < 288 → i ≠ w (288 * c + j)) → Y i = m.hsym i)) := by
  have hrow : w c * 0x10#64 = w (16 * c) := by
    rw [show (0x10#64) = w 16 from rfl, w_mul, Nat.mul_comm]
  have hK : kraftUpTo ls 16 = kraftSum ls := kraftUpTo_16 ls h15
  have hKb := kraftUpTo_le ls 16
  have hU := offs_le ls 16
  obtain ⟨H0, hl0, hz0, hu0⟩ := build_loop0 (16 * c) (by omega) 16 0 fuel m (by omega) (by omega)
  obtain ⟨H2, hl2, hc2, hu2⟩ := build_loop2 (16 * c) base ls (by omega) hbase h15 ls.length 0 fuel
    { m with hcount := H0 } (by omega) (by omega) hl
    (fun j hj => by simp only [List.take_zero, List.count_nil]; rw [hz0 j (by omega) hj]; rfl)
  replace hl2 : build.__loop_2 (w base) (w ls.length) (w (16 * c)) fuel { m with hcount := H0 } (w 0) =
      some (.next ({ m with hcount := H2 }, w ls.length)) := hl2
  let m3 : MemState := ({ m with hcount := H2 } : MemState).set_hcount (w (16 * c)) (w 0)
  have hc3' : ∀ j, 1 ≤ j → j < 16 → m3.hcount (w (16 * c + j)) = w (ls.count j) := by
    intro j h1 h2
    have : w (16 * c + j) ≠ w (16 * c) := w_ne (by omega) (by omega) (by omega)
    simp [m3, MemState.set_hcount, this, hc2 j h2]
  have hl4 := build_loop4 (16 * c) ls m3 hc3' 15 1 fuel (by omega) (Nat.le_refl _) (by omega)
  rw [show kraftUpTo ls 1 = 0 by simp [kraftUpTo], offs_one, hK] at hl4
  replace hl4 : build.__loop_4 (w (16 * c)) fuel
      (({ m with hcount := H2 } : MemState).set_hcount (w (16 * c)) (w 0)) (1#64) (w 0) (w 0) =
      some (.next (m3, w 16, w (kraftSum ls), w (offs ls 16))) := hl4
  -- The rest of the way, once the lengths are accepted.
  let m4 : MemState := (m3.set_next (w 0) (w 0)).set_next (1#64) (w 0)
  obtain ⟨N6, hl6, hN6⟩ := build_loop6 (16 * c) ls (by omega) hsize 14 1 fuel m4 (by omega)
    (Nat.le_refl _) (by omega) hc3' (fun j h1 h2 => by
      obtain rfl : j = 1 := by omega
      simp [m4, MemState.set_next, offs_one])
  let m5 : MemState := { m4 with next := N6 }
  obtain ⟨N8, Y8, hl8, hY8, hu8⟩ := build_loop8 c base ls hc3 hbase hsize h15 ls.length 0 fuel m5
    (by omega) (by omega) hl
    (fun l h1 h2 => by simp [m5, hN6 l h1 h2])
    (fun t l ht => absurd ht (by omega))
  have hcount1 : m3.hcount (w (16 * c) + 1#64) = w (ls.count 1) := by
    rw [show (1#64) = w 1 from rfl, w_add]; exact hc3' 1 (Nat.le_refl _) (by omega)
  replace hl6 : build.__loop_6 (w (16 * c)) fuel ((m3.set_next (w 0) (w 0)).set_next (w 1) (w 0)) (w 1) =
      some (.next (m5, w 15)) := hl6
  replace hl8 : build.__loop_8 (w c) (w base) (w ls.length) fuel m5 (w 0) =
      some (.next ({ m5 with next := N8, hsym := Y8 }, w ls.length)) := hl8
  have hKs : kraftSum ls < 2 ^ 64 := by omega
  have lt1 : (w 32768 < w (kraftSum ls)) = decide (32768 < kraftSum ls) := w_lt (by decide) hKs
  have lt2 : (w (kraftSum ls) < w 32768) = decide (kraftSum ls < 32768) := w_lt hKs (by decide)
  have eq1 : (w (offs ls 16) == w 1) = decide (offs ls 16 = 1) := w_beq (by omega) (by decide)
  have eq0 : (w (offs ls 16) == w 0) = decide (offs ls 16 = 0) := w_beq (by omega) (by decide)
  have eqc : (w (ls.count 1) == w 1) = decide (ls.count 1 = 1) :=
    w_beq (by have := List.count_le_length (a := 1) (l := ls); omega) (by decide)
  unfold build
  simp only [hrow, show (0#64) = w 0 from rfl, hl0, hl2, hl4, hcount1]
  simp only [show (32768#64) = w 32768 from rfl, show (1#64) = w 1 from rfl, lt1, lt2, eq1, eqc, bne,
    eq0, decide_eq_true_eq]
  have f1 := filter_one ls h15
  have f0 := filter_nil ls h15
  have k0 : KIND_CL = w 0 := rfl
  have k1 : KIND_LIT = w 1 := rfl
  have k2 : KIND_DIST = w 2 := rfl
  have k20 : (w 2 = w 0) = False := by decide
  have k21 : (w 2 = w 1) = False := by decide
  have k12 : (w 1 = w 2) = False := by decide
  have k10 : (w 1 = w 0) = False := by decide
  by_cases hacc : kraftSum ls ≤ 2 ^ 15 ∧ allowedLengths a ls = true
  · refine ⟨{ m5 with next := N8, hsym := Y8 }, ?_, fun _ => ?_⟩
    · have hn : ¬ 32768 < kraftSum ls := by omega
      rw [ite_cond_eq_true _ _ (eq_true hacc)]
      simp only [hn, decide_false, Bool.false_eq_true, ite_False_eq_True]
      obtain ⟨_, hal⟩ := hacc
      simp at hl6
      by_cases hk : kraftSum ls < 32768
      · have hne : kraftSum ls ≠ 32768 := by omega
        cases a <;> simp [allowedLengths, f1, f0, hne, hk, kindW, k0, k1, k2, k20, k21, k12, k10] at hal ⊢
        all_goals (rw [ite_cond_eq_false _ _ (eq_false (by omega))]; simp [hl6, hl8])
      · cases a <;> simp [hk, kindW, hl6, hl8, k0, k1, k2, k20, k21, k12, k10]
    · refine ⟨m3.hcount, N8, Y8, rfl, ⟨fun l h1 h2 => hc3' l h1 (by omega), hY8⟩, fun i hi => ?_,
        fun i hi => hu8 i hi⟩
      have : i ≠ w (16 * c) := by simpa using hi 0 (by omega)
      simp [m3, MemState.set_hcount, this, hu2 i hi, hu0 i (fun j _ h2 => hi j h2)]
  · refine ⟨m3, ?_, fun h => absurd h hacc⟩
    rw [ite_cond_eq_false _ _ (eq_false hacc)]
    by_cases hover : 32768 < kraftSum ls
    · simp [hover]
    · have hle : kraftSum ls ≤ 2 ^ 15 := by omega
      have hal : allowedLengths a ls = false := by simpa [hle] using hacc
      have hk : kraftSum ls < 32768 := by
        rcases Nat.lt_or_ge (kraftSum ls) 32768 with h | h
        · exact h
        · simp [allowedLengths, show kraftSum ls = 32768 by omega] at hal
      cases a <;> simp [allowedLengths, f1, f0, show kraftSum ls ≠ 32768 by omega, hk, hover, kindW, k0, k1, k2, k20, k21, k12, k10] at hal ⊢
      all_goals (rw [ite_cond_eq_true _ _ (eq_true (by omega))])

end Proofs.ZlibInflate
