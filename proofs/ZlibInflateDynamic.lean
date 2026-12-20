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
  out_start : m'.out_start = m.out_start

theorem SameIO.refl (m : MemState) : SameIO m m := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem SameIO.trans {a b c : MemState} (h1 : SameIO a b) (h2 : SameIO b c) : SameIO a c :=
  ⟨h2.input.trans h1.input, h2.in_len.trans h1.in_len, h2.window.trans h1.window,
    h2.out_len.trans h1.out_len, h2.out_start.trans h1.out_start⟩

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
        exact ⟨m', by rw [hloop], h1, h2, h3, ⟨h4.input, h4.in_len, h4.window, h4.out_len, h4.out_start⟩⟩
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

/-! ## The code lengths -/

/-- What `dynamic.__loop_9` keeps while it reads the code lengths `P`. -/
structure LoopAt (m : MemState) (inp : List UInt8) (base : Nat) (r : Reader) (cl P : List Nat) :
    Prop where
  read : Reading m inp base r
  table : TableFor m 2 cl
  lens : LensAt m 0 P
  le15 : ∀ l ∈ P, l ≤ 15

/-- What the loop leaves alone. -/
structure Frame (m m' : MemState) : Prop where
  io : SameIO m m'
  hcount : m'.hcount = m.hcount
  hsym : m'.hsym = m.hsym

theorem Frame.refl (m : MemState) : Frame m m := ⟨SameIO.refl m, rfl, rfl⟩

theorem Frame.trans {a b c : MemState} (h1 : Frame a b) (h2 : Frame b c) : Frame a c :=
  ⟨h1.io.trans h2.io, h2.hcount.trans h1.hcount, h2.hsym.trans h1.hsym⟩

theorem cons_replicate (P ls : List Nat) (v k : Nat) :
    P ++ v :: (List.replicate k v ++ ls) = P ++ List.replicate (k + 1) v ++ ls := by
  simp [List.replicate_succ]

theorem dyn_loop9 {inp : List UInt8} {base : Nat} {cl : List Nat} (hu : Usable cl)
    (hcl : cl.length = 19) (total : Nat) (ht : total ≤ 316) :
    ∀ k (P : List Nat) (r : Reader) (m : MemState) (fuel : Nat), P.length + k = total →
    k + 300 < fuel → LoopAt m inp base r cl P →
    (∀ ls r', (codeLengths huffman (Code.ofLens cl) P.getLast? k 0 0).run r = .ok (ls, r') →
      ∃ m', dynamic.__loop_9 (w total) fuel m (w P.length) = some (.next (m', w total)) ∧
        LoopAt m' inp base r' cl (P ++ ls) ∧ Frame m m') ∧
    (∀ e, (codeLengths huffman (Code.ofLens cl) P.getLast? k 0 0).run r = .error e →
      ∃ m', dynamic.__loop_9 (w total) fuel m (w P.length) = some (.done (ERR, m'))) := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
  intro P r m fuel hP hf hL
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
  rw [dynamic.__loop_9.eq_2]
  cases k with
  | zero =>
    have hstop : ¬ (w P.length < w total) := by
      rw [BitVec.lt_def, w_toNat (by omega), w_toNat (by omega)]; omega
    simp only [hstop, ite_False_eq_True, Bool.false_eq_true]
    refine ⟨fun ls r' h => ?_, fun e h => by simp [codeLengths] at h; cases h⟩
    simp only [codeLengths, StateT.run_pure, Pure.pure, Except.pure, run_StateT_pure,
      Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨m, ?_, by simpa using hL, Frame.refl m⟩
    rw [show P.length = total by omega]
  | succ n =>
    have hgo : w P.length < w total := by
      rw [BitVec.lt_def, w_toNat (by omega), w_toNat (by omega)]; omega
    simp only [hgo, ite_true]
    rw [codeLengths_step, show huffman.read = decodeSymbol from rfl]
    cases hs : (decodeSymbol (Code.ofLens cl)).run r with
    | error e =>
      obtain ⟨m', hd⟩ := decode_fail hu hL.table hL.read (fuel := f) (by omega) hs
      simp only [show (2#64) = w 2 from rfl, hd, beq_self_eq_true, ite_true]
      exact ⟨fun ls r' h => by simp at h, fun _ _ => ⟨m', rfl⟩⟩
    | ok p =>
      obtain ⟨sym, r₁⟩ := p
      obtain ⟨hd, hR₁⟩ := decode_ok hu hL.table hL.read (fuel := f) (by omega) hs
      have hsym : sym < 19 := hcl ▸ decodeSymbol_lt hs
      simp only [show (2#64) = w 2 from rfl, hd, ne_ERR (show sym < 2 ^ 63 by omega),
        Bool.false_eq_true, ite_false]
      by_cases h16 : sym < 16
      · have hlt : w sym < 16#64 := by
          rw [show (16#64) = w 16 from rfl, BitVec.lt_def, w_toNat (by omega), w_toNat (by omega)]
          exact h16
        simp only [hlt, ite_True_eq_True, h16, ite_true, show (1#64) = w 1 from rfl, w_add]
        have hlast : (P ++ [sym]).getLast? = some sym := by simp
        have hlen' : (P ++ [sym]).length = P.length + 1 := by simp
        have hL' : LoopAt ((atPos m (base + r₁.pos)).set_lens (w P.length) (w sym)) inp base r₁ cl
            (P ++ [sym]) := by
          refine ⟨⟨hR₁.input.of_eq rfl rfl, hR₁.bits, hR₁.pos, hR₁.le⟩,
            hL.table.of_eq rfl rfl, fun s hs => ?_, fun l hl => ?_⟩
          · rw [hlen'] at hs
            rw [Nat.zero_add]
            by_cases hsP : s < P.length
            · have hne : w s ≠ w P.length := w_ne (by omega) (by omega) (by omega)
              simp only [MemState.set_lens, MemState.set_bitpos,
                beq_w (show s < 2 ^ 64 by omega) (show P.length < 2 ^ 64 by omega),
                show s ≠ P.length by omega, decide_false, Bool.false_eq_true, ite_false,
                List.getElem_append_left hsP]
              have := hL.lens s hsP
              rw [Nat.zero_add] at this
              exact this
            · have hsE : s = P.length := by omega
              subst hsE
              simp [MemState.set_lens]
          · rcases List.mem_append.mp hl with hl | hl
            · exact hL.le15 l hl
            · simp at hl; omega
        obtain ⟨hok, herr⟩ := ih n (by omega) (P ++ [sym]) r₁ _ f (by rw [hlen']; omega)
          (by omega) hL'
        rw [hlast, hlen'] at hok herr
        cases hcl : (codeLengths huffman (Code.ofLens cl) (some sym) n 0 0).run r₁ with
        | error e =>
          obtain ⟨m', hm'⟩ := herr e hcl
          exact ⟨fun ls r' h => by simp at h, fun _ _ => ⟨m', hm'⟩⟩
        | ok q =>
          obtain ⟨ls, r'⟩ := q
          obtain ⟨m', hm', hL'', hF⟩ := hok ls r' hcl
          refine ⟨fun ls' r'' h => ?_, fun e h => by simp at h⟩
          simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          refine ⟨m', hm', by simpa using hL'', ⟨⟨hF.io.input, hF.io.in_len, hF.io.window, hF.io.out_len, hF.io.out_start⟩, hF.hcount, hF.hsym⟩⟩
      · have hnlt : ¬ (w sym < 16#64) := by
          rw [show (16#64) = w 16 from rfl, BitVec.lt_def, w_toNat (by omega), w_toNat (by omega)]
          exact h16
        simp only [hnlt, ite_False_eq_True, h16, ite_false]
        rcases (by omega : sym = 16 ∨ sym = 17 ∨ sym = 18) with rfl | rfl | rfl
        · rw [repeatOf_16]
          simp only [show w 16 = 16#64 from rfl, beq_self_eq_true, ite_true]
          by_cases hp0 : P.length = 0
          · have hPn : P = [] := List.eq_nil_of_length_eq_zero hp0
            subst hPn
            simp only [List.length_nil, show w 0 = 0#64 from rfl, beq_self_eq_true, ite_true,
              List.getLast?_nil]
            exact ⟨fun ls r' h => by simp at h, fun _ _ => ⟨_, rfl⟩⟩
          · have hne0 : (w P.length == 0#64) = false := by
              rw [show (0#64) = w 0 from rfl, w_beq (by omega) (by omega)]; simp [hp0]
            have hlast : P.getLast? = some P[P.length - 1] := by
              rw [List.getLast?_eq_getElem?]; simp
            have hval : (atPos m (base + r₁.pos)).lens (w P.length - 1#64) = w P[P.length - 1] := by
              rw [show (1#64) = w 1 from rfl, w_sub (by omega) (by omega)]
              have := hL.lens (P.length - 1) (by omega)
              rw [Nat.zero_add] at this
              exact this
            simp only [hne0, Bool.false_eq_true, ite_false, hval, hlast]
            cases hx : (readBits 2).run r₁ with
            | error e =>
              rw [read_bits_fail hR₁ (by decide) (show 2 < f by omega) hx]
              simp only [beq_self_eq_true, ite_true]
              exact ⟨fun ls r' h => by simp at h, fun _ _ => ⟨_, rfl⟩⟩
            | ok q =>
              obtain ⟨x, r₂⟩ := q
              obtain ⟨hrb, hR₂⟩ := read_bits_ok hR₁ (by decide) (show 2 < f by omega) hx
              have hx' : x < 2 ^ 2 := readBits_lt hx
              simp only [hrb, ne_ERR (show x < 2 ^ 63 by omega), Bool.false_eq_true, ite_false,
                show (3#64) = w 3 from rfl, w_add]
              have hc3 : 3 ≤ (3 + x) := by omega
              have hc138 : (3 + x) ≤ 138 := by omega
              have hv15 : P[P.length - 1] ≤ 15 := hL.le15 _ (List.getElem_mem _)
              rw [w_sub (a := total) (b := P.length) (by omega) (by omega), show total - P.length = n + 1 by omega]
              by_cases hk : n + 1 < (3 + x)
              · have hlt : w (n + 1) < w ((3 + x)) := by
                  rw [BitVec.lt_def, w_toNat (by omega), w_toNat (by omega)]; exact hk
                simp only [hlt, ite_True_eq_True]
                refine ⟨fun ls r' h => ?_, fun _ _ => ⟨_, rfl⟩⟩
                rw [show (3 + x) - 1 = ((3 + x) - 2) + 1 by omega, codeLengths_owed] at h
                simp [show ¬ ((3 + x) - 2 + 1 ≤ n) by omega] at h
              · have hnlt : ¬ (w (n + 1) < w ((3 + x))) := by
                  rw [BitVec.lt_def, w_toNat (by omega), w_toNat (by omega)]; exact hk
                simp only [hnlt, ite_False_eq_True, w_add]
                obtain ⟨L, hloop, hL1, hL2⟩ := dyn_loop15 P[P.length - 1] (P.length + (3 + x)) (by omega) (3 + x) P.length f ((atPos m (base + r₁.pos)).set_bitpos 0#64 (w (base + r₂.pos)))
                  rfl (by omega)
                rw [hloop]
                have hlast : (P ++ List.replicate (3 + x) P[P.length - 1]).getLast? = some P[P.length - 1] := by
                  rw [List.getLast?_append, List.getLast?_replicate]; simp [show (3 + x) ≠ 0 by omega]
                have hlen' : (P ++ List.replicate (3 + x) P[P.length - 1]).length = P.length + (3 + x) := by simp
                have hL' : LoopAt { ((atPos m (base + r₁.pos)).set_bitpos 0#64 (w (base + r₂.pos))) with lens := L } inp base r₂ cl (P ++ List.replicate (3 + x) P[P.length - 1]) := by
                  refine ⟨⟨hR₂.input.of_eq rfl rfl, hR₂.bits, hR₂.pos, hR₂.le⟩,
                    hL.table.of_eq rfl rfl, fun s hs => ?_, fun l hl => ?_⟩
                  · rw [hlen'] at hs
                    rw [Nat.zero_add]
                    show L (w s) = _
                    by_cases hsP : s < P.length
                    · rw [hL2 (w s) (fun t h1 h2 => w_ne (by omega) (by omega) (by omega)), List.getElem_append_left hsP]
                      have := hL.lens s hsP
                      rw [Nat.zero_add] at this
                      exact this
                    · rw [hL1 s (by omega) (by omega), List.getElem_append_right (by omega)]
                      simp
                  · rcases List.mem_append.mp hl with hl | hl
                    · exact hL.le15 l hl
                    · rw [List.eq_of_mem_replicate hl]; exact hv15
                obtain ⟨hok, herr⟩ := ih (n + 1 - (3 + x)) (by omega) (P ++ List.replicate (3 + x) P[P.length - 1]) r₂ _ f
                  (by rw [hlen']; omega) (by omega) hL'
                rw [hlast, codeLengths_value huffman _ _ _ 0 P[P.length - 1], hlen'] at hok herr
                rw [show (3 + x) - 1 = ((3 + x) - 2) + 1 by omega, codeLengths_owed,
                  show n - ((3 + x) - 2 + 1) = n + 1 - (3 + x) by omega]
                simp only [show (3 + x) - 2 + 1 ≤ n by omega, ite_true]
                cases hcl : (codeLengths huffman (Code.ofLens cl) (some P[P.length - 1]) (n + 1 - (3 + x)) P[P.length - 1] 0).run r₂ with
                | error e =>
                  obtain ⟨m', hm'⟩ := herr e hcl
                  exact ⟨fun ls r' h => by simp at h, fun _ _ => ⟨m', hm'⟩⟩
                | ok q =>
                  obtain ⟨ls, r'⟩ := q
                  obtain ⟨m', hm', hL'', hF⟩ := hok ls r' hcl
                  refine ⟨fun ls' r'' h => ?_, fun e h => by simp at h⟩
                  simp only [Except.ok.injEq, Prod.mk.injEq] at h
                  obtain ⟨rfl, rfl⟩ := h
                  refine ⟨m', hm', ?_, ⟨⟨hF.io.input, hF.io.in_len, hF.io.window, hF.io.out_len, hF.io.out_start⟩, hF.hcount, hF.hsym⟩⟩
                  have : P ++ P[P.length - 1] :: (List.replicate ((3 + x) - 2 + 1) P[P.length - 1] ++ ls) = P ++ List.replicate (3 + x) P[P.length - 1] ++ ls := by
                    rw [cons_replicate, show (3 + x) - 2 + 1 + 1 = (3 + x) by omega]
                  rw [this]; exact hL''
        · rw [repeatOf_17]
          simp only [show w 17 = 17#64 from rfl, beq_self_eq_true, ite_true,
            show (17#64 == 16#64) = false from rfl, Bool.false_eq_true, ite_false]
          cases hx : (readBits 3).run r₁ with
          | error e =>
            rw [read_bits_fail hR₁ (by decide) (show 3 < f by omega) hx]
            simp only [beq_self_eq_true, ite_true]
            exact ⟨fun ls r' h => by simp at h, fun _ _ => ⟨_, rfl⟩⟩
          | ok q =>
            obtain ⟨x, r₂⟩ := q
            obtain ⟨hrb, hR₂⟩ := read_bits_ok hR₁ (by decide) (show 3 < f by omega) hx
            have hx' : x < 2 ^ 3 := readBits_lt hx
            simp only [hrb, ne_ERR (show x < 2 ^ 63 by omega), Bool.false_eq_true, ite_false,
              show (3#64) = w 3 from rfl, w_add, show (0#64) = w 0 from rfl]
            have hc3 : 3 ≤ (3 + x) := by omega
            have hc138 : (3 + x) ≤ 138 := by omega
            have hv15 : 0 ≤ 15 := by omega
            rw [w_sub (a := total) (b := P.length) (by omega) (by omega), show total - P.length = n + 1 by omega]
            by_cases hk : n + 1 < (3 + x)
            · have hlt : w (n + 1) < w ((3 + x)) := by
                rw [BitVec.lt_def, w_toNat (by omega), w_toNat (by omega)]; exact hk
              simp only [hlt, ite_True_eq_True]
              refine ⟨fun ls r' h => ?_, fun _ _ => ⟨_, rfl⟩⟩
              rw [show (3 + x) - 1 = ((3 + x) - 2) + 1 by omega, codeLengths_owed] at h
              simp [show ¬ ((3 + x) - 2 + 1 ≤ n) by omega] at h
            · have hnlt : ¬ (w (n + 1) < w ((3 + x))) := by
                rw [BitVec.lt_def, w_toNat (by omega), w_toNat (by omega)]; exact hk
              simp only [hnlt, ite_False_eq_True, w_add]
              obtain ⟨L, hloop, hL1, hL2⟩ := dyn_loop15 0 (P.length + (3 + x)) (by omega) (3 + x) P.length f ((atPos m (base + r₁.pos)).set_bitpos 0#64 (w (base + r₂.pos)))
                rfl (by omega)
              rw [hloop]
              have hlast : (P ++ List.replicate (3 + x) 0).getLast? = some 0 := by
                rw [List.getLast?_append, List.getLast?_replicate]; simp [show (3 + x) ≠ 0 by omega]
              have hlen' : (P ++ List.replicate (3 + x) 0).length = P.length + (3 + x) := by simp
              have hL' : LoopAt { ((atPos m (base + r₁.pos)).set_bitpos 0#64 (w (base + r₂.pos))) with lens := L } inp base r₂ cl (P ++ List.replicate (3 + x) 0) := by
                refine ⟨⟨hR₂.input.of_eq rfl rfl, hR₂.bits, hR₂.pos, hR₂.le⟩,
                  hL.table.of_eq rfl rfl, fun s hs => ?_, fun l hl => ?_⟩
                · rw [hlen'] at hs
                  rw [Nat.zero_add]
                  show L (w s) = _
                  by_cases hsP : s < P.length
                  · rw [hL2 (w s) (fun t h1 h2 => w_ne (by omega) (by omega) (by omega)), List.getElem_append_left hsP]
                    have := hL.lens s hsP
                    rw [Nat.zero_add] at this
                    exact this
                  · rw [hL1 s (by omega) (by omega), List.getElem_append_right (by omega)]
                    simp
                · rcases List.mem_append.mp hl with hl | hl
                  · exact hL.le15 l hl
                  · rw [List.eq_of_mem_replicate hl]; exact hv15
              obtain ⟨hok, herr⟩ := ih (n + 1 - (3 + x)) (by omega) (P ++ List.replicate (3 + x) 0) r₂ _ f
                (by rw [hlen']; omega) (by omega) hL'
              rw [hlast, codeLengths_value huffman _ _ _ 0 0, hlen'] at hok herr
              rw [show (3 + x) - 1 = ((3 + x) - 2) + 1 by omega, codeLengths_owed,
                show n - ((3 + x) - 2 + 1) = n + 1 - (3 + x) by omega]
              simp only [show (3 + x) - 2 + 1 ≤ n by omega, ite_true]
              cases hcl : (codeLengths huffman (Code.ofLens cl) (some 0) (n + 1 - (3 + x)) 0 0).run r₂ with
              | error e =>
                obtain ⟨m', hm'⟩ := herr e hcl
                exact ⟨fun ls r' h => by simp at h, fun _ _ => ⟨m', hm'⟩⟩
              | ok q =>
                obtain ⟨ls, r'⟩ := q
                obtain ⟨m', hm', hL'', hF⟩ := hok ls r' hcl
                refine ⟨fun ls' r'' h => ?_, fun e h => by simp at h⟩
                simp only [Except.ok.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl⟩ := h
                refine ⟨m', hm', ?_, ⟨⟨hF.io.input, hF.io.in_len, hF.io.window, hF.io.out_len, hF.io.out_start⟩, hF.hcount, hF.hsym⟩⟩
                have : P ++ 0 :: (List.replicate ((3 + x) - 2 + 1) 0 ++ ls) = P ++ List.replicate (3 + x) 0 ++ ls := by
                  rw [cons_replicate, show (3 + x) - 2 + 1 + 1 = (3 + x) by omega]
                rw [this]; exact hL''
        · rw [repeatOf_18]
          simp only [show w 18 = 18#64 from rfl, Bool.false_eq_true, ite_false,
            show (18#64 == 16#64) = false from rfl, show (18#64 == 17#64) = false from rfl]
          cases hx : (readBits 7).run r₁ with
          | error e =>
            rw [read_bits_fail hR₁ (by decide) (show 7 < f by omega) hx]
            simp only [beq_self_eq_true, ite_true]
            exact ⟨fun ls r' h => by simp at h, fun _ _ => ⟨_, rfl⟩⟩
          | ok q =>
            obtain ⟨x, r₂⟩ := q
            obtain ⟨hrb, hR₂⟩ := read_bits_ok hR₁ (by decide) (show 7 < f by omega) hx
            have hx' : x < 2 ^ 7 := readBits_lt hx
            simp only [hrb, ne_ERR (show x < 2 ^ 63 by omega), Bool.false_eq_true, ite_false,
              show (11#64) = w 11 from rfl, w_add, show (0#64) = w 0 from rfl]
            have hc3 : 3 ≤ (11 + x) := by omega
            have hc138 : (11 + x) ≤ 138 := by omega
            have hv15 : 0 ≤ 15 := by omega
            rw [w_sub (a := total) (b := P.length) (by omega) (by omega), show total - P.length = n + 1 by omega]
            by_cases hk : n + 1 < (11 + x)
            · have hlt : w (n + 1) < w ((11 + x)) := by
                rw [BitVec.lt_def, w_toNat (by omega), w_toNat (by omega)]; exact hk
              simp only [hlt, ite_True_eq_True]
              refine ⟨fun ls r' h => ?_, fun _ _ => ⟨_, rfl⟩⟩
              rw [show (11 + x) - 1 = ((11 + x) - 2) + 1 by omega, codeLengths_owed] at h
              simp [show ¬ ((11 + x) - 2 + 1 ≤ n) by omega] at h
            · have hnlt : ¬ (w (n + 1) < w ((11 + x))) := by
                rw [BitVec.lt_def, w_toNat (by omega), w_toNat (by omega)]; exact hk
              simp only [hnlt, ite_False_eq_True, w_add]
              obtain ⟨L, hloop, hL1, hL2⟩ := dyn_loop15 0 (P.length + (11 + x)) (by omega) (11 + x) P.length f ((atPos m (base + r₁.pos)).set_bitpos 0#64 (w (base + r₂.pos)))
                rfl (by omega)
              rw [hloop]
              have hlast : (P ++ List.replicate (11 + x) 0).getLast? = some 0 := by
                rw [List.getLast?_append, List.getLast?_replicate]; simp [show (11 + x) ≠ 0 by omega]
              have hlen' : (P ++ List.replicate (11 + x) 0).length = P.length + (11 + x) := by simp
              have hL' : LoopAt { ((atPos m (base + r₁.pos)).set_bitpos 0#64 (w (base + r₂.pos))) with lens := L } inp base r₂ cl (P ++ List.replicate (11 + x) 0) := by
                refine ⟨⟨hR₂.input.of_eq rfl rfl, hR₂.bits, hR₂.pos, hR₂.le⟩,
                  hL.table.of_eq rfl rfl, fun s hs => ?_, fun l hl => ?_⟩
                · rw [hlen'] at hs
                  rw [Nat.zero_add]
                  show L (w s) = _
                  by_cases hsP : s < P.length
                  · rw [hL2 (w s) (fun t h1 h2 => w_ne (by omega) (by omega) (by omega)), List.getElem_append_left hsP]
                    have := hL.lens s hsP
                    rw [Nat.zero_add] at this
                    exact this
                  · rw [hL1 s (by omega) (by omega), List.getElem_append_right (by omega)]
                    simp
                · rcases List.mem_append.mp hl with hl | hl
                  · exact hL.le15 l hl
                  · rw [List.eq_of_mem_replicate hl]; exact hv15
              obtain ⟨hok, herr⟩ := ih (n + 1 - (11 + x)) (by omega) (P ++ List.replicate (11 + x) 0) r₂ _ f
                (by rw [hlen']; omega) (by omega) hL'
              rw [hlast, codeLengths_value huffman _ _ _ 0 0, hlen'] at hok herr
              rw [show (11 + x) - 1 = ((11 + x) - 2) + 1 by omega, codeLengths_owed,
                show n - ((11 + x) - 2 + 1) = n + 1 - (11 + x) by omega]
              simp only [show (11 + x) - 2 + 1 ≤ n by omega, ite_true]
              cases hcl : (codeLengths huffman (Code.ofLens cl) (some 0) (n + 1 - (11 + x)) 0 0).run r₂ with
              | error e =>
                obtain ⟨m', hm'⟩ := herr e hcl
                exact ⟨fun ls r' h => by simp at h, fun _ _ => ⟨m', hm'⟩⟩
              | ok q =>
                obtain ⟨ls, r'⟩ := q
                obtain ⟨m', hm', hL'', hF⟩ := hok ls r' hcl
                refine ⟨fun ls' r'' h => ?_, fun e h => by simp at h⟩
                simp only [Except.ok.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl⟩ := h
                refine ⟨m', hm', ?_, ⟨⟨hF.io.input, hF.io.in_len, hF.io.window, hF.io.out_len, hF.io.out_start⟩, hF.hcount, hF.hsym⟩⟩
                have : P ++ 0 :: (List.replicate ((11 + x) - 2 + 1) 0 ++ ls) = P ++ List.replicate (11 + x) 0 ++ ls := by
                  rw [cons_replicate, show (11 + x) - 2 + 1 + 1 = (11 + x) by omega]
                rw [this]; exact hL''

/-! ## The header -/

theorem codeLengthLengths_lt8 : ∀ (order : List Nat) (A : Array Nat) (r : Reader) A' r',
    (∀ x ∈ A.toList, x < 8) → A.size = 19 →
    (codeLengthLengths A order).run r = .ok (A', r') → (∀ x ∈ A'.toList, x < 8) ∧ A'.size = 19
  | [], A, r, A', r', h8, hs, h => by
    simp only [codeLengthLengths, Pure.pure, StateT.pure, Except.pure, StateT.run,
      Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨h8, hs⟩
  | j :: rest, A, r, A', r', h8, hs, h => by
    simp only [codeLengthLengths, run_bind] at h
    split at h
    · rename_i v r₁ hv
      have hv8 := readBits_lt hv
      refine codeLengthLengths_lt8 rest _ r₁ A' r' (fun x hx => ?_) (by simp [hs]) h
      simp only [Array.set!, Array.toList_setIfInBounds] at hx
      rcases List.mem_or_eq_of_mem_set hx with hx | hx
      · exact h8 x hx
      · rw [hx]; simpa using hv8
    · cases h

theorem checkedCode_run (a : Alphabet) (ls : List Nat) (r : Reader) :
    (checkedCode a ls).run r =
      if kraftSum ls ≤ 2 ^ 15 ∧ allowedLengths a ls = true then .ok (Code.ofLens ls, r)
      else .error (if kraftSum ls > 2 ^ 15 then .oversubscribedCode else .incompleteCode) := by
  unfold checkedCode
  by_cases h1 : kraftSum ls > 2 ^ 15
  · simp only [h1, ite_true, show ¬ kraftSum ls ≤ 2 ^ 15 by omega, false_and, ite_false]; rfl
  · by_cases h2 : allowedLengths a ls = true
    · simp only [h1, h2, ite_false, ite_true, show kraftSum ls ≤ 2 ^ 15 by omega, and_self]; rfl
    · have h2' : allowedLengths a ls = false := by simpa using h2
      simp only [h1, h2', ite_false, Bool.false_eq_true, and_false]; rfl

theorem w_lt_iff {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : (w a < w b) ↔ a < b := by
  rw [BitVec.lt_def, w_toNat ha, w_toNat hb]

/-- `dynamic` reads a dynamic block's header as `dynamicCodes` does, and leaves the tables of
    its two codes in rows 0 and 1. -/
theorem dynamic_spec {m : MemState} {inp : List UInt8} {base : Nat} {r : Reader}
    (hR : Reading m inp base r) {fuel : Nat} (hf : 700 < fuel) :
    (∀ lit dist r', (dynamicCodes huffman).run r = .ok ((lit, dist), r') →
      ∃ m' litL distL, dynamic m fuel = some (0#64, m') ∧ lit = Code.ofLens litL ∧
        dist = Code.ofLens distL ∧ Usable litL ∧ Usable distL ∧ TableFor m' 0 litL ∧
        TableFor m' 1 distL ∧ Reading m' inp base r' ∧ SameIO m m') ∧
    (∀ e, (dynamicCodes huffman).run r = .error e → ∃ m', dynamic m fuel = some (ERR, m')) := by
  unfold dynamic
  simp only [dynamicCodes, codeLengthCode, run_bind]
  cases h1 : (readBits 5).run r with
  | error e =>
    rw [show (5#64) = w 5 from rfl, read_bits_fail hR (by decide) (show 5 < fuel by omega) h1]
    simp only [beq_self_eq_true, ite_true]
    exact ⟨fun _ _ _ h => by simp at h, fun _ _ => ⟨_, rfl⟩⟩
  | ok p =>
  obtain ⟨a, r₁⟩ := p
  obtain ⟨hrb1, hR₁⟩ := read_bits_ok hR (by decide) (show 5 < fuel by omega) h1
  have ha := readBits_lt h1
  simp only [show (5#64) = w 5 from rfl, hrb1, ne_ERR (show a < 2 ^ 63 by omega),
    Bool.false_eq_true, ite_false]
  cases h2 : (readBits 5).run r₁ with
  | error e =>
    rw [read_bits_fail hR₁ (by decide) (show 5 < fuel by omega) h2]
    simp only [beq_self_eq_true, ite_true]
    exact ⟨fun _ _ _ h => by simp at h, fun _ _ => ⟨_, rfl⟩⟩
  | ok p =>
  obtain ⟨b, r₂⟩ := p
  obtain ⟨hrb2, hR₂⟩ := read_bits_ok hR₁ (by decide) (show 5 < fuel by omega) h2
  have hb := readBits_lt h2
  simp only [hrb2, ne_ERR (show b < 2 ^ 63 by omega), Bool.false_eq_true, ite_false]
  cases h3 : (readBits 4).run r₂ with
  | error e =>
    rw [show (4#64) = w 4 from rfl, read_bits_fail hR₂ (by decide) (show 4 < fuel by omega) h3]
    simp only [beq_self_eq_true, ite_true]
    exact ⟨fun _ _ _ h => by simp at h, fun _ _ => ⟨_, rfl⟩⟩
  | ok p =>
  obtain ⟨c, r₃⟩ := p
  obtain ⟨hrb3, hR₃⟩ := read_bits_ok hR₂ (by decide) (show 4 < fuel by omega) h3
  have hc := readBits_lt h3
  simp only [show (4#64) = w 4 from rfl, hrb3, ne_ERR (show c < 2 ^ 63 by omega),
    Bool.false_eq_true, ite_false, show (0x101#64) = w 257 from rfl, show (1#64) = w 1 from rfl,
    w_add, show (0x11e#64) = w 286 from rfl, show (0x1e#64) = w 30 from rfl]
  by_cases hlit : a + 257 > 286
  · have : w 286 < w (a + 257) := (w_lt_iff (by omega) (by omega)).mpr hlit
    simp only [this, ite_True_eq_True, hlit, ite_true]
    exact ⟨fun _ _ _ h => (nomatch h), fun _ _ => ⟨_, rfl⟩⟩
  have : ¬ (w 286 < w (a + 257)) := fun h => hlit ((w_lt_iff (by omega) (by omega)).mp h)
  simp only [this, ite_False_eq_True, hlit, ite_false]
  by_cases hdist : b + 1 > 30
  · have : w 30 < w (b + 1) := (w_lt_iff (by omega) (by omega)).mpr hdist
    simp only [this, ite_True_eq_True, hdist, ite_true]
    exact ⟨fun _ _ _ h => (nomatch h), fun _ _ => ⟨_, rfl⟩⟩
  have : ¬ (w 30 < w (b + 1)) := fun h => hdist ((w_lt_iff (by omega) (by omega)).mp h)
  simp only [this, ite_False_eq_True, hdist, ite_false]
  -- The code-length code's lengths.
  obtain ⟨L0, hl3, hL0⟩ := dyn_loop3 19 0 fuel (((m.set_bitpos 0#64 (w (base + r₁.pos))).set_bitpos
    0#64 (w (base + r₂.pos))).set_bitpos 0#64 (w (base + r₃.pos))) (by omega) (by omega)
    (fun s h => absurd h (by omega))
  simp only [show (0#64) = w 0 from rfl, hl3]
  have hz : ∀ s, s < 19 → L0 (w s) = w ((Array.replicate 19 0).toList.getD s 0) := by
    intro s hs; rw [hL0 s hs]; congr 1
    rw [Array.toList_replicate, List.getD_eq_getElem?_getD, List.getElem?_replicate]; simp [hs]
  obtain ⟨hok5, herr5⟩ := dyn_loop5 (c + 4) (by omega) (c + 4) 0 fuel ({ (((m.set_bitpos 0#64 (w (base + r₁.pos))).set_bitpos
    0#64 (w (base + r₂.pos))).set_bitpos 0#64 (w (base + r₃.pos))) with lens := L0 } : MemState)
    (Array.replicate 19 0) r₃
    (by omega) (by omega) (by simp) hz ⟨hR₃.input.of_eq rfl rfl, hR₃.bits, hR₃.pos, hR₃.le⟩
  rw [List.drop_zero] at hok5 herr5
  simp only [run_bind]
  cases h5 : (codeLengthLengths (Array.replicate 19 0) (List.take (c + 4) codeLengthOrder)).run r₃ with
  | error e =>
    obtain ⟨m', hm'⟩ := herr5 e h5
    simp only [hm']
    exact ⟨fun _ _ _ h => (nomatch h), fun _ _ => ⟨_, rfl⟩⟩
  | ok p =>
  obtain ⟨A, r₄⟩ := p
  obtain ⟨m₅, hl5, hsz, hA, hR₄, hio5⟩ := hok5 A r₄ h5
  obtain ⟨h8, -⟩ := codeLengthLengths_lt8 _ _ r₃ A r₄ (by simp) (by simp) h5
  simp only [hl5]
  have hlenA : A.toList.length = 19 := by simp [hsz]
  have hLensA : LensAt m₅ 0 A.toList := by
    intro s h
    rw [Nat.zero_add, hA s (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h,
      Option.getD_some]
  obtain ⟨m₆, hb6, hT6⟩ := build_spec (m := m₅) (c := 2) (base := 0) (ls := A.toList) .codeLength
    (by decide) (by omega) (by omega) (fun l hl => by have := h8 l hl; omega) hLensA
    (fuel := fuel) (by omega)
  rw [hlenA] at hb6
  have hb6' : build m₅ (w 2) (w 0) 0x13#64 KIND_CL fuel = _ := hb6
  simp only [hb6', checkedCode_run]
  by_cases hrej : ¬ (kraftSum A.toList ≤ 2 ^ 15 ∧ allowedLengths .codeLength A.toList = true)
  · simp only [hrej, ite_false, beq_self_eq_true, ite_true]
    exact ⟨fun _ _ _ h => (nomatch h), fun _ _ => ⟨_, rfl⟩⟩
  have hacc := Decidable.of_not_not hrej
  simp only [hacc, and_self, ite_true, ne_ERR (show 0 < 2 ^ 63 by omega), Bool.false_eq_true,
    ite_false]
  obtain ⟨H6, N6, Y6, rfl, hT6', hH6, hY6⟩ := hT6 hacc
  -- The code lengths of the two codes.
  have hu : Usable A.toList := ⟨fun l hl => by have := h8 l hl; omega, hacc.1, by omega⟩
  have hL6 : LoopAt { m₅ with hcount := H6, next := N6, hsym := Y6 } inp base r₄ A.toList [] :=
    ⟨⟨hR₄.input.of_eq rfl rfl, hR₄.bits, hR₄.pos, hR₄.le⟩, hT6', fun s h => absurd h (by simp),
      fun l hl => by simp at hl⟩
  obtain ⟨hok9, herr9⟩ := dyn_loop9 hu hlenA (a + 257 + (b + 1)) (by omega) (a + 257 + (b + 1)) []
    r₄ _ fuel (by simp) (by omega) hL6
  simp only [List.getLast?_nil, List.length_nil, List.nil_append] at hok9 herr9
  cases h9 : (codeLengths huffman (Code.ofLens A.toList) none (a + 257 + (b + 1)) 0 0).run r₄ with
  | error e =>
    obtain ⟨m', hm'⟩ := herr9 e h9
    simp only [hm']
    exact ⟨fun _ _ _ h => (nomatch h), fun _ _ => ⟨_, rfl⟩⟩
  | ok p =>
  obtain ⟨Ls, r₅⟩ := p
  obtain ⟨m₇, hl9, hL7, hF7⟩ := hok9 Ls r₅ h9
  simp only [hl9]
  have hLs : Ls.length = a + 257 + (b + 1) := codeLengths_length huffman _ _ _ _ _ _ _ _ h9
  -- The literal/length code.
  have hLensLit : LensAt m₇ 0 (Ls.take (a + 257)) := by
    intro s h
    simp only [List.length_take] at h
    rw [List.getElem_take]; exact hL7.lens s (by omega)
  obtain ⟨m₈, hb8, hT8⟩ := build_spec (m := m₇) (c := 0) (base := 0) (ls := Ls.take (a + 257))
    .literalLength (by decide) (by simp; omega) (by simp; omega)
    (fun l hl => hL7.le15 l (List.mem_of_mem_take hl)) hLensLit (fuel := fuel) (by omega)
  have hlt : (Ls.take (a + 257)).length = a + 257 := by simp; omega
  rw [hlt] at hb8
  have hb8' : build m₇ (w 0) (w 0) (w (a + 257)) (w 1) fuel = _ := hb8
  simp only [hb8']
  by_cases hrejL : ¬ (kraftSum (Ls.take (a + 257)) ≤ 2 ^ 15 ∧
      allowedLengths .literalLength (Ls.take (a + 257)) = true)
  · simp only [hrejL, ite_false, beq_self_eq_true, ite_true]
    exact ⟨fun _ _ _ h => (nomatch h), fun _ _ => ⟨_, rfl⟩⟩
  have haccL := Decidable.of_not_not hrejL
  simp only [haccL, and_self, ite_true, ne_ERR (show 0 < 2 ^ 63 by omega), Bool.false_eq_true,
    ite_false]
  obtain ⟨H8, N8, Y8, rfl, hT8', hH8, hY8⟩ := hT8 haccL
  -- The distance code.
  have hLensDist : LensAt { m₇ with hcount := H8, next := N8, hsym := Y8 } (a + 257)
      (Ls.drop (a + 257)) := by
    intro s h
    show m₇.lens _ = _
    rw [List.getElem_drop]
    have := hL7.lens (a + 257 + s) (by simp at h; omega)
    rwa [Nat.zero_add] at this
  obtain ⟨m₉, hb9, hT9⟩ := build_spec (m := { m₇ with hcount := H8, next := N8, hsym := Y8 })
    (c := 1) (base := a + 257) (ls := Ls.drop (a + 257)) .distance (by decide) (by simp; omega)
    (by simp; omega) (fun l hl => hL7.le15 l (List.mem_of_mem_drop hl)) hLensDist (fuel := fuel)
    (by omega)
  have hld : (Ls.drop (a + 257)).length = b + 1 := by simp; omega
  rw [hld] at hb9
  have hb9' : build { m₇ with hcount := H8, next := N8, hsym := Y8 } (w 1) (w (a + 257)) (w (b + 1))
      KIND_DIST fuel = _ := hb9
  simp only [hb9']
  by_cases hrejD : ¬ (kraftSum (Ls.drop (a + 257)) ≤ 2 ^ 15 ∧
      allowedLengths .distance (Ls.drop (a + 257)) = true)
  · simp only [hrejD, ite_false, beq_self_eq_true, ite_true]
    exact ⟨fun _ _ _ h => (nomatch h), fun _ _ => ⟨_, rfl⟩⟩
  have haccD := Decidable.of_not_not hrejD
  simp only [haccD, and_self, ite_true, ne_ERR (show 0 < 2 ^ 63 by omega), Bool.false_eq_true,
    ite_false]
  obtain ⟨H9, N9, Y9, rfl, hT9', hH9, hY9⟩ := hT9 haccD
  refine ⟨fun lit dist r' h => ?_, fun e h => (nomatch h)⟩
  simp only [StateT.run_pure, Pure.pure, Except.pure, run_StateT_pure, Except.ok.injEq,
    Prod.mk.injEq] at h
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
  refine ⟨_, Ls.take (a + 257), Ls.drop (a + 257), rfl, rfl, rfl,
    ⟨fun l hl => hL7.le15 l (List.mem_of_mem_take hl), haccL.1, by omega⟩,
    ⟨fun l hl => hL7.le15 l (List.mem_of_mem_drop hl), haccD.1, by omega⟩,
    hT8'.of_frame (by decide) (by omega) (c' := 1) (by decide) (by decide) hH9 hY9, hT9',
    ⟨hL7.read.input.of_eq rfl rfl, hL7.read.bits, hL7.read.pos, hL7.read.le⟩,
    ⟨hF7.io.input.trans hio5.input, hF7.io.in_len.trans hio5.in_len,
      hF7.io.window.trans hio5.window, hF7.io.out_len.trans hio5.out_len,
      hF7.io.out_start.trans hio5.out_start⟩⟩

end Proofs.ZlibInflate
