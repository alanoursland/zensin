/- The canonical codes of examples/zlib_inflate.zs (`build`, `decode`) decode what the
   specification's `Deflate.decodeFrom` decodes, and `build` rejects the lengths that
   `Deflate.checkedCode` rejects (RFC 1951 §3.2.2).

   The implementation keeps, for each code, the number of symbols of each length and the
   symbols sorted by length, then by value. Reading a code a bit at a time, it knows the
   codes of length l are `nextCode l` to `nextCode l + count l - 1`. The specification
   instead searches the list of (symbol, length, code) entries. The lemmas below connect the
   two.

   Copyright (c) 2026 Alan Oursland. MIT License, see LICENSE at the repository root. -/
import ZlibInflateBits

namespace Proofs.ZlibInflate

open Gen.ZlibInflate Deflate Deflate.Proofs Deflate.Relation

/-! ## Lengths -/

/-- The number of symbols whose length is between 1 and `l - 1`: where the symbols of
    length `l` start in the sorted table. -/
def offs (lens : List Nat) (l : Nat) : Nat := lens.countP fun x => 0 < x && x < l

theorem countP_succ (l : Nat) (hl : l ≠ 0) : ∀ lens : List Nat,
    lens.countP (fun x => 0 < x && x < l + 1) = lens.countP (fun x => 0 < x && x < l) + lens.count l
  | [] => rfl
  | x :: xs => by
    simp only [List.countP_cons, List.count_cons, countP_succ l hl xs]
    have hpos : 0 < l := Nat.pos_of_ne_zero hl
    by_cases h1 : x = l
    · subst h1; simp [hpos]; omega
    · by_cases h2 : 0 < x ∧ x < l
      · have h3 : x < l + 1 := by omega
        simp [h2.1, h2.2, h3, h1]; omega
      · have h3 : ¬(0 < x ∧ x < l + 1) := by omega
        simp only [Bool.and_eq_true, decide_eq_true_eq, h2, h3, ite_false, beq_iff_eq, h1]; omega

theorem offs_succ (lens : List Nat) (l : Nat) : offs lens (l + 1) = offs lens l + blCount lens l := by
  unfold offs blCount
  by_cases hl : l = 0
  · subst hl
    simp only [ite_true, Nat.add_zero]
    congr 1; funext x; simp; omega
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hl)]; exact countP_succ l hl lens

theorem offs_zero (lens : List Nat) : offs lens 0 = 0 := by simp [offs]

theorem offs_one (lens : List Nat) : offs lens 1 = 0 := by
  rw [offs_succ, offs_zero]; simp [blCount]

theorem offs_le (lens : List Nat) (l : Nat) : offs lens l ≤ lens.length :=
  List.countP_le_length

/-- The symbols of length `l` lie inside the table. -/
theorem offs_add_count_le (lens : List Nat) {l : Nat} (hl : l ≠ 0) :
    offs lens l + lens.count l ≤ lens.length := by
  have := offs_le lens (l + 1)
  rw [offs_succ] at this
  simpa [blCount, hl] using this

/-- The `i`-th symbol of length `l`. -/
theorem exists_nth {l : Nat} : ∀ (lens : List Nat) {i : Nat}, i < lens.count l →
    ∃ t, lens[t]? = some l ∧ (lens.take t).count l = i
  | [], _, h => by simp at h
  | x :: xs, i, h => by
    by_cases hx : x = l
    · subst hx
      cases i with
      | zero => exact ⟨0, rfl, by simp⟩
      | succ j =>
        obtain ⟨t, ht, hc⟩ := exists_nth xs (i := j) (by simp at h; omega)
        exact ⟨t + 1, by simpa using ht, by simp [hc]⟩
    · obtain ⟨t, ht, hc⟩ := exists_nth xs (i := i) (by simpa [List.count_cons, hx] using h)
      exact ⟨t + 1, by simpa using ht, by simp [hx, hc]⟩

/-- Two symbols of one length with as many of that length before them are the same. -/
theorem nth_unique {lens : List Nat} {t t' l : Nat} (ht : lens[t]? = some l)
    (ht' : lens[t']? = some l) (h : (lens.take t).count l = (lens.take t').count l) : t = t' := by
  rcases Nat.lt_trichotomy t t' with hlt | rfl | hgt
  · have := count_take_lt_take hlt ht; omega
  · rfl
  · have := count_take_lt_take hgt ht'; omega

/-! ## Searching the entries -/

/-- The entries a step of `decodeFrom` looks for. -/
abbrev matchCode (l k : Nat) : Nat × Nat × Nat → Bool := fun x => x.2.1 == l && x.2.2 == k

/-- No symbol of length `l` has a code outside `nextCode l` to `nextCode l + count l - 1`. -/
theorem find?_none {lens : List Nat} (hmax : ∀ x ∈ lens, x ≤ 15) (hk : kraftSum lens ≤ 2 ^ 15)
    {l k : Nat} (hl : l ≠ 0) (h : ¬(nextCode lens l ≤ k ∧ k < nextCode lens l + lens.count l)) :
    (Code.ofLens lens).entries.find? (matchCode l k) = none := by
  match hf : (Code.ofLens lens).entries.find? (matchCode l k) with
  | none => rfl
  | some e =>
    obtain ⟨_, _, hc, hlen⟩ := find?_entries_some hf
    have := codeOf_bounds hmax hk hc hlen
    simp only [spaceUsed, blCount, hl, ite_false] at this
    omega

/-- Each code in that range is the code of the symbol at its place among the symbols of
    length `l`. -/
theorem find?_some {lens : List Nat} {l k : Nat} (hl : l ≠ 0)
    (h1 : nextCode lens l ≤ k) (h2 : k < nextCode lens l + lens.count l) :
    ∃ t, lens[t]? = some l ∧ (lens.take t).count l = k - nextCode lens l ∧
      (Code.ofLens lens).entries.find? (matchCode l k) = some (t, l, k) := by
  obtain ⟨t, ht, hc⟩ := exists_nth lens (l := l) (i := k - nextCode lens l) (by omega)
  have hcode : codeOf lens t = some k := by
    simp only [codeOf, ht]
    rw [hc]; congr 1; omega
  have hmem : (t, l, k) ∈ (Code.ofLens lens).entries := mem_entries.mpr ⟨hcode, ht⟩
  refine ⟨t, ht, hc, ?_⟩
  match hf : (Code.ofLens lens).entries.find? (matchCode l k) with
  | none =>
    have := List.find?_eq_none.mp hf _ hmem
    simp at this
  | some e =>
    obtain ⟨e1, e2, e3⟩ := e
    obtain ⟨he2, he3, hc', hl'⟩ := find?_entries_some hf
    simp only at he2 he3 hc' hl'
    subst he2 he3
    obtain ⟨l', hl'', _, hk⟩ := codeOf_eq_some hc'
    rw [hl'] at hl''; cases hl''
    have : e1 = t := nth_unique hl' ht (by omega)
    subst this; rfl

/-! ## Words -/

theorem w_mul (a b : Nat) : w a * w b = w (a * b) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul, Nat.mul_mod]

theorem w_sub {a b : Nat} (ha : a < 2 ^ 64) (hb : b ≤ a) : w a - w b = w (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, w_toNat ha, w_toNat (by omega), w_toNat (by omega)]
  omega

/-- The one comparison with which `decode` tests that a code has length `l`: the wrap-around
    of the subtraction makes it fail when `k` is below `f`. -/
theorem w_sub_lt (k f n : Nat) (hk : k < 2 ^ 20) (hf : f < 2 ^ 20) (hn : n < 2 ^ 20) :
    w k - w f < w n ↔ (f ≤ k ∧ k < f + n) := by
  rw [BitVec.lt_def, BitVec.toNat_sub, w_toNat (by omega), w_toNat (by omega), w_toNat (by omega)]
  by_cases h : f ≤ k
  · rw [show 2 ^ 64 - f + k = (k - f) + 2 ^ 64 by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega

theorem w_shl1 (a : Nat) (h : a < 2 ^ 62) : w a <<< 1#64 = w (2 * a) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, w_toNat (by omega), w_toNat (by omega)]
  simp [Nat.shiftLeft_eq]; omega

theorem w_or_low (v b : Nat) (hv : v < 2 ^ 62) (hb : b ≤ 1) : w (2 * v) ||| w b = w (2 * v + b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, w_toNat (by omega), w_toNat (by omega), w_toNat (by omega)]
  have := Nat.two_pow_add_eq_or_of_lt (i := 1) (b := b) (by omega) v
  simp only [Nat.pow_one] at this
  omega

/-! ## Decoding a symbol -/

/-- The generated code tests `(x < y) = True`; once the test is decided, these finish it. -/
@[simp] theorem ite_False_eq_True {α : Type} {h : Decidable (False = True)} (a b : α) :
    @ite α (False = True) h a b = b := by
  cases h with
  | isFalse _ => rfl
  | isTrue h' => exact absurd (h' ▸ trivial) id

@[simp] theorem ite_True_eq_True {α : Type} {h : Decidable (True = True)} (a b : α) :
    @ite α (True = True) h a b = a := by
  cases h with
  | isFalse h' => exact absurd rfl h'
  | isTrue _ => rfl

/-- The tables of code `c` hold the code with lengths `lens`: the number of symbols of each
    length, and each symbol at its place among the symbols of its length. -/
structure TableFor (m : MemState) (c : Nat) (lens : List Nat) : Prop where
  count : ∀ l, 1 ≤ l → l ≤ 15 → m.hcount (w (16 * c + l)) = w (lens.count l)
  sym : ∀ t l, lens[t]? = some l → l ≠ 0 →
    m.hsym (w (288 * c + (offs lens l + (lens.take t).count l))) = w t

theorem TableFor.of_eq {m m' : MemState} {c : Nat} {lens : List Nat} (h : TableFor m c lens)
    (h1 : m'.hcount = m.hcount) (h2 : m'.hsym = m.hsym) : TableFor m' c lens :=
  ⟨h1 ▸ h.count, h2 ▸ h.sym⟩

/-- The module at bit `q`, otherwise as `m` is. -/
abbrev atPos (m : MemState) (q : Nat) : MemState := m.set_bitpos 0#64 (w q)

theorem atPos_atPos (m : MemState) (a b : Nat) : atPos (atPos m a) b = atPos m b := by
  simp only [atPos, MemState.set_bitpos]
  congr 1; funext i; split <;> rfl

theorem Reading.atPos {m : MemState} {inp : List UInt8} {base : Nat} {r : Reader}
    (h : Reading m inp base r) : Reading (atPos m (base + r.pos)) inp base r :=
  ⟨h.input.of_eq rfl rfl, h.bits, by simp [MemState.set_bitpos], h.le⟩

/-- The lengths of a code that `build` accepts, or of a fixed code. -/
structure Usable (lens : List Nat) : Prop where
  le15 : ∀ l ∈ lens, l ≤ 15
  kraft : kraftSum lens ≤ 2 ^ 15
  size : lens.length ≤ 288

theorem nextCode_le {lens : List Nat} (hu : Usable lens) {l : Nat} (hl : l ≤ 15) :
    nextCode lens l + blCount lens l ≤ 2 ^ l :=
  spaceUsed_le_pow lens hu.le15 hu.kraft hl

theorem decodeFrom_15 (c : Code) (code : Nat) (bits : List Bool) :
    ∃ e, decodeFrom c 15 code bits = .error e := ⟨.invalidCode, by unfold decodeFrom; simp⟩

theorem decodeFrom_nil (c : Code) {len : Nat} (h : len < 15) (code : Nat) :
    decodeFrom c len code [] = .error .truncated := by
  unfold decodeFrom; simp [show ¬ 15 ≤ len by omega]

theorem decodeFrom_ge {c : Code} : ∀ {len code : Nat} {bits : List Bool} {s n : Nat},
    decodeFrom c len code bits = .ok (s, n) → len < n ∧ n ≤ len + bits.length
  | len, code, [], s, n, h => by unfold decodeFrom at h; split at h <;> cases h
  | len, code, b :: rest, s, n, h => by
    unfold decodeFrom at h
    split at h
    · cases h
    · simp only at h
      split at h
      · cases h; simp
      · have := decodeFrom_ge h; simp; omega

theorem decode_loop {inp : List UInt8} {base c : Nat} {lens : List Nat} (hu : Usable lens) :
    ∀ k L v (rest : List Bool) (p fuel : Nat) (m₀ : MemState), L + k = 16 → 1 ≤ L →
      v < 2 ^ (L - 1) → k + 2 < fuel → TableFor m₀ c lens →
      Reading m₀ inp base ⟨rest, p⟩ →
      (∀ s n, decodeFrom (Code.ofLens lens) (L - 1) v rest = .ok (s, n) →
        decode.__loop_0 (w c) fuel m₀ (w (2 * v)) (w (nextCode lens L)) (w (offs lens L)) (w L) =
          some (.done (w s, atPos m₀ (base + p + (n - (L - 1)))))) ∧
      (∀ e, decodeFrom (Code.ofLens lens) (L - 1) v rest = .error e →
        (∃ m', decode.__loop_0 (w c) fuel m₀ (w (2 * v)) (w (nextCode lens L)) (w (offs lens L))
          (w L) = some (.done (ERR, m'))) ∨
        (∃ x, decode.__loop_0 (w c) fuel m₀ (w (2 * v)) (w (nextCode lens L)) (w (offs lens L))
          (w L) = some (.next x))) := by
  intro k
  induction k with
  | zero =>
    intro L v rest p fuel m₀ hL _ _ hf _ _
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    simp only [Nat.add_zero] at hL; subst hL
    have hstop : (w 16 < (0x10#64)) = false := by decide
    refine ⟨fun s n h => ?_, fun e _ => Or.inr ?_⟩
    · obtain ⟨e, he⟩ := decodeFrom_15 (Code.ofLens lens) v rest
      rw [show 16 - 1 = 15 from rfl, he] at h; cases h
    · rw [decode.__loop_0.eq_2]; simp [hstop]
  | succ k ih =>
    intro L v rest p fuel m₀ hL hL1 hv hf hT hR
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hL15 : L ≤ 15 := by omega
    have hlen := hR.input.small
    have hsize := hu.size
    have hnc := nextCode_le hu hL15
    have hpowL : 2 ^ L ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) hL15
    have hblc : blCount lens L = lens.count L := by simp [blCount]; omega
    rw [hblc] at hnc
    have hgo : (w L < (0x10#64)) = true := by
      rw [show (0x10#64) = w 16 from rfl, w_lt (by omega) (by omega)]; simp; omega
    rw [decode.__loop_0.eq_2]
    simp only [hgo, ite_true]
    cases rest with
    | nil =>
      -- The input ends: `read_bits` reports it, and so does `decodeFrom`.
      have hrb := read_bits_fail (n := 1) (fuel := f) hR (by decide) (by omega)
        (readBits_short 1 [] p (by simp)).choose_spec
      refine ⟨fun s n h => ?_, fun e _ => Or.inl ⟨m₀, ?_⟩⟩
      · rw [decodeFrom_nil _ (by omega)] at h; cases h
      · rw [show (1#64) = w 1 from rfl, hrb]; simp
    | cons b rest' =>
      have hr1 := readBits_run 1 (b :: rest') p (by simp)
      obtain ⟨hrb, hR'⟩ := read_bits_ok (fuel := f) hR (by decide) (by omega) hr1
      simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
        lsbVal, Nat.mul_zero, Nat.add_zero] at hrb hR'
      rw [show (1#64) = w 1 from rfl, hrb]
      have hbit : (if b then 1 else 0) ≤ 1 := by split <;> omega
      have hv' : v < 2 ^ 15 := Nat.lt_of_lt_of_le hv
        (Nat.pow_le_pow_right (by decide) (by omega))
      have hErr : (w (if b then 1 else 0) == ERR) = false := by split <;> decide
      simp only [hErr, Bool.false_eq_true, ite_false, w_or_low v _ (by omega) hbit]
      have hT' : TableFor (atPos m₀ (base + (p + 1))) c lens := hT.of_eq rfl rfl
      have hcnt : (atPos m₀ (base + (p + 1))).hcount (w c * 0x10#64 + w L) = w (lens.count L) := by
        rw [show (0x10#64) = w 16 from rfl, w_mul, w_add, show c * 16 = 16 * c by omega]
        exact hT'.count L hL1 hL15
      rw [hcnt]
      have hK : 2 * v + (if b then 1 else 0) < 2 ^ L := by
        have : 2 ^ L = 2 * 2 ^ (L - 1) := by
          rw [← Nat.pow_succ']; congr 1; omega
        omega
      have hcount_le : lens.count L ≤ 288 := Nat.le_trans (List.count_le_length) hu.size
      have hcmp := w_sub_lt (2 * v + (if b then 1 else 0)) (nextCode lens L) (lens.count L)
        (by omega) (by omega) (by omega)
      have hL0 : L ≠ 0 := by omega
      have hstep : L - 1 + 1 = L := by omega
      have h15 : ¬ 15 ≤ L - 1 := by omega
      by_cases hin : nextCode lens L ≤ 2 * v + (if b then 1 else 0) ∧
          2 * v + (if b then 1 else 0) < nextCode lens L + lens.count L
      · -- Found: the code has length L.
        obtain ⟨t, ht, htc, hfind⟩ := find?_some hL0 hin.1 hin.2
        have hdec : decodeFrom (Code.ofLens lens) (L - 1) v (b :: rest') = .ok (t, L) := by
          have := decodeFrom_cons_some (Code.ofLens lens) h15 (b := b) (rest := rest')
            (s := t) (l := L) (k := 2 * v + (if b then 1 else 0))
            (by rw [hstep]; simpa [bitOf] using hfind)
          rwa [hstep] at this
        have hoffs := offs_add_count_le lens hL0
        have hlt := hcmp.mpr hin
        simp only [hlt]
        rw [w_sub (by omega) hin.1, w_add]
        have hj : ¬ ((0x120#64) ≤ w (offs lens L + (2 * v + (if b then 1 else 0) - nextCode lens L))) := by
          rw [show (0x120#64) = w 288 from rfl, BitVec.le_def, w_toNat (by omega), w_toNat (by omega)]
          omega
        simp only [hj, ite_False_eq_True]
        rw [show (0x120#64) = w 288 from rfl, w_mul, w_add, show c * 288 = 288 * c by omega,
          ← htc, hT'.sym t L ht hL0]
        refine ⟨fun s n h => ?_, fun e h => ?_⟩
        · rw [hdec] at h; cases h
          rw [show base + p + (L - (L - 1)) = base + (p + 1) by omega]
          simp only [ite_true]
        · rw [hdec] at h; cases h
      · -- Not found: read another bit.
        have hfind := find?_none hu.le15 hu.kraft hL0 hin
        have hdec : decodeFrom (Code.ofLens lens) (L - 1) v (b :: rest') =
            decodeFrom (Code.ofLens lens) L (2 * v + (if b then 1 else 0)) rest' := by
          have := decodeFrom_cons_none (Code.ofLens lens) h15 (b := b) (rest := rest')
            (by rw [hstep]; simpa [bitOf] using hfind)
          rw [hstep] at this; simpa [bitOf] using this
        have hnlt : ¬ (w (2 * v + (if b then 1 else 0)) - w (nextCode lens L) < w (lens.count L)) :=
          fun h => hin (hcmp.mp h)
        simp only [hnlt, ite_False_eq_True]
        have hnext : nextCode lens (L + 1) = 2 * (nextCode lens L + lens.count L) := by
          rw [nextCode_succ, spaceUsed, hblc]; omega
        have hoff : offs lens (L + 1) = offs lens L + lens.count L := by rw [offs_succ, hblc]
        rw [w_add, w_add, w_shl1 _ (by omega), w_shl1 _ (by omega), w_add, ← hnext, ← hoff]
        have := ih (L + 1) (2 * v + (if b then 1 else 0)) rest' (p + 1) f
          (atPos m₀ (base + (p + 1))) (by omega) (by omega)
          (by rw [show L + 1 - 1 = L by omega]; exact hK) (by omega) hT' hR'
        rw [show L + 1 - 1 = L by omega] at this
        obtain ⟨hok, herr⟩ := this
        refine ⟨fun s n h => ?_, fun e h => ?_⟩
        · rw [hdec] at h
          rw [hok s n h, atPos_atPos]
          congr 4
          have := decodeFrom_ge h
          omega
        · rw [hdec] at h
          exact herr e h

theorem decodeSymbol_run (c : Code) (r : Reader) :
    (decodeSymbol c).run r = match decodeFrom c 0 0 r.bits with
      | .ok (s, n) => .ok (s, ⟨r.bits.drop n, r.pos + n⟩)
      | .error e => .error e := by
  simp only [decodeSymbol]
  rw [run_bind]
  simp only [StateT.run_get, Pure.pure, Except.pure]
  split <;> rename_i hd <;> rw [hd]
  · rw [run_bind]; simp only [StateT.run_set, Pure.pure, Except.pure]; rfl
  · rfl

/-- `decode` reads the symbol that `decodeSymbol` reads, and moves to the same bit. -/
theorem decode_ok {m : MemState} {inp : List UInt8} {base c : Nat} {lens : List Nat}
    {r r' : Reader} {s : Nat} (hu : Usable lens) (hT : TableFor m c lens)
    (hR : Reading m inp base r) {fuel : Nat} (hf : 18 < fuel)
    (h : (decodeSymbol (Code.ofLens lens)).run r = .ok (s, r')) :
    decode m (w c) fuel = some (w s, atPos m (base + r'.pos)) ∧
      Reading (atPos m (base + r'.pos)) inp base r' := by
  obtain ⟨bits, pos⟩ := r
  rw [decodeSymbol_run] at h
  split at h
  · rename_i s' n hd
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hn := decodeFrom_ge hd
    have hloop := (decode_loop hu 15 1 0 bits pos fuel m (by omega) (Nat.le_refl _) (by decide)
      (by omega) hT hR).1 s' n (by simpa using hd)
    have h0 : nextCode lens 1 = 0 := by simp [nextCode, blCount]
    rw [h0, offs_one] at hloop
    simp only [Nat.mul_zero, Nat.sub_self, Nat.sub_zero] at hloop
    refine ⟨?_, ⟨hR.input.of_eq rfl rfl, ?_, by simp [MemState.set_bitpos], ?_⟩⟩
    · unfold decode; simp only [show (0#64) = w 0 from rfl, show (1#64) = w 1 from rfl, hloop]
      simp [Nat.add_assoc]
    · have hb : bits = (bitsOf inp).drop (base + pos) := hR.bits
      show bits.drop n = _
      rw [hb, List.drop_drop]; congr 1; show _ = base + (pos + n); omega
    · have hle : base + pos ≤ 8 * inp.length := hR.le
      have hb := congrArg List.length (show bits = (bitsOf inp).drop (base + pos) from hR.bits)
      have hn' : n ≤ bits.length := by simpa using hn.2
      simp [length_bitsOf] at hb; show base + (pos + n) ≤ _; omega
  · cases h

theorem decode_fail {m : MemState} {inp : List UInt8} {base c : Nat} {lens : List Nat}
    {r : Reader} {e : Error} (hu : Usable lens) (hT : TableFor m c lens)
    (hR : Reading m inp base r) {fuel : Nat} (hf : 18 < fuel)
    (h : (decodeSymbol (Code.ofLens lens)).run r = .error e) :
    ∃ m', decode m (w c) fuel = some (ERR, m') := by
  obtain ⟨bits, pos⟩ := r
  rw [decodeSymbol_run] at h
  split at h
  · cases h
  · rename_i e' hd
    have h0 : nextCode lens 1 = 0 := by simp [nextCode, blCount]
    have hloop := (decode_loop hu 15 1 0 bits pos fuel m (by omega) (Nat.le_refl _) (by decide)
      (by omega) hT hR).2 e' (by simpa using hd)
    rw [h0, offs_one] at hloop
    simp only [Nat.mul_zero] at hloop
    unfold decode
    simp only [show (0#64) = w 0 from rfl, show (1#64) = w 1 from rfl]
    rcases hloop with ⟨m', hm⟩ | ⟨x, hx⟩
    · exact ⟨m', by simp [hm]⟩
    · obtain ⟨m', x⟩ := x
      exact ⟨m', by simp [hx]⟩

end Proofs.ZlibInflate
