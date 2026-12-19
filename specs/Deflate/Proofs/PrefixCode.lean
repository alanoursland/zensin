/- Deflate.Proofs.PrefixCode: the codes that RFC 1951 §3.2.2 assigns form a prefix code
   exactly when the lengths aren't oversubscribed, and `decodeFrom` reads such a code
   correctly.

   Copyright (c) 2026 Alan Oursland. MIT License, see LICENSE at the repository root.
   Written from the definitions in specs/Deflate; see specs/Deflate/README.md.

   Every theorem assumes that no code length exceeds 15, the most that DEFLATE allows. -/
import Deflate.Huffman

namespace Deflate.Proofs

/-! ### The code space that §3.2.2 assigns -/

/-- One more than the largest code of length `b`: the code space that codes of length `b`
    and less use, counted in codes of length `b`. -/
def spaceUsed (lens : List Nat) (b : Nat) : Nat := nextCode lens b + blCount lens b

theorem nextCode_succ (lens : List Nat) (b : Nat) :
    nextCode lens (b + 1) = spaceUsed lens b * 2 := rfl

/-- Longer codes start after every shorter code, scaled to their length. -/
theorem spaceUsed_mul_le_nextCode (lens : List Nat) (b : Nat) :
    ∀ d, spaceUsed lens b * 2 ^ (d + 1) ≤ nextCode lens (b + d + 1)
  | 0 => by simp [nextCode_succ]
  | d + 1 => by
    have ih := spaceUsed_mul_le_nextCode lens b d
    rw [show b + (d + 1) + 1 = (b + d + 1) + 1 by omega, nextCode_succ, spaceUsed,
      Nat.pow_succ, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right 2 (Nat.le_trans ih (Nat.le_add_right _ _))

theorem spaceUsed_mul_le (lens : List Nat) {a b : Nat} (h : a ≤ b) :
    spaceUsed lens a * 2 ^ (b - a) ≤ spaceUsed lens b := by
  rcases Nat.eq_or_lt_of_le h with rfl | hlt
  · simp
  · have := spaceUsed_mul_le_nextCode lens a (b - a - 1)
    rw [show b - a - 1 + 1 = b - a by omega, show a + (b - a - 1) + 1 = b by omega] at this
    exact Nat.le_trans this (Nat.le_add_right _ _)

/-- The code space that one symbol of length `l` takes, counted in codes of length `b`. -/
def spaceTerm (b l : Nat) : Nat := if l ≠ 0 ∧ l ≤ b then 2 ^ (b - l) else 0

/-- The code space of lengths up to `b`, summed symbol by symbol. -/
def spaceSum (lens : List Nat) (b : Nat) : Nat := (lens.map (spaceTerm b)).sum

theorem spaceTerm_succ (b x : Nat) :
    spaceTerm (b + 1) x = spaceTerm b x * 2 + (if (x == b + 1) = true then 1 else 0) := by
  unfold spaceTerm
  by_cases hx0 : x = 0
  · simp [hx0]
  · by_cases hxb : x ≤ b
    · have h1 : b + 1 - x = (b - x) + 1 := by omega
      simp [hx0, hxb, Nat.le_succ_of_le hxb, h1, Nat.pow_succ, show ¬ x = b + 1 by omega]
    · by_cases hxe : x = b + 1
      · subst hxe; simp [show ¬ b + 1 ≤ b by omega]
      · simp [hx0, hxb, hxe, show ¬ x ≤ b + 1 by omega]

theorem spaceSum_succ (lens : List Nat) (b : Nat) :
    spaceSum lens (b + 1) = spaceSum lens b * 2 + lens.count (b + 1) := by
  induction lens with
  | nil => simp [spaceSum]
  | cons x xs ih =>
    simp only [spaceSum, List.map_cons, List.sum_cons, List.count_cons] at ih ⊢
    rw [ih, spaceTerm_succ]
    omega

theorem spaceSum_zero (lens : List Nat) : spaceSum lens 0 = 0 := by
  induction lens with
  | nil => rfl
  | cons x xs ih =>
    simp only [spaceSum, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]; simp [spaceTerm]

theorem spaceUsed_eq_spaceSum (lens : List Nat) : ∀ b, spaceUsed lens b = spaceSum lens b
  | 0 => by simp [spaceUsed, nextCode, blCount, spaceSum_zero]
  | b + 1 => by
    rw [spaceUsed, nextCode_succ, spaceUsed_eq_spaceSum lens b, spaceSum_succ, blCount]
    simp

theorem kraftSum_eq_spaceSum (lens : List Nat) (hmax : ∀ l ∈ lens, l ≤ 15) :
    kraftSum lens = spaceSum lens 15 := by
  induction lens with
  | nil => rfl
  | cons x xs ih =>
    simp only [kraftSum, spaceSum, List.map_cons, List.sum_cons] at ih ⊢
    have hx := hmax x (by simp)
    rw [ih (fun l hl => hmax l (by simp [hl]))]
    by_cases hx0 : x = 0 <;> simp [hx0, hx, spaceTerm]

/-- With every length at most 15, the code space used by all the codes is `kraftSum`. -/
theorem spaceUsed_15 (lens : List Nat) (hmax : ∀ l ∈ lens, l ≤ 15) :
    spaceUsed lens 15 = kraftSum lens := by
  rw [spaceUsed_eq_spaceSum, kraftSum_eq_spaceSum lens hmax]

/-- If the lengths aren't oversubscribed, the codes of each length fit in that length. -/
theorem spaceUsed_le_pow (lens : List Nat) (hmax : ∀ l ∈ lens, l ≤ 15)
    (hk : kraftSum lens ≤ 2 ^ 15) {b : Nat} (hb : b ≤ 15) :
    spaceUsed lens b ≤ 2 ^ b := by
  have h := spaceUsed_mul_le lens hb
  rw [spaceUsed_15 lens hmax] at h
  have h2 : spaceUsed lens b * 2 ^ (15 - b) ≤ 2 ^ b * 2 ^ (15 - b) := by
    rw [← Nat.pow_add, show b + (15 - b) = 15 by omega]; omega
  exact Nat.le_of_mul_le_mul_right h2 (Nat.two_pow_pos _)

/-! ### Each code fits in its length, and no code is a prefix of another -/

theorem codeOf_eq_some {lens : List Nat} {s c : Nat} (h : codeOf lens s = some c) :
    ∃ l, lens[s]? = some l ∧ l ≠ 0 ∧ c = nextCode lens l + (lens.take s).count l := by
  unfold codeOf at h
  split at h
  · cases h
  · cases h
  · rename_i len hne hlen
    refine ⟨len, hlen, ?_, ?_⟩
    · intro h0; exact hne h0
    · cases h; rfl

theorem count_take_lt {lens : List Nat} {s l : Nat} (h : lens[s]? = some l) :
    (lens.take s).count l < lens.count l := by
  obtain ⟨hs, hget⟩ := List.getElem?_eq_some_iff.mp h
  have h1 : lens.count l = (lens.take s).count l + (lens.drop s).count l := by
    rw [← List.count_append, List.take_append_drop]
  rw [List.drop_eq_getElem_cons hs, hget, List.count_cons] at h1
  simp at h1
  omega

theorem count_take_lt_take {lens : List Nat} {s t l : Nat} (hst : s < t)
    (h : lens[s]? = some l) : (lens.take s).count l < (lens.take t).count l := by
  obtain ⟨hs, hget⟩ := List.getElem?_eq_some_iff.mp h
  obtain ⟨k, rfl⟩ : ∃ k, t = s + (k + 1) := ⟨t - s - 1, by omega⟩
  rw [List.take_add, List.count_append, List.drop_eq_getElem_cons hs, hget,
    List.take_succ_cons, List.count_cons]
  simp

/-- Where the code of a symbol lies in its length's code space. -/
theorem codeOf_bounds {lens : List Nat} (hmax : ∀ l ∈ lens, l ≤ 15)
    (hk : kraftSum lens ≤ 2 ^ 15) {s c l : Nat} (hc : codeOf lens s = some c)
    (hl : lens[s]? = some l) :
    nextCode lens l ≤ c ∧ c < spaceUsed lens l ∧ spaceUsed lens l ≤ 2 ^ l := by
  obtain ⟨l', hl', hne, rfl⟩ := codeOf_eq_some hc
  rw [hl] at hl'; cases hl'
  have hle : l ≤ 15 := hmax l (List.mem_of_getElem? hl)
  have hcount := count_take_lt hl
  refine ⟨Nat.le_add_right _ _, ?_, spaceUsed_le_pow lens hmax hk hle⟩
  simp only [spaceUsed, blCount, hne, ite_false]
  omega

/-- If the lengths aren't oversubscribed, each code fits in its length. -/
theorem codeOf_lt_pow {lens : List Nat} (hmax : ∀ l ∈ lens, l ≤ 15)
    (hk : kraftSum lens ≤ 2 ^ 15) {s c l : Nat} (hc : codeOf lens s = some c)
    (hl : lens[s]? = some l) : c < 2 ^ l := by
  have := codeOf_bounds hmax hk hc hl
  omega

/-- The last symbol with length `l`: the count of `l` before it is one less than the total. -/
theorem exists_last {lens : List Nat} {l : Nat} (h : 0 < lens.count l) :
    ∃ s, lens[s]? = some l ∧ (lens.take s).count l + 1 = lens.count l := by
  induction lens with
  | nil => simp at h
  | cons x xs ih =>
    rw [List.count_cons] at h ⊢
    by_cases hxs : 0 < xs.count l
    · obtain ⟨s, hs, hc⟩ := ih hxs
      refine ⟨s + 1, by simpa using hs, ?_⟩
      rw [List.take_succ_cons, List.count_cons]
      omega
    · have hx : x = l := Classical.byContradiction fun hx => by
        have hf : (x == l) = false := by simp [hx]
        rw [hf] at h
        exact hxs (by simpa using h)
      have h0 : xs.count l = 0 := by omega
      have ht : (x == l) = true := by simp [hx]
      refine ⟨0, by simp [hx], ?_⟩
      rw [ht, h0]
      simp

/-- If the codes of every used length fit, so do all the shorter codes' code spaces. -/
theorem spaceUsed_le_of_used (lens : List Nat)
    (h : ∀ b, b ≤ 15 → 0 < blCount lens b → spaceUsed lens b ≤ 2 ^ b) :
    ∀ b, b ≤ 15 → spaceUsed lens b ≤ 2 ^ b
  | 0, _ => by simp [spaceUsed, nextCode, blCount]
  | b + 1, hb => by
    by_cases hu : 0 < blCount lens (b + 1)
    · exact h (b + 1) hb hu
    · have ih := spaceUsed_le_of_used lens h b (by omega)
      simp only [spaceUsed, nextCode_succ] at ih ⊢
      rw [Nat.pow_succ]
      omega

/-- If the lengths are oversubscribed, §3.2.2 assigns some symbol a code that doesn't fit in
    its length. -/
theorem exists_code_not_fit {lens : List Nat} (hmax : ∀ l ∈ lens, l ≤ 15)
    (hk : 2 ^ 15 < kraftSum lens) :
    ∃ s c l, codeOf lens s = some c ∧ lens[s]? = some l ∧ 2 ^ l ≤ c := by
  have hb : ∃ b, b ≤ 15 ∧ 0 < blCount lens b ∧ 2 ^ b < spaceUsed lens b := by
    apply Classical.byContradiction
    intro hno
    have := spaceUsed_le_of_used lens (fun b hb hu =>
      Nat.le_of_not_lt fun hlt => hno ⟨b, hb, hu, hlt⟩) 15 (by omega)
    rw [spaceUsed_15 lens hmax] at this
    omega
  obtain ⟨b, -, hu, hlt⟩ := hb
  have hb0 : b ≠ 0 := by rintro rfl; simp [blCount] at hu
  simp only [blCount, hb0, ite_false] at hu
  obtain ⟨s, hs, hcount⟩ := exists_last hu
  refine ⟨s, nextCode lens b + (lens.take s).count b, b, ?_, hs, ?_⟩
  · unfold codeOf; rw [hs]; simp
  · simp only [spaceUsed, blCount, hb0, ite_false] at hlt
    omega

/-- With every length at most 15, the lengths aren't oversubscribed exactly when every code
    that §3.2.2 assigns fits in its length. Then, by `prefixFree`, no code is a prefix of
    another. -/
theorem kraftSum_le_iff_codes_fit {lens : List Nat} (hmax : ∀ l ∈ lens, l ≤ 15) :
    kraftSum lens ≤ 2 ^ 15 ↔
      ∀ s c l, codeOf lens s = some c → lens[s]? = some l → c < 2 ^ l := by
  constructor
  · intro hk s c l hc hl
    exact codeOf_lt_pow hmax hk hc hl
  · intro hfit
    apply Classical.byContradiction
    intro hk
    obtain ⟨s, c, l, hc, hl, hge⟩ := exists_code_not_fit hmax (Nat.lt_of_not_le hk)
    have := hfit s c l hc hl
    omega

/-- The code `c₁` of length `l₁` is a prefix of the code `c₂` of length `l₂`: the first `l₁`
    bits of `c₂`, read from its most-significant bit, are `c₁`. -/
def IsPrefix (c₁ l₁ c₂ l₂ : Nat) : Prop := l₁ ≤ l₂ ∧ c₂ / 2 ^ (l₂ - l₁) = c₁

/-- If the lengths aren't oversubscribed, the codes that §3.2.2 assigns form a prefix code:
    no symbol's code is a prefix of another symbol's code. -/
theorem prefixFree {lens : List Nat} (hmax : ∀ l ∈ lens, l ≤ 15)
    (hk : kraftSum lens ≤ 2 ^ 15) {s t c₁ c₂ l₁ l₂ : Nat} (hst : s ≠ t)
    (hc₁ : codeOf lens s = some c₁) (hl₁ : lens[s]? = some l₁)
    (hc₂ : codeOf lens t = some c₂) (hl₂ : lens[t]? = some l₂) :
    ¬ IsPrefix c₁ l₁ c₂ l₂ := by
  rintro ⟨hle, hdiv⟩
  have b₁ := codeOf_bounds hmax hk hc₁ hl₁
  have b₂ := codeOf_bounds hmax hk hc₂ hl₂
  rcases Nat.eq_or_lt_of_le hle with rfl | hlt
  · -- Equal lengths: the codes are different, because their symbols are.
    simp at hdiv
    rcases Nat.lt_or_gt_of_ne hst with h | h
    · have := count_take_lt_take h hl₁
      obtain ⟨l, hl, _, rfl⟩ := codeOf_eq_some hc₁
      obtain ⟨l', hl', _, e⟩ := codeOf_eq_some hc₂
      rw [hl₁] at hl; cases hl; rw [hl₂] at hl'; cases hl'
      omega
    · have := count_take_lt_take h hl₂
      obtain ⟨l, hl, _, rfl⟩ := codeOf_eq_some hc₁
      obtain ⟨l', hl', _, e⟩ := codeOf_eq_some hc₂
      rw [hl₁] at hl; cases hl; rw [hl₂] at hl'; cases hl'
      omega
  · -- A shorter code: every longer code starts after it.
    have hspace := spaceUsed_mul_le lens hle
    have hnext := spaceUsed_mul_le_nextCode lens l₁ (l₂ - l₁ - 1)
    rw [show l₂ - l₁ - 1 + 1 = l₂ - l₁ by omega,
      show l₁ + (l₂ - l₁ - 1) + 1 = l₂ by omega] at hnext
    have : spaceUsed lens l₁ ≤ c₂ / 2 ^ (l₂ - l₁) :=
      (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr (Nat.le_trans hnext b₂.1)
    omega

/-! ### Reading bits -/

/-- The value of a bit, as `bitsValue` reads it. -/
def bitOf (b : Bool) : Nat := if b then 1 else 0

theorem foldl_bitsValue (a : Nat) (ys : List Bool) :
    ys.foldl (fun acc b => 2 * acc + (if b then 1 else 0)) a = a * 2 ^ ys.length + bitsValue ys := by
  induction ys generalizing a with
  | nil => simp [bitsValue]
  | cons y ys ih =>
    simp only [List.foldl_cons, bitsValue, List.length_cons] at ih ⊢
    rw [ih, ih (2 * 0 + _), Nat.pow_succ]
    simp [Nat.add_mul, Nat.mul_comm, Nat.mul_assoc]
    omega

theorem bitsValue_append (xs ys : List Bool) :
    bitsValue (xs ++ ys) = bitsValue xs * 2 ^ ys.length + bitsValue ys := by
  simp only [bitsValue, List.foldl_append]
  exact foldl_bitsValue _ ys

theorem bitsValue_snoc (xs : List Bool) (b : Bool) :
    bitsValue (xs ++ [b]) = 2 * bitsValue xs + bitOf b := by
  rw [bitsValue_append]; cases b <;> simp [bitsValue, bitOf] <;> omega

theorem bitsValue_lt (xs : List Bool) : bitsValue xs < 2 ^ xs.length := by
  induction xs with
  | nil => simp [bitsValue]
  | cons y ys ih =>
    have h := bitsValue_append [y] ys
    simp only [List.singleton_append] at h
    rw [h, List.length_cons, Nat.pow_succ]
    have hy : bitsValue [y] ≤ 1 := by cases y <;> simp [bitsValue]
    have : bitsValue [y] * 2 ^ ys.length ≤ 2 ^ ys.length := by
      simpa using Nat.mul_le_mul_right (2 ^ ys.length) hy
    omega

/-- The value of the first `k` bits is the value of the first `n` bits, shifted right. -/
theorem bitsValue_take_div {bits : List Bool} {k n : Nat} (hkn : k ≤ n) (hn : n ≤ bits.length) :
    bitsValue (bits.take k) = bitsValue (bits.take n) / 2 ^ (n - k) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = k + m := ⟨n - k, by omega⟩
  rw [List.take_add, bitsValue_append, Nat.add_sub_cancel_left]
  have hlen : (List.take m (List.drop k bits)).length = m := by simp; omega
  have hlt := bitsValue_lt (List.take m (List.drop k bits))
  rw [hlen] at hlt ⊢
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hlt]
  simp

/-! ### Decoding a symbol -/

theorem mem_entries {lens : List Nat} {t l k : Nat} :
    (t, l, k) ∈ (Code.ofLens lens).entries ↔ codeOf lens t = some k ∧ lens[t]? = some l := by
  simp only [Code.ofLens, List.mem_filterMap, List.mem_range]
  constructor
  · rintro ⟨t', _, h⟩
    cases hc : codeOf lens t' <;> simp [hc] at h
    cases hl : lens[t']? <;> simp [hl] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨hc, hl⟩
  · rintro ⟨hc, hl⟩
    exact ⟨t, (List.getElem?_eq_some_iff.mp hl).1, by simp [hc, hl]⟩

/-- `decodeFrom`, one step: if a symbol's code is the bits read so far, it is the result. -/
theorem decodeFrom_cons_some (c : Code) {len : Nat} (h15 : ¬ 15 ≤ len) {code : Nat} {b : Bool}
    {rest : List Bool} {s l k : Nat}
    (h : c.entries.find? (fun x => x.2.1 == len + 1 && x.2.2 == 2 * code + bitOf b) = some (s, l, k)) :
    decodeFrom c len code (b :: rest) = .ok (s, len + 1) := by
  unfold decodeFrom
  simp only [bitOf] at h
  simp [h15, h]

/-- `decodeFrom`, one step: if no symbol's code is the bits read so far, it reads another. -/
theorem decodeFrom_cons_none (c : Code) {len : Nat} (h15 : ¬ 15 ≤ len) {code : Nat} {b : Bool}
    {rest : List Bool}
    (h : c.entries.find? (fun x => x.2.1 == len + 1 && x.2.2 == 2 * code + bitOf b) = none) :
    decodeFrom c len code (b :: rest) = decodeFrom c (len + 1) (2 * code + bitOf b) rest := by
  conv => lhs; unfold decodeFrom
  simp only [bitOf] at h
  simp [h15, h, bitOf]

theorem find?_entries_some {lens : List Nat} {len code : Nat} {e : Nat × Nat × Nat}
    (h : (Code.ofLens lens).entries.find? (fun x => x.2.1 == len && x.2.2 == code) = some e) :
    e.2.1 = len ∧ e.2.2 = code ∧ codeOf lens e.1 = some code ∧ lens[e.1]? = some len := by
  obtain ⟨t, lt, kt⟩ := e
  have hp := List.find?_some h
  have hm := mem_entries.mp (List.mem_of_find?_eq_some h)
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  obtain ⟨rfl, rfl⟩ := hp
  exact ⟨rfl, rfl, hm⟩

/-- Whatever `decodeFrom` returns is a symbol whose code begins the bits, and the number of
    bits it consumed is that code's length. This needs no assumption about the lengths. -/
theorem decodeFrom_sound_aux (lens : List Nat) (bits : List Bool) :
    ∀ (pre : List Bool) {s n : Nat},
      decodeFrom (Code.ofLens lens) pre.length (bitsValue pre) bits = .ok (s, n) →
      lens[s]? = some n ∧ n ≤ (pre ++ bits).length ∧
        codeOf lens s = some (bitsValue ((pre ++ bits).take n)) := by
  induction bits with
  | nil => intro pre s n h; unfold decodeFrom at h; split at h <;> simp at h
  | cons b rest ih =>
    intro pre s n h
    by_cases h15 : 15 ≤ pre.length
    · unfold decodeFrom at h; simp [h15] at h
    have htake : (pre ++ b :: rest).take (pre.length + 1) = pre ++ [b] := by
      rw [List.take_length_add_append]; rfl
    cases hf : (Code.ofLens lens).entries.find?
        (fun x => x.2.1 == pre.length + 1 && x.2.2 == 2 * bitsValue pre + bitOf b) with
    | some e =>
      obtain ⟨t, lt, kt⟩ := e
      rw [decodeFrom_cons_some _ h15 hf] at h
      rw [← bitsValue_snoc] at hf
      obtain ⟨_, _, hc, hl⟩ := find?_entries_some hf
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨hl, by simp, by rw [htake]; exact hc⟩
    | none =>
      rw [decodeFrom_cons_none _ h15 hf, ← bitsValue_snoc] at h
      have := ih (pre ++ [b]) (by simpa using h)
      simpa using this

theorem decodeFrom_sound {lens : List Nat} {bits : List Bool} {s n : Nat}
    (h : decodeFrom (Code.ofLens lens) 0 0 bits = .ok (s, n)) :
    lens[s]? = some n ∧ n ≤ bits.length ∧ codeOf lens s = some (bitsValue (bits.take n)) := by
  simpa using decodeFrom_sound_aux lens bits [] (by simpa [bitsValue] using h)

theorem decodeFrom_ofLens_aux {lens : List Nat} (hmax : ∀ l ∈ lens, l ≤ 15)
    (hk : kraftSum lens ≤ 2 ^ 15) {s c l : Nat} (hc : codeOf lens s = some c)
    (hl : lens[s]? = some l) (bits : List Bool) (hb : l ≤ bits.length)
    (hv : bitsValue (bits.take l) = c) :
    ∀ (rest pre : List Bool), pre ++ rest = bits → pre.length < l →
      decodeFrom (Code.ofLens lens) pre.length (bitsValue pre) rest = .ok (s, l) := by
  have hl15 : l ≤ 15 := hmax l (List.mem_of_getElem? hl)
  intro rest
  induction rest with
  | nil => intro pre hpre hlt; rw [List.append_nil] at hpre; subst hpre; omega
  | cons b rest ih =>
    intro pre hpre hlt
    have hval : bitsValue (pre ++ [b]) = bitsValue (bits.take (pre.length + 1)) := by
      rw [← hpre, List.take_length_add_append]; rfl
    have h15 : ¬ 15 ≤ pre.length := by omega
    rcases Nat.lt_or_ge (pre.length + 1) l with hshort | hlong
    · -- No shorter code matches: it would be a prefix of `s`'s code.
      have hnone : (Code.ofLens lens).entries.find?
          (fun x => x.2.1 == pre.length + 1 && x.2.2 == bitsValue (pre ++ [b])) = none := by
        rw [List.find?_eq_none]
        rintro ⟨t, lt, kt⟩ hmem hp
        simp only [Bool.and_eq_true, beq_iff_eq] at hp
        obtain ⟨rfl, rfl⟩ := hp
        have hm := mem_entries.mp hmem
        have hts : t ≠ s := by
          rintro rfl; rw [hl] at hm; have := hm.2; cases this; omega
        apply prefixFree hmax hk hts hm.1 hm.2 hc hl
        refine ⟨by omega, ?_⟩
        rw [hval, ← hv, bitsValue_take_div (k := pre.length + 1) (n := l) (by omega) hb]
      rw [bitsValue_snoc] at hnone
      rw [decodeFrom_cons_none _ h15 hnone, ← bitsValue_snoc]
      have := ih (pre ++ [b]) (by simp [← hpre]) (by simp; omega)
      simpa using this
    · -- At `s`'s length, `s` matches, and no other symbol does.
      have hlen : pre.length + 1 = l := by omega
      have hcv : bitsValue (pre ++ [b]) = c := by rw [hval, hlen, hv]
      cases hf : (Code.ofLens lens).entries.find?
          (fun x => x.2.1 == pre.length + 1 && x.2.2 == 2 * bitsValue pre + bitOf b) with
      | none =>
        exfalso
        have := List.find?_eq_none.mp hf (s, l, c) (mem_entries.mpr ⟨hc, hl⟩)
        rw [← bitsValue_snoc] at this
        simp [hlen, hcv] at this
      | some e =>
        obtain ⟨t, lt, kt⟩ := e
        rw [decodeFrom_cons_some _ h15 hf]
        rw [← bitsValue_snoc] at hf
        obtain ⟨he1, he2, hec, hel⟩ := find?_entries_some hf
        simp only at he1 he2 hec hel
        subst he1 he2
        have hts : t = s := Classical.byContradiction fun hts => by
          apply prefixFree hmax hk hts hec hel hc hl
          refine ⟨by omega, ?_⟩
          rw [hlen, Nat.sub_self, Nat.pow_zero, Nat.div_one, hcv]
        subst hts
        rw [hlen]

/-- If the lengths aren't oversubscribed and the bits begin with symbol `s`'s code,
    `decodeFrom` returns `s` and consumes exactly the code's length. -/
theorem decodeFrom_ofLens {lens : List Nat} (hmax : ∀ l ∈ lens, l ≤ 15)
    (hk : kraftSum lens ≤ 2 ^ 15) {s c l : Nat} (hc : codeOf lens s = some c)
    (hl : lens[s]? = some l) {bits : List Bool} (hb : l ≤ bits.length)
    (hv : bitsValue (bits.take l) = c) :
    decodeFrom (Code.ofLens lens) 0 0 bits = .ok (s, l) := by
  have hl0 : l ≠ 0 := by
    obtain ⟨l', hl', h0, _⟩ := codeOf_eq_some hc; rw [hl] at hl'; cases hl'; exact h0
  simpa [bitsValue] using
    decodeFrom_ofLens_aux hmax hk hc hl bits hb hv bits [] (by simp) (by simp; omega)

/-- `decodeSymbol` in a decoding step: under the same assumptions as `decodeFrom_ofLens`, it
    returns `s` and moves past exactly its code. -/
theorem decodeSymbol_ofLens {lens : List Nat} (hmax : ∀ l ∈ lens, l ≤ 15)
    (hk : kraftSum lens ≤ 2 ^ 15) {s c l : Nat} (hc : codeOf lens s = some c)
    (hl : lens[s]? = some l) (r : Reader) (hb : l ≤ r.bits.length)
    (hv : bitsValue (r.bits.take l) = c) :
    (decodeSymbol (Code.ofLens lens)).run r =
      .ok (s, { bits := r.bits.drop l, pos := r.pos + l }) := by
  simp [decodeSymbol, decodeFrom_ofLens hmax hk hc hl hb hv, StateT.run, bind, StateT.bind,
    get, getThe, MonadStateOf.get, StateT.get, set, StateT.set, pure, StateT.pure, Except.pure,
    Except.bind]

end Deflate.Proofs
