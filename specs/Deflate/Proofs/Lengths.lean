/- Deflate.Proofs.Lengths: every code the decoder builds has lengths of at most 15 and a
   Kraft sum of at most 2^15, so the prefix-code theorems apply to it.

   Copyright (c) 2026 Alan Oursland. MIT License, see LICENSE at the repository root.
   Written from the definitions in specs/Deflate; see specs/Deflate/README.md. -/
import Deflate.Inflate
import Deflate.Proofs.PrefixCode

/-!
# Every code the decoder builds is a prefix code

The prefix-code theorems in `PrefixCode.lean` hold for code lengths of at most 15 whose
Kraft sum is at most 2^15. This file proves that every code the decoder uses has such
lengths: the fixed codes, and the codes a dynamic block defines, including its code-length
code.
-/

namespace Deflate.Proofs

open Deflate

/-- `d` ensures `P`: whatever it gives, when it succeeds, satisfies `P`. -/
def Ensures {α : Type} (d : Decoder α) (P : α → Prop) : Prop :=
  ∀ r a r', d.run r = .ok (a, r') → P a

theorem Ensures.pure {α : Type} {P : α → Prop} {a : α} (h : P a) :
    Ensures (Pure.pure a : Decoder α) P := by
  intro r b r' hr
  simp only [StateT.run_pure] at hr
  cases hr; exact h

theorem Ensures.fail {α : Type} {P : α → Prop} (e : Error) :
    Ensures (Deflate.fail e : Decoder α) P := by
  intro r b r' h; cases h

theorem Ensures.bind {α β : Type} {x : Decoder α} {f : α → Decoder β} {Q : α → Prop}
    {P : β → Prop} (hx : Ensures x Q) (hf : ∀ a, Q a → Ensures (f a) P) :
    Ensures (x >>= f) P := by
  intro r b r' h
  rw [run_bind] at h
  split at h
  · rename_i a r₁ h₁
    exact hf a (hx r a r₁ h₁) r₁ b r' h
  · cases h

theorem Ensures.trivial {α : Type} (d : Decoder α) : Ensures d fun _ => True :=
  fun _ _ _ _ => True.intro

/-- A value read from `n` bits is less than 2^n. -/
theorem readBits_lt : ∀ n, Ensures (readBits n) (· < 2 ^ n)
  | 0 => Ensures.pure (by decide)
  | n + 1 => by
    unfold readBits
    refine (Ensures.trivial readBit).bind fun low _ => (readBits_lt n).bind fun high hh => ?_
    refine Ensures.pure ?_
    rw [Nat.pow_succ]
    split <;> omega

/-- A code whose lengths the prefix-code theorems cover. -/
def WellFormed (c : Code) : Prop :=
  ∃ lens, c = Code.ofLens lens ∧ (∀ l ∈ lens, l ≤ 15) ∧ kraftSum lens ≤ 2 ^ 15

theorem fixedLiteral_wellFormed : WellFormed (Code.ofLens fixedLiteralLengths) :=
  ⟨_, rfl, by decide +kernel, by decide +kernel⟩

theorem fixedDistance_wellFormed : WellFormed (Code.ofLens fixedDistanceLengths) :=
  ⟨_, rfl, by decide +kernel, by decide +kernel⟩

/-- `checkedCode` builds the code its lengths give, and only if their Kraft sum is at most
    2^15. -/
theorem checkedCode_wellFormed (a : Alphabet) {lens : List Nat} (hmax : ∀ l ∈ lens, l ≤ 15) :
    Ensures (checkedCode a lens) WellFormed := by
  unfold checkedCode
  split
  · exact Ensures.fail _
  · rename_i hk
    split
    · exact Ensures.pure ⟨lens, rfl, hmax, Nat.le_of_not_lt hk⟩
    · exact Ensures.fail _

/-- The code lengths of the code-length code are 3-bit values, at most 7. -/
theorem codeLengthLengths_le : ∀ (order : List Nat) (lens : Array Nat),
    (∀ l ∈ lens.toList, l ≤ 7) →
    Ensures (codeLengthLengths lens order) fun out => ∀ l ∈ out.toList, l ≤ 7
  | [], _, h => Ensures.pure h
  | sym :: rest, lens, h => by
    unfold codeLengthLengths
    refine (readBits_lt 3).bind fun v hv => codeLengthLengths_le rest _ ?_
    intro l hl
    simp only [Array.set!, Array.toList_setIfInBounds] at hl
    rcases List.mem_or_eq_of_mem_set hl with hl | rfl
    · exact h l hl
    · have : (2 : Nat) ^ 3 = 8 := rfl
      omega

/-- A repeat copies the previous length, or a zero. -/
theorem repeatOf_le (prev : Option Nat) (sym : Nat) (hp : ∀ p, prev = some p → p ≤ 15) :
    Ensures (repeatOf prev sym) fun vc => vc.1 ≤ 15 := by
  unfold repeatOf
  split
  · split
    · exact (Ensures.trivial _).bind fun _ _ => Ensures.pure (hp _ rfl)
    · exact Ensures.fail _
  · exact (Ensures.trivial _).bind fun _ _ => Ensures.pure (Nat.zero_le _)
  · exact (Ensures.trivial _).bind fun _ _ => Ensures.pure (Nat.zero_le _)

/-- Every code length that `codeLengths` gives is at most 15: it is a code-length symbol
    below 16, a repeat of an earlier one, or a zero. -/
theorem codeLengths_le (clCode : Code) :
    ∀ (n : Nat) (prev : Option Nat) (value owed : Nat),
      (∀ p, prev = some p → p ≤ 15) → value ≤ 15 →
      Ensures (codeLengths clCode prev n value owed) fun lens => ∀ l ∈ lens, l ≤ 15
  | 0, _, _, 0, _, _ => Ensures.pure (by simp)
  | 0, _, _, _ + 1, _, _ => Ensures.fail _
  | n + 1, _, value, owed + 1, _, hv => by
    unfold codeLengths
    refine (codeLengths_le clCode n _ value owed (by simp [hv]) hv).bind fun rest hr => ?_
    exact Ensures.pure (by simp only [List.mem_cons]; rintro l (rfl | hl) <;> simp_all)
  | n + 1, prev, value, 0, hp, hv => by
    unfold codeLengths
    refine (Ensures.trivial _).bind fun sym _ => ?_
    split
    · rename_i hs
      refine (codeLengths_le clCode n _ 0 0 (by simp; omega) (Nat.zero_le _)).bind
        fun rest hr => Ensures.pure ?_
      simp only [List.mem_cons]; rintro l (rfl | hl)
      · omega
      · exact hr l hl
    · refine (repeatOf_le prev sym hp).bind fun vc hvc => ?_
      obtain ⟨v, c⟩ := vc
      refine (codeLengths_le clCode n _ v (c - 1) (by simpa using hvc) hvc).bind
        fun rest hr => Ensures.pure ?_
      simp only [List.mem_cons]; rintro l (rfl | hl)
      · exact hvc
      · exact hr l hl

/-- The code-length code of a dynamic block is well formed, given the lengths it is read
    with. -/
theorem codeLengthCode_wellFormed (hclen : Nat) :
    Ensures (do
      let clLens ← codeLengthLengths (Array.replicate 19 0) (codeLengthOrder.take hclen)
      checkedCode .codeLength clLens.toList) WellFormed :=
  (codeLengthLengths_le _ _ (by simp)).bind fun _ h =>
    checkedCode_wellFormed _ fun l hl => Nat.le_trans (h l hl) (by decide)

/-- Both codes that a dynamic block defines are well formed. -/
theorem dynamicCodes_wellFormed :
    Ensures dynamicCodes fun c => WellFormed c.1 ∧ WellFormed c.2 := by
  unfold dynamicCodes
  refine (Ensures.trivial _).bind fun _ _ => (Ensures.trivial _).bind fun _ _ =>
    (Ensures.trivial _).bind fun _ _ => ?_
  split
  · exact Ensures.fail _
  · split
    · exact Ensures.fail _
    · refine (Ensures.trivial _).bind fun _ _ => (Ensures.trivial _).bind fun clCode _ => ?_
      refine (codeLengths_le clCode _ none 0 0 (by simp) (Nat.zero_le _)).bind
        fun lens hl => ?_
      refine (checkedCode_wellFormed _ fun l h => hl l (List.mem_of_mem_take h)).bind
        fun lit hlit => ?_
      refine (checkedCode_wellFormed _ fun l h => hl l (List.mem_of_mem_drop h)).bind
        fun dist hdist => ?_
      exact Ensures.pure ⟨hlit, hdist⟩

/-- For a well-formed code, every code word the decoder can be given decodes to its own
    symbol: the hypotheses of `decodeSymbol_ofLens`, discharged by `WellFormed`. Together
    with `fixedLiteral_wellFormed`, `fixedDistance_wellFormed`, `codeLengthCode_wellFormed`
    and `dynamicCodes_wellFormed`, this covers every code that `inflate` decodes with. -/
theorem WellFormed.decodeSymbol {c : Code} (hc : WellFormed c) :
    ∃ lens, c = Code.ofLens lens ∧
      ∀ {s code l : Nat}, codeOf lens s = some code → lens[s]? = some l →
        ∀ r : Reader, l ≤ r.bits.length → bitsValue (r.bits.take l) = code →
          (Deflate.decodeSymbol c).run r =
            .ok (s, { bits := r.bits.drop l, pos := r.pos + l }) := by
  obtain ⟨lens, rfl, hmax, hk⟩ := hc
  exact ⟨lens, rfl, fun hcode hl r hb hv => decodeSymbol_ofLens hmax hk hcode hl r hb hv⟩

end Deflate.Proofs
