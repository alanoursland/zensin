/- Deflate.Proofs.Soundness: whatever `inflate` decodes, the rules in Relation.lean derive.

   Copyright (c) 2026 Alan Oursland. MIT License, see LICENSE at the repository root.
   Written from the definitions in specs/Deflate; see specs/Deflate/README.md. -/
import Deflate.Inflate
import Deflate.Relation
import Deflate.Proofs.PrefixCode

namespace Deflate.Proofs

open Deflate _root_.Deflate.Relation

/-- When `d` succeeds, it has read some bits `w` from the front of the input and advanced the
    position by as many, and `P` holds of the position it started at, its result, and `w`. -/
def Spells {α : Type} (d : Decoder α) (P : Nat → α → List Bool → Prop) : Prop :=
  ∀ r a r', d.run r = .ok (a, r') →
    ∃ w, r.bits = w ++ r'.bits ∧ r'.pos = r.pos + w.length ∧ P r.pos a w

theorem Spells.pure {α : Type} (a : α) :
    Spells (Pure.pure a : Decoder α) fun _ b w => b = a ∧ w = [] := by
  intro r b r' h
  simp only [StateT.run_pure] at h
  cases h
  exact ⟨[], by simp, by simp, rfl, rfl⟩

theorem Spells.fail {α : Type} {P : Nat → α → List Bool → Prop} (e : Error) :
    Spells (Deflate.fail e : Decoder α) P := by
  intro r b r' h; cases h

theorem Spells.mono {α : Type} {d : Decoder α} {P Q : Nat → α → List Bool → Prop}
    (hd : Spells d P) (h : ∀ pos a w, P pos a w → Q pos a w) : Spells d Q := by
  intro r a r' hr
  obtain ⟨w, hb, hp, hP⟩ := hd r a r' hr
  exact ⟨w, hb, hp, h _ _ _ hP⟩

theorem Spells.bind {α β : Type} {x : Decoder α} {f : α → Decoder β}
    {Q : Nat → α → List Bool → Prop} {R : α → Nat → β → List Bool → Prop}
    (hx : Spells x Q) (hf : ∀ a, Spells (f a) (R a)) :
    Spells (x >>= f) fun pos b w =>
      ∃ a w₁ w₂, w = w₁ ++ w₂ ∧ Q pos a w₁ ∧ R a (pos + w₁.length) b w₂ := by
  intro r b r' h
  rw [run_bind] at h
  split at h
  · rename_i a r₁ h₁
    obtain ⟨w₁, hb₁, hp₁, hQ⟩ := hx r a r₁ h₁
    obtain ⟨w₂, hb₂, hp₂, hR⟩ := hf a r₁ b r' h
    refine ⟨w₁ ++ w₂, by rw [hb₁, hb₂, List.append_assoc], by rw [hp₂, hp₁]; simp; omega,
      a, w₁, w₂, rfl, hQ, hp₁ ▸ hR⟩
  · cases h

/-! ## Bits -/

theorem lsbBits_zero (v : Nat) : lsbBits 0 v = [] := rfl

theorem lsbBits_succ (n v : Nat) : lsbBits (n + 1) v = v.testBit 0 :: lsbBits n (v / 2) := by
  simp only [lsbBits, List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp [Nat.testBit_succ]

theorem lsbBits_bit (n : Nat) (b : Bool) (h : Nat) :
    lsbBits (n + 1) ((if b then 1 else 0) + 2 * h) = b :: lsbBits n h := by
  rw [lsbBits_succ]
  congr 1
  · cases b <;> simp [Nat.testBit_zero] <;> omega
  · congr 1; cases b <;> simp <;> omega

theorem length_lsbBits (n v : Nat) : (lsbBits n v).length = n := by simp [lsbBits]

theorem readBit_spells : Spells readBit fun _ b w => w = [b] := by
  intro r b r' h
  simp only [readBit, run_bind, StateT.run_get, Deflate.fail] at h
  obtain ⟨bits, pos⟩ := r
  cases bits with
  | nil => cases h
  | cons x xs =>
    simp at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨[x], rfl, rfl, rfl⟩

theorem readBits_spells : ∀ n, Spells (readBits n) fun _ v w => v < 2 ^ n ∧ w = lsbBits n v
  | 0 => (Spells.pure 0).mono fun _ _ _ ⟨ha, hw⟩ => ⟨by simp [ha], by simp [hw, lsbBits_zero]⟩
  | n + 1 => by
    unfold readBits
    refine (readBit_spells.bind fun low => (readBits_spells n).bind fun high =>
      Spells.pure _).mono ?_
    rintro pos v w ⟨low, w₁, w₂, rfl, rfl, high, w₃, w₄, rfl, ⟨hh, rfl⟩, rfl, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [Nat.pow_succ]; split <;> omega
    · rw [lsbBits_bit]; simp

theorem lsbBits_bitsValue : ∀ (n : Nat) (w : List Bool), w.length = n →
    lsbBits n (bitsValue w) = w.reverse
  | 0, w, h => by rw [List.length_eq_zero_iff.mp h]; rfl
  | n + 1, w, h => by
    rcases List.eq_nil_or_concat w with rfl | ⟨xs, b, rfl⟩
    · simp at h
    · simp only [List.concat_eq_append] at *
      have h : xs.length = n := by simpa using h
      rw [bitsValue_snoc, show 2 * bitsValue xs + bitOf b = (if b then 1 else 0) + 2 * bitsValue xs
        by cases b <;> simp [bitOf] <;> omega, lsbBits_bit, lsbBits_bitsValue n xs h]
      simp

theorem msbBits_bitsValue (w : List Bool) : msbBits w.length (bitsValue w) = w := by
  simp [msbBits, lsbBits_bitsValue w.length w rfl]

/-! ## Symbols -/

theorem decodeSymbol_spells (lens : List Nat) :
    Spells (decodeSymbol (Code.ofLens lens)) fun _ s w => CodeWord lens s w := by
  intro r s r' h
  simp only [decodeSymbol] at h
  rw [run_bind] at h
  simp only [StateT.run_get, Pure.pure, Except.pure] at h
  split at h
  · rename_i s' n hd
    rw [run_bind] at h
    simp only [StateT.run_set, Pure.pure, Except.pure] at h
    cases h
    obtain ⟨hl, hn, hc⟩ := decodeFrom_sound hd
    have hlen : (r.bits.take n).length = n := by simp; omega
    refine ⟨r.bits.take n, by simp, by simp [hlen], bitsValue (r.bits.take n), hc,
      by rw [hlen]; exact hl, ?_⟩
    exact (msbBits_bitsValue _).symm
  · cases h

/-! ## Copies -/

theorem copy_foldl (out : Array UInt8) (d : Nat) (hd : d ≤ out.size) : ∀ n,
    ((List.range n).foldl (fun o i => o.push o[out.size - d + i]!) out).toList =
      copied out.toList d n ∧
    ((List.range n).foldl (fun o i => o.push o[out.size - d + i]!) out).size = out.size + n
  | 0 => ⟨rfl, rfl⟩
  | n + 1 => by
    obtain ⟨ih, hs⟩ := copy_foldl out d hd n
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, Array.toList_push, Array.size_push, copied]
    refine ⟨?_, by rw [hs]; omega⟩
    rw [ih]
    congr 2
    have hl : (copied out.toList d n).length = out.size + n := by
      rw [← ih, Array.length_toList, hs]
    rw [hl, show out.size + n - d = out.size - d + n by omega, getElem!_def, ← ih]
    simp only [List.getD_eq_getElem?_getD, Array.getElem?_toList]
    split <;> simp_all <;> rfl

theorem copyMatch_spells (out : Array UInt8) (d len : Nat) :
    Spells (copyMatch out d len) fun _ o w =>
      w = [] ∧ d ≤ out.size ∧ o.toList = copied out.toList d len := by
  unfold copyMatch
  split
  · exact Spells.fail _
  · rename_i hd
    refine (Spells.pure _).mono ?_
    rintro _ o w ⟨rfl, rfl⟩
    exact ⟨rfl, by omega, (copy_foldl out d (by omega) len).1⟩

theorem readRangeValue_spells (rg : Range) :
    Spells (readRangeValue rg) fun _ v w => RangeValue rg v w := by
  unfold readRangeValue
  refine ((readBits_spells _).bind fun _ => Spells.pure _).mono ?_
  rintro _ v w ⟨x, w₁, w₂, rfl, ⟨hx, rfl⟩, rfl, rfl⟩
  exact ⟨x, hx, rfl, by simp⟩

theorem lengthDistance_spells (dl : List Nat) (out : Array UInt8) (sym : Nat) :
    Spells (lengthDistance huffman (Code.ofLens dl) out sym) fun _ o w =>
      ∃ lr length lbits d dw dr distance dbits,
        lengthRanges[sym - 257]? = some lr ∧ RangeValue lr length lbits ∧
        CodeWord dl d dw ∧ distanceRanges[d]? = some dr ∧ RangeValue dr distance dbits ∧
        distance ≤ out.size ∧ w = lbits ++ dw ++ dbits ∧
        o.toList = copied out.toList distance length := by
  intro r o r' h
  unfold lengthDistance at h
  split at h
  · rename_i lr hlr
    rw [run_bind] at h
    split at h
    · rename_i length r₁ h₁
      obtain ⟨w₁, hb₁, hp₁, hl⟩ := readRangeValue_spells lr r length r₁ h₁
      rw [run_bind] at h
      split at h
      · rename_i d r₂ h₂
        obtain ⟨w₂, hb₂, hp₂, hd⟩ := decodeSymbol_spells dl r₁ d r₂ h₂
        split at h
        · rename_i dr hdr
          rw [run_bind] at h
          split at h
          · rename_i distance r₃ h₃
            obtain ⟨w₃, hb₃, hp₃, hv⟩ := readRangeValue_spells dr r₂ distance r₃ h₃
            obtain ⟨w₄, hb₄, hp₄, rfl, hdist, ho⟩ := copyMatch_spells out distance length r₃ o r' h
            refine ⟨w₁ ++ w₂ ++ w₃, ?_, ?_, lr, length, w₁, d, w₂, dr, distance, w₃, hlr, hl, hd,
              hdr, hv, hdist, rfl, ho⟩
            · rw [hb₁, hb₂, hb₃, hb₄]; simp
            · rw [hp₄, hp₃, hp₂, hp₁]; simp; omega
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h

set_option maxRecDepth 2048 in
theorem compressedData_sound (ll dl : List Nat) (out : Array UInt8) (r : Reader)
    (o : Array UInt8) (r' : Reader)
    (h : compressedData huffman (Code.ofLens ll) (Code.ofLens dl) out r = .ok (o, r')) :
    ∃ w, r.bits = w ++ r'.bits ∧ r'.pos = r.pos + w.length ∧
      Symbols ll dl out.toList w o.toList := by
  rw [compressedData] at h
  split at h
  · cases h
  · rename_i sym r₁ h₁
    have hlt := huffman.readsSome _ r sym r₁ h₁
    obtain ⟨w₁, hb₁, hp₁, hc⟩ := decodeSymbol_spells ll r sym r₁ h₁
    split at h
    · rename_i hs
      obtain ⟨w₂, hb₂, hp₂, hsym⟩ := compressedData_sound ll dl _ r₁ o r' h
      refine ⟨w₁ ++ w₂, by rw [hb₁, hb₂, List.append_assoc], by rw [hp₂, hp₁]; simp; omega, ?_⟩
      exact Symbols.literal sym hs hc (by simpa using hsym)
    · split at h
      · rename_i he
        cases h
        have : sym = 256 := by simpa using he
        subst this
        exact ⟨w₁, hb₁, hp₁, Symbols.endOfBlock hc⟩
      · rename_i hs he
        split at h
        · cases h
        · rename_i out' r₂ h₂
          have hle := lengthDistance_reads huffman _ out sym r₁ out' r₂ h₂
          obtain ⟨w₂, hb₂, hp₂, lr, length, lbits, d, dw, dr, distance, dbits, hlr, hl, hd, hdr,
            hv, hdist, rfl, ho⟩ := lengthDistance_spells dl out sym r₁ out' r₂ h₂
          obtain ⟨w₃, hb₃, hp₃, hsym⟩ := compressedData_sound ll dl out' r₂ o r' h
          refine ⟨w₁ ++ (lbits ++ dw ++ dbits) ++ w₃, ?_, ?_, ?_⟩
          · rw [hb₁, hb₂, hb₃]; simp
          · rw [hp₃, hp₂, hp₁]; simp; omega
          · have h257 : 257 ≤ sym := by simp at he; omega
            rw [ho] at hsym
            simpa [List.append_assoc] using
              Symbols.copy sym d hc hlr h257 hl hd hdr hv (by simpa using hdist) hsym
termination_by r.bits.length
decreasing_by
  · exact hlt
  · omega

/-! ## Dynamic headers -/

theorem codeWord_lt {lens : List Nat} {s : Nat} {w : List Bool} (h : CodeWord lens s w) :
    s < lens.length := by
  obtain ⟨c, _, hl, _⟩ := h
  exact (List.getElem?_eq_some_iff.mp hl).1

theorem repeatOf_spells (cl : List Nat) (prev : Option Nat) (sym : Nat) (h16 : 16 ≤ sym)
    (h19 : sym < 19) :
    Spells (repeatOf prev sym) fun _ vc w => 3 ≤ vc.2 ∧
      ∀ w₁ lens w₃, CodeWord cl sym w₁ → LengthSeq cl (some vc.1) lens w₃ →
        LengthSeq cl prev (List.replicate vc.2 vc.1 ++ lens) (w₁ ++ w ++ w₃) := by
  obtain rfl | rfl | rfl : sym = 16 ∨ sym = 17 ∨ sym = 18 := by omega
  · cases prev with
    | some p =>
      show Spells (do pure (p, 3 + (← readBits 2))) _
      refine ((readBits_spells 2).bind fun _ => Spells.pure _).mono ?_
      rintro _ vc w ⟨x, w₁, w₂, rfl, ⟨hx, rfl⟩, rfl, rfl⟩
      refine ⟨by simp, fun w₁ lens w₃ hc hs => ?_⟩
      simpa [List.append_assoc] using LengthSeq.repeatPrevious p x hc hx hs
    | none => exact Spells.fail _
  · show Spells (do pure (0, 3 + (← readBits 3))) _
    refine ((readBits_spells 3).bind fun _ => Spells.pure _).mono ?_
    rintro _ vc w ⟨x, w₁, w₂, rfl, ⟨hx, rfl⟩, rfl, rfl⟩
    refine ⟨by simp, fun w₁ lens w₃ hc hs => ?_⟩
    simpa [List.append_assoc] using LengthSeq.zeros (prev := prev) x hc hx hs
  · show Spells (do pure (0, 11 + (← readBits 7))) _
    refine ((readBits_spells 7).bind fun _ => Spells.pure _).mono ?_
    rintro _ vc w ⟨x, w₁, w₂, rfl, ⟨hx, rfl⟩, rfl, rfl⟩
    refine ⟨by omega, fun w₁ lens w₃ hc hs => ?_⟩
    simpa [List.append_assoc] using LengthSeq.manyZeros (prev := prev) x hc hx hs

theorem codeLengths_spells (cl : List Nat) (hcl : cl.length = 19) :
    ∀ (n : Nat) (prev : Option Nat) (value owed : Nat),
      Spells (codeLengths huffman (Code.ofLens cl) prev n value owed) fun _ lens w =>
        lens.length = n ∧ ∃ rest, lens = List.replicate owed value ++ rest ∧
          LengthSeq cl (if owed = 0 then prev else some value) rest w
  | 0, prev, value, 0 => by
    refine (Spells.pure _).mono ?_
    rintro _ lens w ⟨rfl, rfl⟩
    exact ⟨rfl, [], by simp, LengthSeq.nil⟩
  | 0, _, _, _ + 1 => Spells.fail _
  | n + 1, prev, value, owed + 1 => by
    unfold codeLengths
    refine ((codeLengths_spells cl hcl n _ value owed).bind fun _ => Spells.pure _).mono ?_
    rintro _ lens w ⟨rest, w₁, w₂, rfl, ⟨hlen, rest', rfl, hs⟩, rfl, rfl⟩
    refine ⟨by simp [hlen], rest', by simp [List.replicate_succ], ?_⟩
    simp only [List.append_nil, Nat.add_one_ne_zero, ite_false]
    split at hs <;> exact hs
  | n + 1, prev, value, 0 => by
    intro r lens r' h
    unfold codeLengths at h
    rw [run_bind] at h
    split at h
    · rename_i sym r₁ h₁
      obtain ⟨w₁, hb₁, hp₁, hc⟩ := decodeSymbol_spells cl r sym r₁ h₁
      have h19 : sym < 19 := hcl ▸ codeWord_lt hc
      split at h
      · rename_i hs
        rw [run_bind] at h
        split at h
        · rename_i rest r₂ h₂
          obtain ⟨w₂, hb₂, hp₂, hlen, rest', hr, hseq⟩ :=
            codeLengths_spells cl hcl n (some sym) 0 0 r₁ rest r₂ h₂
          simp only [Pure.pure] at h
          cases h
          refine ⟨w₁ ++ w₂, by rw [hb₁, hb₂]; simp, by rw [hp₂, hp₁]; simp; omega,
            by simp [hlen], sym :: rest, by simp, ?_⟩
          simp only [List.replicate_zero, List.nil_append, ite_true] at hr hseq ⊢
          subst hr
          exact LengthSeq.length sym hs hc hseq
        · cases h
      · rename_i hs
        rw [run_bind] at h
        split at h
        · rename_i vc r₂ h₂
          obtain ⟨v, c⟩ := vc
          obtain ⟨w₂, hb₂, hp₂, hc3, hmk⟩ :=
            repeatOf_spells cl prev sym (by omega) h19 r₁ (v, c) r₂ h₂
          rw [run_bind] at h
          split at h
          · rename_i rest r₃ h₃
            obtain ⟨w₃, hb₃, hp₃, hlen, rest', hr, hseq⟩ :=
              codeLengths_spells cl hcl n (some v) v (c - 1) r₂ rest r₃ h₃
            simp only [Pure.pure] at h
            cases h
            have hc1 : c - 1 ≠ 0 := by simp at hc3; omega
            simp only [hc1, ite_false] at hseq
            refine ⟨w₁ ++ w₂ ++ w₃, by rw [hb₁, hb₂, hb₃]; simp,
              by rw [hp₃, hp₂, hp₁]; simp; omega, by simp [hlen], v :: rest, by simp, ?_⟩
            simp only [ite_true]
            have := hmk w₁ rest' w₃ hc hseq
            rw [hr, ← List.cons_append, ← List.replicate_succ,
              show c - 1 + 1 = c by simp at hc3; omega]
            exact this
          · cases h
        · cases h
    · cases h

theorem run_bind_ok {α β : Type} {x : Decoder α} {f : α → Decoder β} {r : Reader} {b : β}
    {r' : Reader} (h : (x >>= f).run r = .ok (b, r')) :
    ∃ a r₁, x.run r = .ok (a, r₁) ∧ (f a).run r₁ = .ok (b, r') := by
  rw [run_bind] at h
  split at h
  · rename_i a r₁ h₁
    exact ⟨a, r₁, h₁, h⟩
  · cases h

/-- Setting the lengths of the symbols in `order` to `vals`, one after another. -/
theorem length_foldl_set (l : List Nat) (ps : List (Nat × Nat)) :
    (ps.foldl (fun l sv => l.set sv.1 sv.2) l).length = l.length := by
  induction ps generalizing l with
  | nil => rfl
  | cons p ps ih => simp [ih]

theorem length_clLensOf (vals : List Nat) : (clLensOf vals).length = 19 := by
  simp [clLensOf, length_foldl_set]

theorem zip_take_of_length_le {α β : Type} :
    ∀ (l : List α) (v : List β) (n : Nat), v.length ≤ n → (l.take n).zip v = l.zip v
  | [], _, _, _ => by simp
  | _ :: _, [], _, _ => by simp
  | _ :: _, _ :: _, 0, h => by simp at h
  | a :: l, b :: v, n + 1, h => by
    simp only [List.take_succ_cons, List.zip_cons_cons]
    rw [zip_take_of_length_le l v n (by simpa using h)]

theorem codeLengthLengths_spells : ∀ (order : List Nat) (lens : Array Nat),
    Spells (codeLengthLengths lens order) fun _ a w => ∃ vals : List Nat,
      vals.length = order.length ∧ (∀ v ∈ vals, v < 8) ∧ w = vals.flatMap (lsbBits 3) ∧
      a.toList = (order.zip vals).foldl (fun l sv => l.set sv.1 sv.2) lens.toList
  | [], lens => (Spells.pure _).mono fun _ a w ⟨ha, hw⟩ =>
      ⟨[], rfl, by simp, by simp [hw], by simp [ha]⟩
  | sym :: rest, lens => by
    unfold codeLengthLengths
    refine ((readBits_spells 3).bind fun v => codeLengthLengths_spells rest _).mono ?_
    rintro _ a w ⟨v, w₁, w₂, rfl, ⟨hv, rfl⟩, vals, hl, h8, rfl, ha⟩
    refine ⟨v :: vals, by simp [hl], ?_, by simp, ?_⟩
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · simpa using hv
      · exact h8 x hx
    · rw [ha]
      simp

theorem checkedCode_spells (a : Alphabet) (lens : List Nat) :
    Spells (checkedCode a lens) fun _ c w =>
      w = [] ∧ c = Code.ofLens lens ∧ allowedLengths a lens := by
  unfold checkedCode
  split
  · exact Spells.fail _
  · split
    · rename_i h
      exact (Spells.pure _).mono fun _ c w ⟨hc, hw⟩ => ⟨hw, hc, h⟩
    · exact Spells.fail _

theorem codeLengthCode_spells (hclen : Nat) (h19 : hclen ≤ 19) :
    Spells (codeLengthCode hclen) fun _ c w => ∃ vals : List Nat, vals.length = hclen ∧
      (∀ v ∈ vals, v < 8) ∧ w = vals.flatMap (lsbBits 3) ∧ c = Code.ofLens (clLensOf vals) ∧
      allowedLengths .codeLength (clLensOf vals) := by
  unfold codeLengthCode
  refine ((codeLengthLengths_spells _ _).bind fun _ => checkedCode_spells _ _).mono ?_
  rintro _ c w ⟨a, w₁, w₂, rfl, ⟨vals, hl, h8, rfl, ha⟩, rfl, rfl, hal⟩
  have h19' : codeLengthOrder.length = 19 := rfl
  have hl' : vals.length = hclen := by simp [h19'] at hl; omega
  have hcl : a.toList = clLensOf vals := by
    rw [ha, clLensOf, zip_take_of_length_le _ _ _ (by omega)]
    simp
  exact ⟨vals, hl', h8, by simp, by rw [hcl], by rw [← hcl]; exact hal⟩

theorem dynamicCodes_spells : Spells (dynamicCodes huffman) fun _ lc w =>
    ∃ ll dl, lc = (Code.ofLens ll, Code.ofLens dl) ∧ Header ll dl w := by
  intro r lc r' h
  unfold dynamicCodes at h
  obtain ⟨a, r₁, h₁, h⟩ := run_bind_ok h
  obtain ⟨b, r₂, h₂, h⟩ := run_bind_ok h
  obtain ⟨c, r₃, h₃, h⟩ := run_bind_ok h
  dsimp only at h
  split at h
  · cases h
  split at h
  · cases h
  rename_i hl hd
  obtain ⟨cl, r₄, h₄, h⟩ := run_bind_ok h
  obtain ⟨lens, r₅, h₅, h⟩ := run_bind_ok h
  obtain ⟨lit, r₆, h₆, h⟩ := run_bind_ok h
  obtain ⟨dist, r₇, h₇, h⟩ := run_bind_ok h
  simp only [StateT.run_pure] at h
  cases h
  obtain ⟨w₁, hb₁, hp₁, ha, rfl⟩ := readBits_spells 5 r a r₁ h₁
  obtain ⟨w₂, hb₂, hp₂, hb, rfl⟩ := readBits_spells 5 r₁ b r₂ h₂
  obtain ⟨w₃, hb₃, hp₃, hc, rfl⟩ := readBits_spells 4 r₂ c r₃ h₃
  obtain ⟨w₄, hb₄, hp₄, vals, hvl, h8, rfl, rfl, hal⟩ :=
    codeLengthCode_spells (c + 4) (by omega) r₃ cl r₄ h₄
  obtain ⟨w₅, hb₅, hp₅, hlen, rest, hr, hseq⟩ :=
    codeLengths_spells (clLensOf vals) (length_clLensOf vals) (a + 257 + (b + 1)) none 0 0
      r₄ lens r₅ h₅
  simp only [List.replicate_zero, List.nil_append, ite_true] at hr hseq
  subst hr
  obtain ⟨w₆, hb₆, hp₆, rfl, rfl, hlit⟩ := checkedCode_spells _ _ r₅ lit r₆ h₆
  obtain ⟨w₇, hb₇, hp₇, rfl, rfl, hdis⟩ := checkedCode_spells _ _ r₆ dist _ h₇
  refine ⟨lsbBits 5 a ++ lsbBits 5 b ++ lsbBits 4 c ++ vals.flatMap (lsbBits 3) ++ w₅, ?_, ?_,
    _, _, rfl, ?_⟩
  · rw [hb₁, hb₂, hb₃, hb₄, hb₅, hb₆, hb₇]; simp
  · rw [hp₇, hp₆, hp₅, hp₄, hp₃, hp₂, hp₁]; simp; omega
  · have := Header.mk (vals := vals) (a + 257) (b + 1) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) h8 hal hseq hlen hlit hdis
    have hv4 : vals.length - 4 = c := by omega
    simpa [hv4] using this

/-! ## Blocks -/

theorem readBytes_spells : ∀ (n : Nat) (out : Array UInt8),
    Spells (readBytes out n) fun _ a w => ∃ data : List UInt8, data.length = n ∧
      a.toList = out.toList ++ data ∧ w = data.flatMap (fun b => lsbBits 8 b.toNat)
  | 0, out => (Spells.pure _).mono fun _ a w ⟨ha, hw⟩ => ⟨[], rfl, by simp [ha], by simp [hw]⟩
  | n + 1, out => by
    unfold readBytes
    refine ((readBits_spells 8).bind fun _ => readBytes_spells n _).mono ?_
    rintro _ a w ⟨v, w₁, w₂, rfl, ⟨hv, rfl⟩, data, hl, ha, rfl⟩
    refine ⟨v.toUInt8 :: data, by simp [hl], by simp [ha], ?_⟩
    have : v.toUInt8.toNat = v := by simp; omega
    simp [this]

theorem storedBlock_sound (final : Bool) (out : Array UInt8) (r : Reader) (o : Array UInt8)
    (r' : Reader) (h : (storedBlock out).run r = .ok (o, r')) (pos : Nat) (hpos : r.pos = pos + 3) :
    ∃ w, r.bits = w ++ r'.bits ∧ r'.pos = r.pos + w.length ∧
      Block pos final out.toList ([final, false, false] ++ w) o.toList := by
  unfold storedBlock at h
  obtain ⟨u, r₁, h₁, h⟩ := run_bind_ok h
  obtain ⟨len, r₂, h₂, h⟩ := run_bind_ok h
  obtain ⟨nlen, r₃, h₃, h⟩ := run_bind_ok h
  split at h
  · cases h
  rename_i hn
  obtain ⟨w₄, hb₄, hp₄, data, hdl, ho, rfl⟩ := readBytes_spells len out r₃ o r' h
  obtain ⟨w₂, hb₂, hp₂, hlen, rfl⟩ := readBits_spells 16 r₁ len r₂ h₂
  obtain ⟨w₃, hb₃, hp₃, hnlen, rfl⟩ := readBits_spells 16 r₂ nlen r₃ h₃
  simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hn
  subst hn hdl
  simp [skipToByte] at h₁
  obtain ⟨-, rfl⟩ := h₁
  simp only at hb₂ hp₂
  have hskip : (8 - r.pos % 8) % 8 ≤ r.bits.length := by
    have := congrArg List.length hb₂
    simp [length_lsbBits] at this
    omega
  refine ⟨r.bits.take ((8 - r.pos % 8) % 8) ++ lsbBits 16 data.length ++
    lsbBits 16 (65535 - data.length) ++ data.flatMap (fun b => lsbBits 8 b.toNat), ?_, ?_, ?_⟩
  · calc r.bits = r.bits.take ((8 - r.pos % 8) % 8) ++ r.bits.drop ((8 - r.pos % 8) % 8) :=
          (List.take_append_drop _ _).symm
      _ = _ := by rw [hb₂, hb₃, hb₄]; simp
  · rw [hp₄, hp₃, hp₂]
    simp [length_lsbBits]
    omega
  · have := Block.stored (pos := pos) (final := final) (out := out.toList)
      (pad := r.bits.take ((8 - r.pos % 8) % 8)) data (by simp [hpos]; omega) (by omega)
    rw [ho]
    simpa [List.append_assoc] using this

theorem block_sound (out : Array UInt8) (r : Reader) (fo : Bool × Array UInt8) (r' : Reader)
    (h : (block huffman out).run r = .ok (fo, r')) :
    ∃ w, r.bits = w ++ r'.bits ∧ r'.pos = r.pos + w.length ∧
      Block r.pos fo.1 out.toList w fo.2.toList := by
  unfold block at h
  obtain ⟨f, r₁, h₁, h⟩ := run_bind_ok h
  obtain ⟨t, r₂, h₂, h⟩ := run_bind_ok h
  obtain ⟨o, r₃, h₃, h⟩ := run_bind_ok h
  simp only [StateT.run_pure] at h
  cases h
  obtain ⟨w₁, hb₁, hp₁, hf, rfl⟩ := readBits_spells 1 r f r₁ h₁
  obtain ⟨w₂, hb₂, hp₂, ht, rfl⟩ := readBits_spells 2 r₁ t r₂ h₂
  have hfb : lsbBits 1 f = [f == 1] := by
    obtain rfl | rfl : f = 0 ∨ f = 1 := by omega
    all_goals rfl
  rw [hfb] at hb₁ hp₁
  obtain rfl | rfl | rfl | rfl : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
  · obtain ⟨w, hb, hp, hB⟩ := storedBlock_sound (f == 1) out r₂ o _ h₃ r.pos
      (by rw [hp₂, hp₁]; simp [length_lsbBits])
    exact ⟨[f == 1, false, false] ++ w, by rw [hb₁, hb₂, hb]; rfl,
      by rw [hp, hp₂, hp₁]; simp [length_lsbBits]; omega, hB⟩
  · obtain ⟨w, hb, hp, hS⟩ := compressedData_sound _ _ out r₂ o _ h₃
    exact ⟨[f == 1, true, false] ++ w, by rw [hb₁, hb₂, hb]; rfl,
      by rw [hp, hp₂, hp₁]; simp [length_lsbBits]; omega, Block.fixed hS⟩
  · obtain ⟨lc, r₄, h₄, h₃⟩ := run_bind_ok h₃
    obtain ⟨w₄, hb₄, hp₄, ll, dl, rfl, hH⟩ := dynamicCodes_spells r₂ lc r₄ h₄
    obtain ⟨w, hb, hp, hS⟩ := compressedData_sound ll dl out r₄ o _ h₃
    exact ⟨[f == 1, false, true] ++ w₄ ++ w, by rw [hb₁, hb₂, hb₄, hb]; simp [show lsbBits 2 2 = [false, true] from rfl],
      by rw [hp, hp₄, hp₂, hp₁]; simp [length_lsbBits]; omega, Block.dynamic hH hS⟩
  · cases h₃

theorem blocks_sound (out : Array UInt8) (r : Reader) (o : Array UInt8) (r' : Reader)
    (h : blocks huffman out r = .ok (o, r')) :
    ∃ w, r.bits = w ++ r'.bits ∧ r'.pos = r.pos + w.length ∧
      Blocks r.pos out.toList w o.toList := by
  rw [blocks] at h
  split at h
  · cases h
  · rename_i final out' r₁ h₁
    have hlt := block_readsSome huffman out r _ r₁ h₁
    obtain ⟨w₁, hb₁, hp₁, hB⟩ := block_sound out r (final, out') r₁ h₁
    split at h
    · rename_i hf
      cases h
      subst hf
      exact ⟨w₁, hb₁, hp₁, Blocks.last hB⟩
    · rename_i hf
      obtain ⟨w₂, hb₂, hp₂, hBs⟩ := blocks_sound out' r₁ o r' h
      rw [hp₁] at hBs
      simp only [Bool.not_eq_true] at hf
      subst hf
      exact ⟨w₁ ++ w₂, by rw [hb₁, hb₂, List.append_assoc], by rw [hp₂, hp₁]; simp; omega,
        Blocks.more hB hBs⟩
termination_by r.bits.length
decreasing_by exact hlt

/-- Soundness: whatever `inflateAfter` decodes, the rules derive, with the same output and
    the same number of bytes consumed. -/
theorem inflateAfter_sound (history input : List UInt8) (d : Decoded)
    (h : inflateAfter history input = .ok d) : Decodes history input d.output d.consumed := by
  unfold inflateAfter at h
  split at h
  · rename_i out r hr
    cases h
    obtain ⟨w, hb, hp, hBs⟩ := blocks_sound _ _ out r hr
    exact ⟨w, r.bits, out.toList, hb, by simpa using hBs, rfl, by simp [hp]⟩
  · cases h

theorem inflate_sound (input : List UInt8) (d : Decoded) (h : inflate input = .ok d) :
    Decodes [] input d.output d.consumed :=
  inflateAfter_sound [] input d h

end Deflate.Proofs
