/- Deflate.Proofs.Completeness: whatever the rules in Relation.lean derive, `inflate` decodes.

   Copyright (c) 2026 Alan Oursland. MIT License, see LICENSE at the repository root.
   Written from the definitions in specs/Deflate; see specs/Deflate/README.md. -/
import Deflate.Proofs.Soundness
import Deflate.Proofs.Lengths

namespace Deflate.Proofs

open Deflate _root_.Deflate.Relation

/-- On any input that starts with the bits `w`, `d` succeeds with `a` and reads exactly `w`. -/
def Parses {α : Type} (d : Decoder α) (w : List Bool) (a : α) : Prop :=
  ∀ r rest, r.bits = w ++ rest → d.run r = .ok (a, { bits := rest, pos := r.pos + w.length })

theorem Parses.pure {α : Type} (a : α) : Parses (Pure.pure a : Decoder α) [] a := by
  intro r rest h
  obtain ⟨bits, pos⟩ := r
  simp only [List.nil_append] at h
  subst h
  rfl

theorem Parses.cast {α : Type} {d : Decoder α} {w w' : List Bool} {a a' : α}
    (h : Parses d w a) (hw : w = w') (ha : a = a') : Parses d w' a' := by
  subst hw ha; exact h

theorem Parses.bind_run {α β : Type} {x : Decoder α} {f : α → Decoder β} {w : List Bool} {a : α}
    (hx : Parses x w a) {r : Reader} {rest : List Bool} (h : r.bits = w ++ rest) :
    (x >>= f).run r = (f a).run { bits := rest, pos := r.pos + w.length } := by
  rw [run_bind, hx r rest h]

theorem Parses.bind {α β : Type} {x : Decoder α} {f : α → Decoder β} {w₁ w₂ : List Bool}
    {a : α} {b : β} (hx : Parses x w₁ a) (hf : Parses (f a) w₂ b) :
    Parses (x >>= f) (w₁ ++ w₂) b := by
  intro r rest h
  rw [hx.bind_run (rest := w₂ ++ rest) (by rw [h, List.append_assoc]), hf _ rest rfl]
  simp [Nat.add_assoc]

theorem ite_of_not {α : Type} {c : Prop} [Decidable c] {a b : α} (h : ¬c) :
    (if c then a else b) = b := by simp [h]

theorem ite_of_pos {α : Type} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by simp [h]

/-! ## Bits -/

theorem readBit_parses (b : Bool) : Parses readBit [b] b := by
  intro r rest h
  obtain ⟨bits, pos⟩ := r
  simp only [List.cons_append, List.nil_append] at h
  subst h
  rfl

theorem readBits_parses : ∀ (n v : Nat), v < 2 ^ n → Parses (readBits n) (lsbBits n v) v
  | 0, v, h => by
    have : v = 0 := by simpa using h
    subst this
    exact Parses.pure 0
  | n + 1, v, h => by
    have hlt : v / 2 < 2 ^ n := by rw [Nat.pow_succ] at h; omega
    have hv : (if v.testBit 0 then 1 else 0) + 2 * (v / 2) = v := by
      rcases Nat.mod_two_eq_zero_or_one v with h0 | h0 <;> simp [Nat.testBit_zero, h0] <;> omega
    intro r rest hr
    rw [lsbBits_succ] at hr
    unfold readBits
    rw [(readBit_parses (v.testBit 0)).bind_run (rest := lsbBits n (v / 2) ++ rest)
      (by rw [hr]; rfl),
      (readBits_parses n (v / 2) hlt).bind_run (rest := rest) rfl]
    show Except.ok (_, _) = _
    rw [hv]
    simp only [length_lsbBits, List.length_cons, List.length_nil]
    congr 3
    omega

theorem lsbBits_inj {n a b : Nat} (h : lsbBits n a = lsbBits n b) (ha : a < 2 ^ n)
    (hb : b < 2 ^ n) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < n
  · have := congrArg (fun l => l[i]?) h
    simpa [lsbBits, hi] using this
  · have hle : 2 ^ n ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]

theorem bitsValue_msbBits {n c : Nat} (h : c < 2 ^ n) : bitsValue (msbBits n c) = c := by
  have hl : (msbBits n c).length = n := by simp [msbBits, length_lsbBits]
  have h1 := lsbBits_bitsValue n (msbBits n c) hl
  simp only [msbBits, List.reverse_reverse] at h1
  have h2 := bitsValue_lt (msbBits n c)
  rw [hl] at h2
  exact lsbBits_inj h1 h2 h

/-! ## Symbols -/

/-- Lengths whose code the prefix-code theorems cover. -/
def GoodLens (lens : List Nat) : Prop := (∀ l ∈ lens, l ≤ 15) ∧ kraftSum lens ≤ 2 ^ 15

theorem huffman_parses {lens : List Nat} (hg : GoodLens lens) {s : Nat} {w : List Bool}
    (hc : CodeWord lens s w) : Parses (huffman.read (Code.ofLens lens)) w s := by
  obtain ⟨c, hcode, hl, hw⟩ := hc
  intro r rest h
  have hlt := codeOf_lt_pow hg.1 hg.2 hcode hl
  have hv : bitsValue w = c := by rw [hw]; exact bitsValue_msbBits (by simpa using hlt)
  show (decodeSymbol (Code.ofLens lens)).run r = _
  rw [decodeSymbol_ofLens hg.1 hg.2 hcode hl r (by rw [h]; simp)
    (by rw [h]; simpa using hv)]
  simp [h]

theorem readRangeValue_parses {rg : Range} {value : Nat} {bits : List Bool}
    (h : RangeValue rg value bits) : Parses (readRangeValue rg) bits value := by
  obtain ⟨v, hv, rfl, rfl⟩ := h
  intro r rest h
  unfold readRangeValue
  rw [(readBits_parses _ _ hv).bind_run (rest := rest) h]
  rfl

/-- The output of a copy, as `copyMatch` builds it. -/
def copyArr (out : Array UInt8) (distance length : Nat) : Array UInt8 :=
  (List.range length).foldl (fun o i => o.push o[out.size - distance + i]!) out

theorem lengthDistance_parses {dl : List Nat} (hdl : GoodLens dl) {out : Array UInt8}
    {sym : Nat} {lr : Range} {length : Nat} {lbits : List Bool} {d : Nat} {dw : List Bool}
    {dr : Range} {distance : Nat} {dbits : List Bool}
    (hlr : lengthRanges[sym - 257]? = some lr) (hl : RangeValue lr length lbits)
    (hd : CodeWord dl d dw) (hdr : distanceRanges[d]? = some dr)
    (hv : RangeValue dr distance dbits) (hdist : distance ≤ out.size) :
    Parses (lengthDistance huffman (Code.ofLens dl) out sym) (lbits ++ dw ++ dbits)
      (copyArr out distance length) := by
  intro r rest h
  unfold lengthDistance
  simp only [hlr]
  rw [(readRangeValue_parses hl).bind_run (rest := dw ++ dbits ++ rest) (by rw [h]; simp)]
  rw [(huffman_parses hdl hd).bind_run (rest := dbits ++ rest) (by simp)]
  simp only [hdr]
  rw [(readRangeValue_parses hv).bind_run (rest := rest) rfl]
  simp [copyMatch, Nat.not_lt.mpr hdist, copyArr, Nat.add_assoc, StateT.run_pure]
  rfl

set_option maxRecDepth 2048 in
theorem compressedData_parses {ll dl : List Nat} (hll : GoodLens ll) (hdl : GoodLens dl)
    {o : List UInt8} {w : List Bool} {o' : List UInt8} (hs : Symbols ll dl o w o') :
    ∀ (out : Array UInt8), out.toList = o → ∀ r rest, r.bits = w ++ rest →
      compressedData huffman (Code.ofLens ll) (Code.ofLens dl) out r =
        .ok (o'.toArray, { bits := rest, pos := r.pos + w.length }) := by
  induction hs with
  | endOfBlock hc =>
    intro out hout r rest h
    have hr := huffman_parses hll hc r rest h
    rw [compressedData]
    split
    · rename_i he; rw [hr] at he; cases he
    · rename_i sym r₁ he
      rw [hr] at he
      cases he
      subst hout
      simp
  | @literal out₀ w rest₁ o' b hb hc _ ih =>
    intro out hout r rest h
    have hr := huffman_parses hll hc r (rest₁ ++ rest) (by rw [h, List.append_assoc])
    rw [compressedData]
    split
    · rename_i he; rw [hr] at he; cases he
    · rename_i sym r₁ he
      rw [hr] at he
      cases he
      simp only [hb, ite_true]
      rw [ih (out.push b.toUInt8) (by simp [hout]) _ rest rfl]
      simp [Nat.add_assoc]
  | @copy out₀ w lr length lbits dw dr distance dbits rest₁ o' s d hc hlr h257 hl hd hdr hv hdist
      _ ih =>
    intro out hout r rest h
    subst hout
    have hr := huffman_parses hll hc r (lbits ++ dw ++ dbits ++ rest₁ ++ rest)
      (by rw [h]; simp)
    have hld := lengthDistance_parses hdl hlr hl hd hdr hv (by simpa using hdist)
      { bits := lbits ++ dw ++ dbits ++ rest₁ ++ rest, pos := r.pos + w.length } (rest₁ ++ rest)
      (by simp)
    rw [compressedData]
    split
    · rename_i he; rw [hr] at he; cases he
    · rename_i sym r₁ he
      rw [hr] at he
      cases he
      have h1 : ¬ s < 256 := by omega
      have h2 : (s == 256) = false := by simp; omega
      simp only [h1, h2, ite_false, Bool.false_eq_true]
      split
      · rename_i he'; rw [hld] at he'; cases he'
      · rename_i out' r₂ he'
        rw [hld] at he'
        cases he'
        rw [copyArr, ih _ (copy_foldl out distance (by simpa using hdist) length).1 _ rest rfl]
        simp [Nat.add_assoc]

theorem compressedData_parses' {ll dl : List Nat} (hll : GoodLens ll) (hdl : GoodLens dl)
    {o : List UInt8} {w : List Bool} {o' : List UInt8} (hs : Symbols ll dl o w o')
    (out : Array UInt8) (hout : out.toList = o) (r : Reader) (rest : List Bool)
    (h : r.bits = w ++ rest) :
    StateT.run (compressedData huffman (Code.ofLens ll) (Code.ofLens dl) out) r =
      .ok (o'.toArray, { bits := rest, pos := r.pos + w.length }) :=
  compressedData_parses hll hdl hs out hout r rest h

/-! ## Code lengths -/

theorem kraftSum_filter (lens : List Nat) : kraftSum (lens.filter (· != 0)) = kraftSum lens := by
  induction lens with
  | nil => rfl
  | cons l ls ih =>
    simp only [kraftSum] at ih ⊢
    by_cases h : l = 0 <;> simp [h, ih]

/-- Every set of lengths that `allowedLengths` allows has a Kraft sum of at most 2^15. -/
theorem allowedLengths_kraftSum {a : Alphabet} {lens : List Nat}
    (h : allowedLengths a lens = true) : kraftSum lens ≤ 2 ^ 15 := by
  cases a <;> simp only [allowedLengths, Bool.or_eq_true, beq_iff_eq, Bool.false_eq_true,
    or_false] at h
  · exact Nat.le_of_eq h
  · rcases h with h | h
    · exact Nat.le_of_eq h
    · rw [← kraftSum_filter, h]; decide
  · rcases h with h | h | h
    · exact Nat.le_of_eq h
    · rw [← kraftSum_filter, h]; decide
    · rw [← kraftSum_filter, h]; decide

theorem LengthSeq.le_15 {cl : List Nat} {prev : Option Nat} {lens : List Nat} {w : List Bool}
    (hs : LengthSeq cl prev lens w) : (∀ p, prev = some p → p ≤ 15) → ∀ l ∈ lens, l ≤ 15 := by
  induction hs with
  | nil => intro _; simp
  | length n hn _ _ ih =>
    intro _ l hl
    rcases List.mem_cons.mp hl with rfl | hl
    · omega
    · exact ih (by intro p hp; cases hp; omega) l hl
  | repeatPrevious p v _ _ _ ih =>
    intro hp l hl
    rcases List.mem_append.mp hl with hl | hl
    · rw [(List.mem_replicate.mp hl).2]; exact hp p rfl
    · exact ih hp l hl
  | zeros v _ _ _ ih =>
    intro _ l hl
    rcases List.mem_append.mp hl with hl | hl
    · rw [(List.mem_replicate.mp hl).2]; omega
    · exact ih (by intro p hp; cases hp; omega) l hl
  | manyZeros v _ _ _ ih =>
    intro _ l hl
    rcases List.mem_append.mp hl with hl | hl
    · rw [(List.mem_replicate.mp hl).2]; omega
    · exact ih (by intro p hp; cases hp; omega) l hl

theorem LengthSeq.eq_nil {cl : List Nat} {prev : Option Nat} {lens : List Nat} {w : List Bool}
    (hs : LengthSeq cl prev lens w) (h : lens = []) : w = [] := by
  cases hs <;> simp_all

theorem repeatOf16_parses (p v : Nat) (hv : v < 4) :
    Parses (repeatOf (some p) 16) (lsbBits 2 v) (p, 3 + v) := by
  intro r rest h
  show (do pure (p, 3 + (← readBits 2)) : Decoder (Nat × Nat)).run r = _
  rw [(readBits_parses 2 v hv).bind_run h]
  rfl

theorem repeatOf17_parses (prev : Option Nat) (v : Nat) (hv : v < 8) :
    Parses (repeatOf prev 17) (lsbBits 3 v) (0, 3 + v) := by
  intro r rest h
  show (do pure (0, 3 + (← readBits 3)) : Decoder (Nat × Nat)).run r = _
  rw [(readBits_parses 3 v hv).bind_run h]
  rfl

theorem repeatOf18_parses (prev : Option Nat) (v : Nat) (hv : v < 128) :
    Parses (repeatOf prev 18) (lsbBits 7 v) (0, 11 + v) := by
  intro r rest h
  show (do pure (0, 11 + (← readBits 7)) : Decoder (Nat × Nat)).run r = _
  rw [(readBits_parses 7 v hv).bind_run h]
  rfl

theorem codeLengths_parses (cl : List Nat) (hcl : GoodLens cl) :
    ∀ (n : Nat) (prev : Option Nat) (value owed : Nat) (lens : List Nat) (w : List Bool),
      LengthSeq cl (if owed = 0 then prev else some value) lens w →
      (List.replicate owed value ++ lens).length = n →
      Parses (codeLengths huffman (Code.ofLens cl) prev n value owed) w
        (List.replicate owed value ++ lens)
  | 0, prev, value, owed, lens, w, hs, hn => by
    simp only [List.length_append, List.length_replicate, Nat.add_eq_zero_iff,
      List.length_eq_zero_iff] at hn
    obtain ⟨rfl, rfl⟩ := hn
    rw [LengthSeq.eq_nil hs rfl]
    exact Parses.pure _
  | n + 1, prev, value, owed + 1, lens, w, hs, hn => by
    simp only [Nat.add_one_ne_zero, ite_false] at hs
    have hs' : LengthSeq cl (if owed = 0 then some value else some value) lens w := by
      split <;> exact hs
    intro r rest h
    unfold codeLengths
    rw [(codeLengths_parses cl hcl n (some value) value owed lens w hs'
      (by simp at hn ⊢; omega)).bind_run h]
    simp only [List.replicate_succ, List.cons_append]
    rfl
  | n + 1, prev, value, 0, lens, w, hs, hn => by
    simp only [ite_true, List.replicate_zero, List.nil_append] at hs hn ⊢
    intro r rest h
    unfold codeLengths
    cases hs with
    | nil => simp at hn
    | @length _ cw lens' w' sym hsym hc hseq =>
      rw [(huffman_parses hcl hc).bind_run (rest := w' ++ rest) (by rw [h, List.append_assoc])]
      simp only [hsym, ite_true]
      rw [(codeLengths_parses cl hcl n (some sym) 0 0 lens' w' (by simpa using hseq)
        (by simp at hn ⊢; omega)).bind_run (rest := rest) rfl]
      show Except.ok _ = _
      simp [Nat.add_assoc]
    | @repeatPrevious cw lens' w' p v hc hv hseq =>
      rw [(huffman_parses hcl hc).bind_run (rest := lsbBits 2 v ++ w' ++ rest) (by rw [h]; simp)]
      rw [ite_of_not (by decide)]
      rw [(repeatOf16_parses p v hv).bind_run (rest := w' ++ rest) (by simp)]
      dsimp only
      rw [(codeLengths_parses cl hcl n (some p) p (3 + v - 1) lens' w' (by split <;> exact hseq)
        (by simp at hn ⊢; omega)).bind_run (rest := rest) rfl]
      show Except.ok _ = _
      have hr : List.replicate (3 + v) p = p :: List.replicate (3 + v - 1) p := by
        rw [show 3 + v = (3 + v - 1) + 1 by omega, List.replicate_succ]; simp
      rw [hr]
      simp [Nat.add_assoc]
    | @zeros _ cw lens' w' v hc hv hseq =>
      rw [(huffman_parses hcl hc).bind_run (rest := lsbBits 3 v ++ w' ++ rest) (by rw [h]; simp)]
      rw [ite_of_not (by decide)]
      rw [(repeatOf17_parses prev v hv).bind_run (rest := w' ++ rest) (by simp)]
      dsimp only
      rw [(codeLengths_parses cl hcl n (some 0) 0 (3 + v - 1) lens' w' (by split <;> exact hseq)
        (by simp at hn ⊢; omega)).bind_run (rest := rest) rfl]
      show Except.ok _ = _
      have hr : List.replicate (3 + v) 0 = 0 :: List.replicate (3 + v - 1) 0 := by
        rw [show 3 + v = (3 + v - 1) + 1 by omega, List.replicate_succ]; simp
      rw [hr]
      simp [Nat.add_assoc]
    | @manyZeros _ cw lens' w' v hc hv hseq =>
      rw [(huffman_parses hcl hc).bind_run (rest := lsbBits 7 v ++ w' ++ rest) (by rw [h]; simp)]
      rw [ite_of_not (by decide)]
      rw [(repeatOf18_parses prev v hv).bind_run (rest := w' ++ rest) (by simp)]
      dsimp only
      rw [(codeLengths_parses cl hcl n (some 0) 0 (11 + v - 1) lens' w' (by split <;> exact hseq)
        (by simp at hn ⊢; omega)).bind_run (rest := rest) rfl]
      show Except.ok _ = _
      have hr : List.replicate (11 + v) 0 = 0 :: List.replicate (11 + v - 1) 0 := by
        rw [show 11 + v = (11 + v - 1) + 1 by omega, List.replicate_succ]; simp
      rw [hr]
      simp [Nat.add_assoc]

/-! ## Dynamic headers -/

theorem codeLengthLengths_parses : ∀ (order vals : List Nat) (lens : Array Nat),
    vals.length = order.length → (∀ v ∈ vals, v < 8) →
    Parses (codeLengthLengths lens order) (vals.flatMap (lsbBits 3))
      ((order.zip vals).foldl (fun a sv => a.set! sv.1 sv.2) lens)
  | [], [], lens, _, _ => Parses.pure lens
  | [], _ :: _, _, h, _ => by simp at h
  | _ :: _, [], _, h, _ => by simp at h
  | sym :: order, v :: vals, lens, h, h8 => by
    intro r rest hr
    unfold codeLengthLengths
    rw [(readBits_parses 3 v (h8 v (by simp))).bind_run
      (rest := vals.flatMap (lsbBits 3) ++ rest) (by rw [hr]; simp)]
    rw [codeLengthLengths_parses order vals _ (by simpa using h)
      (fun x hx => h8 x (by simp [hx])) _ rest rfl]
    simp [Nat.add_assoc]

theorem toList_foldl_set (ps : List (Nat × Nat)) : ∀ (lens : Array Nat),
    (ps.foldl (fun a sv => a.set! sv.1 sv.2) lens).toList =
      ps.foldl (fun l sv => l.set sv.1 sv.2) lens.toList := by
  induction ps with
  | nil => intro; rfl
  | cons p ps ih =>
    intro lens
    simp only [List.foldl_cons]
    rw [ih]
    simp

theorem mem_foldl_set {P : Nat → Prop} : ∀ (ps : List (Nat × Nat)) (l : List Nat),
    (∀ x ∈ l, P x) → (∀ sv ∈ ps, P sv.2) →
    ∀ x ∈ ps.foldl (fun l sv => l.set sv.1 sv.2) l, P x
  | [], _, hl, _ => hl
  | p :: ps, l, hl, hp => mem_foldl_set ps _
      (fun x hx => by
        rcases List.mem_or_eq_of_mem_set hx with hx | rfl
        · exact hl x hx
        · exact hp p (by simp))
      (fun sv h => hp sv (by simp [h]))

theorem clLensOf_le {vals : List Nat} (h8 : ∀ v ∈ vals, v < 8) : ∀ l ∈ clLensOf vals, l ≤ 15 :=
  mem_foldl_set _ _ (fun x hx => by rw [(List.mem_replicate.mp hx).2]; omega)
    (fun ⟨_, v⟩ h => by have := h8 v (List.of_mem_zip h).2; simp; omega)

theorem checkedCode_parses {a : Alphabet} {lens : List Nat} (h : allowedLengths a lens = true) :
    Parses (checkedCode a lens) [] (Code.ofLens lens) := by
  unfold checkedCode
  rw [ite_of_not (Nat.not_lt.mpr (allowedLengths_kraftSum h)), ite_of_pos h]
  exact Parses.pure _

theorem codeLengthCode_parses {vals : List Nat} (h19 : vals.length ≤ 19)
    (h8 : ∀ v ∈ vals, v < 8) (hal : allowedLengths .codeLength (clLensOf vals) = true) :
    Parses (codeLengthCode vals.length) (vals.flatMap (lsbBits 3))
      (Code.ofLens (clLensOf vals)) := by
  intro r rest h
  unfold codeLengthCode
  have hlen : vals.length = (codeLengthOrder.take vals.length).length := by
    simp [show codeLengthOrder.length = 19 from rfl]; omega
  rw [(codeLengthLengths_parses _ vals _ hlen h8).bind_run h]
  have hcl : (((codeLengthOrder.take vals.length).zip vals).foldl
      (fun a sv => a.set! sv.1 sv.2) (Array.replicate 19 0)).toList = clLensOf vals := by
    rw [toList_foldl_set, zip_take_of_length_le _ _ _ (Nat.le_refl _), clLensOf]
    simp
  rw [hcl, checkedCode_parses hal _ rest rfl]
  simp

theorem header_good {ll dl : List Nat} {w : List Bool} (hh : Header ll dl w) :
    GoodLens ll ∧ GoodLens dl := by
  cases hh with
  | @mk vals lens seq nlit ndist _ _ _ _ _ _ _ _ hseq _ hll hdl =>
    have hle := LengthSeq.le_15 hseq (by intro p hp; cases hp)
    exact ⟨⟨fun l hl => hle l (List.mem_of_mem_take hl), allowedLengths_kraftSum hll⟩,
      ⟨fun l hl => hle l (List.mem_of_mem_drop hl), allowedLengths_kraftSum hdl⟩⟩

theorem dynamicCodes_parses {ll dl : List Nat} {hbits : List Bool} (hh : Header ll dl hbits) :
    Parses (dynamicCodes huffman) hbits (Code.ofLens ll, Code.ofLens dl) := by
  cases hh with
  | @mk vals lens seq nlit ndist h1 h2 h3 h4 h5 h6 h8 hal hseq hlen hll hdl =>
    have hcl : GoodLens (clLensOf vals) := ⟨clLensOf_le h8, allowedLengths_kraftSum hal⟩
    intro r rest h
    unfold dynamicCodes
    rw [(readBits_parses 5 (nlit - 257) (by omega)).bind_run
      (rest := lsbBits 5 (ndist - 1) ++ lsbBits 4 (vals.length - 4) ++
        vals.flatMap (lsbBits 3) ++ seq ++ rest) (by rw [h]; simp only [List.append_assoc])]
    dsimp only
    rw [(readBits_parses 5 (ndist - 1) (by omega)).bind_run
      (rest := lsbBits 4 (vals.length - 4) ++ vals.flatMap (lsbBits 3) ++ seq ++ rest)
      (by simp only [List.append_assoc])]
    dsimp only
    rw [(readBits_parses 4 (vals.length - 4) (by omega)).bind_run
      (rest := vals.flatMap (lsbBits 3) ++ seq ++ rest) (by simp only [List.append_assoc])]
    dsimp only
    rw [show nlit - 257 + 257 = nlit by omega, show ndist - 1 + 1 = ndist by omega,
      show vals.length - 4 + 4 = vals.length by omega, ite_of_not (by omega), ite_of_not (by omega)]
    rw [(codeLengthCode_parses h6 h8 hal).bind_run (rest := seq ++ rest)
      (by simp only [List.append_assoc])]
    rw [(codeLengths_parses (clLensOf vals) hcl (nlit + ndist) none 0 0 lens seq
      (by simpa using hseq) (by simpa using hlen)).bind_run (rest := rest) rfl]
    simp only [List.replicate_zero, List.nil_append]
    rw [(checkedCode_parses hll).bind_run (rest := rest) rfl,
      (checkedCode_parses hdl).bind_run (rest := rest) rfl]
    show Except.ok _ = _
    simp [length_lsbBits] <;> omega

/-! ## Blocks -/

theorem readBytes_parses : ∀ (data : List UInt8) (out : Array UInt8),
    Parses (readBytes out data.length) (data.flatMap (fun b => lsbBits 8 b.toNat))
      (out ++ data.toArray)
  | [], out => (Parses.pure out).cast rfl (by simp)
  | b :: data, out => by
    intro r rest h
    show (readBytes out (data.length + 1)).run r = _
    unfold readBytes
    rw [(readBits_parses 8 b.toNat (by have := b.toNat_lt; simpa using this)).bind_run
      (rest := data.flatMap (fun b => lsbBits 8 b.toNat) ++ rest) (by rw [h]; simp)]
    rw [readBytes_parses data _ _ rest rfl]
    simp [Nat.add_assoc]

theorem storedBlock_parses {pos : Nat} {pad : List Bool} {data : List UInt8}
    (hpad : pad.length = (8 - (pos + 3) % 8) % 8) (out : Array UInt8) (r : Reader)
    (rest : List Bool) (hp : r.pos = pos + 3)
    (h : r.bits = pad ++ (lsbBits 16 data.length ++ lsbBits 16 (65535 - data.length) ++
      data.flatMap (fun b => lsbBits 8 b.toNat) ++ rest)) (hd : data.length < 65536) :
    (storedBlock out).run r = .ok (out ++ data.toArray, { bits := rest, pos := r.pos +
      (pad ++ lsbBits 16 data.length ++ lsbBits 16 (65535 - data.length) ++
        data.flatMap (fun b => lsbBits 8 b.toNat)).length }) := by
  unfold storedBlock
  have hskip : (8 - r.pos % 8) % 8 = pad.length := by rw [hp, hpad]
  have hs : skipToByte.run r = .ok ((), Reader.mk (lsbBits 16 data.length ++
      lsbBits 16 (65535 - data.length) ++ data.flatMap (fun b => lsbBits 8 b.toNat) ++ rest)
      (r.pos + pad.length)) := by
    simp [skipToByte, hskip, h]
    rfl
  rw [run_bind, hs]
  dsimp only
  rw [(readBits_parses 16 data.length (by omega)).bind_run
    (rest := lsbBits 16 (65535 - data.length) ++ data.flatMap (fun b => lsbBits 8 b.toNat) ++
      rest) (by simp only [List.append_assoc])]
  rw [(readBits_parses 16 (65535 - data.length) (by omega)).bind_run
    (rest := data.flatMap (fun b => lsbBits 8 b.toNat) ++ rest) (by simp only [List.append_assoc])]
  rw [ite_of_not (by simp)]
  rw [readBytes_parses data out _ rest rfl]
  simp [length_lsbBits] <;> omega

theorem lsbBits_bool (b : Bool) : lsbBits 1 (if b then 1 else 0) = [b] := by cases b <;> rfl

theorem block_parses {pos : Nat} {final : Bool} {o : List UInt8} {w : List Bool}
    {o' : List UInt8} (hb : Block pos final o w o') :
    ∀ (out : Array UInt8), out.toList = o → ∀ r rest, r.pos = pos → r.bits = w ++ rest →
      (block huffman out).run r =
        .ok ((final, o'.toArray), { bits := rest, pos := r.pos + w.length }) := by
  have hfinal : ((if final then 1 else 0) == 1) = final := by cases final <;> rfl
  cases hb with
  | stored data hpad hd =>
    rename_i pad
    intro out hout r rest hp h
    subst hout
    unfold block
    rw [(readBits_parses 1 (if final then 1 else 0) (by split <;> decide)).bind_run
      (rest := [false, false] ++ (pad ++ (lsbBits 16 data.length ++
        lsbBits 16 (65535 - data.length) ++ data.flatMap (fun b => lsbBits 8 b.toNat) ++ rest)))
      (by rw [h, lsbBits_bool]; simp)]
    rw [(readBits_parses 2 0 (by decide)).bind_run (rest := pad ++ (lsbBits 16 data.length ++
        lsbBits 16 (65535 - data.length) ++ data.flatMap (fun b => lsbBits 8 b.toNat) ++ rest))
      rfl]
    rw [run_bind]
    simp only [blockData]
    rw [storedBlock_parses hpad out _ rest (by simp [length_lsbBits, hp]) rfl hd]
    show Except.ok _ = _
    rw [hfinal]
    simp [length_lsbBits] <;> omega
  | fixed hs =>
    rename_i bits
    intro out hout r rest hp h
    unfold block
    rw [(readBits_parses 1 (if final then 1 else 0) (by split <;> decide)).bind_run
      (rest := [true, false] ++ (bits ++ rest)) (by rw [h, lsbBits_bool]; simp)]
    rw [(readBits_parses 2 1 (by decide)).bind_run (rest := bits ++ rest) rfl]
    rw [run_bind]
    simp only [blockData]
    rw [compressedData_parses' ⟨by decide +kernel, by decide +kernel⟩
        ⟨by decide +kernel, by decide +kernel⟩ hs out hout _ rest rfl]
    show Except.ok _ = _
    rw [hfinal]
    simp [length_lsbBits] <;> omega
  | dynamic hh hs =>
    rename_i lit dist hbits bits
    intro out hout r rest hp h
    obtain ⟨hll, hdl⟩ := header_good hh
    unfold block
    rw [(readBits_parses 1 (if final then 1 else 0) (by split <;> decide)).bind_run
      (rest := [false, true] ++ (hbits ++ bits ++ rest)) (by rw [h, lsbBits_bool]; simp)]
    rw [(readBits_parses 2 2 (by decide)).bind_run (rest := hbits ++ bits ++ rest) rfl]
    rw [run_bind]
    simp only [blockData]
    rw [(dynamicCodes_parses hh).bind_run (rest := bits ++ rest) (by simp)]
    dsimp only
    rw [compressedData_parses' hll hdl hs out hout _ rest rfl]
    show Except.ok _ = _
    rw [hfinal]
    simp [length_lsbBits] <;> omega

theorem blocks_parses {pos : Nat} {o : List UInt8} {w : List Bool} {o' : List UInt8}
    (hb : Blocks pos o w o') :
    ∀ (out : Array UInt8), out.toList = o → ∀ r rest, r.pos = pos → r.bits = w ++ rest →
      blocks huffman out r = .ok (o'.toArray, { bits := rest, pos := r.pos + w.length }) := by
  induction hb with
  | last hB =>
    intro out hout r rest hp h
    have hr := block_parses hB out hout r rest hp h
    rw [blocks]
    split
    · rename_i he; rw [hr] at he; cases he
    · rename_i final out' r' he
      rw [hr] at he
      cases he
      rfl
  | @more pos o bits o₁ rest₁ o'' hB _ ih =>
    intro out hout r rest hp h
    have hr := block_parses hB out hout r (rest₁ ++ rest) hp (by rw [h, List.append_assoc])
    rw [blocks]
    split
    · rename_i he; rw [hr] at he; cases he
    · rename_i final out' r' he
      rw [hr] at he
      cases he
      simp only [Bool.false_eq_true, ite_false]
      rw [ih _ (by simp) _ rest (by simp [hp]) rfl]
      simp [Nat.add_assoc]

/-- Completeness: whatever the rules derive, `inflateAfter` decodes, with the same output and
    the same number of bytes consumed. -/
theorem inflateAfter_complete {history input output : List UInt8} {consumed : Nat}
    (h : Decodes history input output consumed) :
    inflateAfter history input = .ok { output := output, consumed := consumed } := by
  obtain ⟨bits, rest, out, hb, hBs, rfl, rfl⟩ := h
  unfold inflateAfter
  rw [blocks_parses hBs history.toArray (by simp) { bits := bitsOf input, pos := 0 } rest rfl hb]
  simp

/-- The rules and the decoder define the same thing. -/
theorem inflateAfter_iff (history input : List UInt8) (d : Decoded) :
    inflateAfter history input = .ok d ↔ Decodes history input d.output d.consumed :=
  ⟨inflateAfter_sound history input d, fun h => by rw [inflateAfter_complete h]⟩

theorem inflate_iff (input : List UInt8) (d : Decoded) :
    inflate input = .ok d ↔ Decodes [] input d.output d.consumed :=
  inflateAfter_iff [] input d

/-- The rules derive at most one output and one `consumed` for a stream. -/
theorem decodes_unique {history input o o' : List UInt8} {c c' : Nat}
    (h : Decodes history input o c) (h' : Decodes history input o' c') : o = o' ∧ c = c' := by
  have e := (inflateAfter_complete h).symm.trans (inflateAfter_complete h')
  simp only [Except.ok.injEq, Decoded.mk.injEq] at e
  exact e

/-- When `inflateAfter` rejects a stream, the rules derive nothing for it. -/
theorem not_decodes_of_error {history input : List UInt8} {e : Error}
    (he : inflateAfter history input = .error e) (output : List UInt8) (consumed : Nat) :
    ¬ Decodes history input output consumed := by
  intro h
  rw [inflateAfter_complete h] at he
  cases he

/-- Bytes after a stream don't change what it decodes to, or how many bytes it takes up. -/
theorem inflateAfter_append (history input extra : List UInt8) (d : Decoded)
    (h : inflateAfter history input = .ok d) :
    inflateAfter history (input ++ extra) = .ok d := by
  obtain ⟨bits, rest, out, hb, hBs, ho, hc⟩ := inflateAfter_sound history input d h
  have hd : d = { output := d.output, consumed := d.consumed } := rfl
  rw [hd]
  refine inflateAfter_complete ⟨bits, rest ++ bitsOf extra, out, ?_, hBs, ho, hc⟩
  simp [bitsOf, List.flatMap_append] at hb ⊢
  rw [hb, List.append_assoc]

end Deflate.Proofs
