/- Deflate.Proofs.ZlibAgreement: `Zlib.decompress` accepts exactly the zlib streams that the
   rules in ZlibRelation.lean derive, with the same output and the same length.

   Copyright (c) 2026 Alan Oursland. MIT License, see LICENSE at the repository root.
   Written from the definitions in specs/Deflate; see specs/Deflate/README.md. -/
import Deflate.Zlib
import Deflate.ZlibRelation
import Deflate.Proofs.Completeness

namespace Deflate.Proofs

open Deflate Deflate.Zlib Deflate.Zlib.Relation

theorem presetDictionary_sound {dictionary : Option (List UInt8)} {fd : Bool}
    {rest history body : List UInt8}
    (h : presetDictionary dictionary fd rest = .ok (history, body)) :
    ∃ dictid, rest = dictid ++ body ∧ Preset dictionary fd dictid history := by
  unfold presetDictionary at h
  cases fd with
  | false =>
    simp only [Bool.not_false, ite_true, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨[], rfl, Preset.none⟩
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ite_false] at h
    split at h
    · cases h
    · rename_i hlen
      split at h
      · cases h
      · rename_i dict
        split at h
        · cases h
        · rename_i hck
          simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          refine ⟨rest.take 4, (List.take_append_drop 4 rest).symm,
            Preset.some (by simp; omega) (by simpa using hck)⟩

theorem presetDictionary_complete {dictionary : Option (List UInt8)} {fd : Bool}
    {dictid history : List UInt8} (h : Preset dictionary fd dictid history)
    (body : List UInt8) :
    presetDictionary dictionary fd (dictid ++ body) = .ok (history, body) := by
  cases h with
  | none => rfl
  | some hl hck =>
    unfold presetDictionary
    simp [hl, hck]

/-- Soundness: whatever `decompress` accepts, the rules derive, with the same output and the
    same number of bytes consumed. -/
theorem decompress_sound {dictionary : Option (List UInt8)} {input : List UInt8}
    {d : Decompressed} (h : decompress dictionary input = .ok d) :
    Zlib.Relation.Decodes dictionary input d.output d.consumed := by
  unfold decompress at h
  split at h
  · rename_i cmf flg rest
    split at h
    · cases h
    rename_i hc
    dsimp only at h
    split at h
    · cases h
    rename_i hm
    split at h
    · cases h
    rename_i hw
    split at h
    · cases h
    rename_i history body hp
    split at h
    · cases h
    rename_i d' hd
    split at h
    · cases h
    rename_i hlen
    split at h
    · cases h
    rename_i hck
    cases h
    obtain ⟨dictid, rfl, hpre⟩ := presetDictionary_sound hp
    refine ⟨cmf, flg, dictid, history, body, d'.consumed, (body.drop d'.consumed).take 4,
      (body.drop d'.consumed).drop 4, rfl, ⟨?_, ?_, ?_⟩, hpre,
      (inflateAfter_iff history body d').mp hd, (List.take_append_drop 4 _).symm, ?_, ?_, ?_⟩
    · simp at hm; exact hm
    · simp at hw; omega
    · simp at hc; exact hc
    · simp at hlen ⊢; omega
    · simpa using hck
    · simp; omega
  · cases h

/-- Completeness: whatever the rules derive, `decompress` accepts, with the same output and
    the same number of bytes consumed. -/
theorem decompress_complete {dictionary : Option (List UInt8)} {input output : List UInt8}
    {consumed : Nat} (h : Zlib.Relation.Decodes dictionary input output consumed) :
    decompress dictionary input = .ok { output := output, consumed := consumed } := by
  obtain ⟨cmf, flg, dictid, history, data, c, check, rest, rfl, hv, hp, hd, hdrop, hcl, hck,
    rfl⟩ := h
  have hi := inflateAfter_complete hd
  have hpd := presetDictionary_complete hp data
  unfold fdict at hpd
  unfold decompress
  simp only [hv.check, hv.method, bne_self_eq_false, Bool.false_eq_true, ite_false,
    show ¬ cmf.toNat / 16 > 7 from Nat.not_lt.mpr hv.window, hpd, hi, hdrop]
  have hc4 : (check ++ rest).take 4 = check := by simp [← hcl]
  simp only [List.length_append, hcl, hc4, hck, bne_self_eq_false, Bool.false_eq_true,
    ite_false]
  rw [ite_of_not (by omega)]
  simp only [Except.ok.injEq, Decompressed.mk.injEq, true_and, List.length_cons,
    List.length_append]
  omega

/-- The rules and the decoder define the same zlib streams. -/
theorem decompress_iff (dictionary : Option (List UInt8)) (input : List UInt8)
    (d : Decompressed) :
    decompress dictionary input = .ok d ↔ Zlib.Relation.Decodes dictionary input d.output d.consumed :=
  ⟨decompress_sound, fun h => by rw [decompress_complete h]⟩

end Deflate.Proofs
