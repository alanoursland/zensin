/- Deflate.Proofs.WellFormedCodes: the decoder reads every symbol with a well-formed code.

   Copyright (c) 2026 Alan Oursland. MIT License, see LICENSE at the repository root.
   Written from the definitions in specs/Deflate; see specs/Deflate/README.md. -/
import Deflate.Proofs.Lengths

/-!
The decoder takes its way of reading a symbol as a parameter, a `SymbolReader`, and `inflate`
uses `huffman`, which reads with `decodeSymbol`. If another reader agrees with `huffman` on
every well-formed code, the decoder gives the same result with it, on every input
(`blocks_wellFormed`, `inflateAfter_wellFormed`). So what `decodeSymbol` does with a code that
isn't well formed never affects `inflate`: every symbol is read with a code that the
prefix-code theorems cover.
-/

namespace Deflate.Proofs

open Deflate

/-- `sr` reads symbols as `decodeSymbol` does, at least for well-formed codes. -/
def Agrees (sr : SymbolReader) : Prop :=
  ∀ c, WellFormed c → sr.read c = decodeSymbol c

/-- Two decoders that differ only after a step, where the step ensures what makes them
    agree, are the same. -/
theorem bind_congr_ensures {α β : Type} {x : Decoder α} {Q : α → Prop} {f g : α → Decoder β}
    (hx : Ensures x Q) (h : ∀ a, Q a → f a = g a) : x >>= f = x >>= g := by
  funext r
  change (x >>= f).run r = (x >>= g).run r
  rw [run_bind, run_bind]
  split
  · rename_i a r' hr
    rw [h a (hx r a r' hr)]
  · rfl

theorem huffman_read : huffman.read = decodeSymbol := rfl

section
variable {sr : SymbolReader} (h : Agrees sr)
include h

theorem lengthDistance_agrees {dist : Code} (hd : WellFormed dist) (out : Array UInt8)
    (sym : Nat) : lengthDistance sr dist out sym = lengthDistance huffman dist out sym := by
  unfold lengthDistance
  rw [h dist hd, huffman_read]

set_option maxRecDepth 2048 in
theorem compressedData_agrees {lit dist : Code} (hl : WellFormed lit) (hd : WellFormed dist)
    (out : Array UInt8) (r : Reader) :
    compressedData sr lit dist out r = compressedData huffman lit dist out r := by
  have e : (sr.read lit).run r = (huffman.read lit).run r := by rw [h lit hl]; rfl
  rw [compressedData, compressedData]
  cases hx : (huffman.read lit).run r with
  | error err =>
    have hx' : (sr.read lit).run r = .error err := e.trans hx
    split <;> rename_i hs <;> rw [hx'] at hs <;> cases hs
    rfl
  | ok p =>
    obtain ⟨sym, r₁⟩ := p
    have h₁ := huffman.readsSome lit r sym r₁ hx
    have hx' : (sr.read lit).run r = .ok (sym, r₁) := e.trans hx
    split <;> rename_i hs <;> rw [hx'] at hs <;> cases hs
    split
    · exact compressedData_agrees hl hd _ r₁
    · split
      · rfl
      · rw [lengthDistance_agrees h hd]
        cases hy : (lengthDistance huffman dist out sym).run r₁ with
        | error err => simp only []
        | ok q =>
          obtain ⟨out', r₂⟩ := q
          have h₂ := lengthDistance_reads huffman dist out sym r₁ out' r₂ hy
          exact compressedData_agrees hl hd out' r₂
termination_by r.bits.length
decreasing_by
  · assumption
  · omega

theorem codeLengths_agrees {clCode : Code} (hc : WellFormed clCode) :
    ∀ (n : Nat) (prev : Option Nat) (value owed : Nat),
      codeLengths sr clCode prev n value owed = codeLengths huffman clCode prev n value owed
  | 0, _, _, 0 => rfl
  | 0, _, _, _ + 1 => rfl
  | n + 1, _, value, owed + 1 => by
    simp only [codeLengths, codeLengths_agrees hc n]
  | n + 1, prev, value, 0 => by
    simp only [codeLengths, codeLengths_agrees hc n, h clCode hc, huffman_read]

theorem dynamicCodes_agrees : dynamicCodes sr = dynamicCodes huffman := by
  unfold dynamicCodes
  refine congrArg (readBits 5 >>= ·) (funext fun _ => ?_)
  refine congrArg (readBits 5 >>= ·) (funext fun _ => ?_)
  refine congrArg (readBits 4 >>= ·) (funext fun _ => ?_)
  split
  · rfl
  · split
    · rfl
    · refine bind_congr_ensures (codeLengthCode_wellFormed _) fun clCode hc => ?_
      rw [codeLengths_agrees h hc]

theorem blockData_agrees (out : Array UInt8) (btype : Nat) :
    blockData sr out btype = blockData huffman out btype := by
  unfold blockData
  split
  · rfl
  · funext r
    exact compressedData_agrees h fixedLiteral_wellFormed fixedDistance_wellFormed out r
  · rw [dynamicCodes_agrees h]
    refine bind_congr_ensures (dynamicCodes_wellFormed huffman) fun codes hcodes => ?_
    obtain ⟨lit, dist⟩ := codes
    funext r
    exact compressedData_agrees h hcodes.1 hcodes.2 out r
  · rfl

theorem block_agrees (out : Array UInt8) : block sr out = block huffman out := by
  simp only [block, blockData_agrees h]

/-- The block loop gives the same result with any reader that agrees with `decodeSymbol` on
    well-formed codes. -/
theorem blocks_wellFormed (out : Array UInt8) (r : Reader) :
    blocks sr out r = blocks huffman out r := by
  rw [blocks, blocks]
  have e : (block sr out).run r = (block huffman out).run r := by rw [block_agrees h]
  cases hx : (block huffman out).run r with
  | error err =>
    have hx' : (block sr out).run r = .error err := e.trans hx
    split <;> rename_i hs <;> rw [hx'] at hs <;> cases hs
    rfl
  | ok p =>
    obtain ⟨⟨final, out'⟩, r'⟩ := p
    have h₁ := block_readsSome huffman out r _ r' hx
    have hx' : (block sr out).run r = .ok ((final, out'), r') := e.trans hx
    split <;> rename_i hs <;> rw [hx'] at hs <;> cases hs
    split
    · rfl
    · exact blocks_wellFormed out' r'
termination_by r.bits.length

/-- `inflateAfter`, and so `inflate` and `Zlib.decompress`, give the same result with any
    reader that agrees with `decodeSymbol` on well-formed codes. So no symbol is ever read
    with a code that isn't well formed. -/
theorem inflateAfter_wellFormed (history input : List UInt8) :
    inflateAfter history input =
      match blocks sr history.toArray { bits := bitsOf input, pos := 0 } with
      | .ok (out, r) =>
        .ok { output := out.toList.drop history.length, consumed := (r.pos + 7) / 8 }
      | .error e => .error e := by
  rw [inflateAfter, blocks_wellFormed h]
  rfl

end

end Deflate.Proofs
