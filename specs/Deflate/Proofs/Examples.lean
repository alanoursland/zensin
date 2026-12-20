/- Deflate.Proofs.Examples: RFC 1951's worked examples of decoding, checked against the
   specification.

   Copyright (c) 2026 Alan Oursland. MIT License, see LICENSE at the repository root.
   Written from the definitions in specs/Deflate; see specs/Deflate/README.md. -/
import Deflate.Inflate
import Deflate.Relation

namespace Deflate.Proofs

open Deflate

/-- A code-length code for the example: symbol 8 has code 0, symbol 16 has code 10, and
    symbol 17 has code 11. -/
def exampleCodeLengthCode : Code :=
  Code.ofLens ((List.range 19).map fun s => if s = 8 then 1 else if s = 16 || s = 17 then 2 else 0)

/-- §3.2.7: "Codes 8, 16 (+2 bits 11), 16 (+2 bits 10) will expand to 12 code lengths of 8
    (1 + 6 + 5)". The RFC writes the extra bits as numbers, most-significant bit first, so
    11 is 3 and 10 is 2; in the stream they are least-significant bit first (§3.1.1). -/
theorem codeLengths_example :
    (match (codeLengths huffman exampleCodeLengthCode none 12 0 0).run
        { bits := [false] ++ [true, false] ++ [true, true] ++ [true, false] ++ [false, true],
          pos := 0 } with
      | .ok (lens, r) => lens == List.replicate 12 8 && r.bits.isEmpty
      | .error _ => false) = true := by
  decide

open _root_.Deflate.Relation in
/-- A stored block with "abc" satisfies the rules: BFINAL 1, BTYPE 00, five bits of padding,
    LEN 3 and NLEN 65532. -/
theorem decodes_stored_example :
    Decodes [] [0x01, 0x03, 0x00, 0xFC, 0xFF, 97, 98, 99] [97, 98, 99] 8 := by
  have hb := Block.stored (pos := 0) (final := true) (out := [])
    (pad := [false, false, false, false, false]) [97, 98, 99] (by decide) (by decide)
  refine ⟨_, [], _, ?_, Blocks.last hb, rfl, rfl⟩
  decide

open _root_.Deflate.Relation in
/-- §3.2.3's example in a fixed block: "if the last 2 bytes decoded have values X and Y, a
    string reference with <length = 5, distance = 2> adds X,Y,X,Y,X to the output stream".
    The stream is X, Y, length symbol 259 (length 5), distance symbol 1 (distance 2), and
    end-of-block. -/
theorem decodes_overlap_example :
    Decodes [] [139, 136, 4, 67, 0] [88, 89, 88, 89, 88, 89, 88] 5 := by
  have cw : ∀ s n c, codeOf fixedLiteralLengths s = some c → fixedLiteralLengths[s]? = some n →
      CodeWord fixedLiteralLengths s (msbBits n c) := fun s n c hc hn =>
    ⟨c, hc, by simpa [msbBits, lsbBits] using hn, by simp [msbBits, lsbBits]⟩
  have sym := Symbols.literal (dist := fixedDistanceLengths) (out := []) 88 (by decide)
    (cw 88 8 136 (by decide +kernel) (by decide +kernel)) <|
    Symbols.literal 89 (by decide) (cw 89 8 137 (by decide +kernel) (by decide +kernel)) <|
    Symbols.copy (lr := ⟨0, 5, 5⟩) (dr := ⟨0, 2, 2⟩) (length := 5) (distance := 2)
      (lbits := []) (dbits := []) 259 1
      (cw 259 7 3 (by decide +kernel) (by decide +kernel)) rfl (by decide)
      ⟨0, by decide, rfl, rfl⟩
      (dw := msbBits 5 1) ⟨1, by decide +kernel, by decide +kernel, rfl⟩ rfl
      ⟨0, by decide, rfl, rfl⟩
      (by decide) <|
    Symbols.endOfBlock (cw 256 7 0 (by decide +kernel) (by decide +kernel))
  refine ⟨_, [false, false], _, ?_, Blocks.last (Block.fixed (pos := 0) sym), ?_, rfl⟩
  · decide
  · decide

end Deflate.Proofs
