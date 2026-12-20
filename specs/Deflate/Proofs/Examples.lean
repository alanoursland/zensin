/- Deflate.Proofs.Examples: RFC 1951's worked examples of decoding, checked against the
   specification.

   Copyright (c) 2026 Alan Oursland. MIT License, see LICENSE at the repository root.
   Written from the definitions in specs/Deflate; see specs/Deflate/README.md. -/
import Deflate.Inflate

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

end Deflate.Proofs
