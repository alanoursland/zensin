/- Deflate.Tables: the length and distance codes, and the fixed Huffman codes
   (RFC 1951 §3.2.5, §3.2.6 and §3.2.7).

   Part of a specification of the DEFLATE format, written from RFC 1951,
   its errata, and black-box tests of zlib 1.3. See specs/Deflate/README.md.

   Copyright (c) 2026 Alan Oursland. MIT License, see LICENSE at the
   repository root.

   This file is a translation into Lean of parts of RFC 1951, which
   carries this notice:

     Copyright (c) 1996 L. Peter Deutsch

     Permission is granted to copy and distribute this document for any
     purpose and without charge, including translations into other
     languages and incorporation into compilations, provided that the
     copyright notice and this notice are preserved, and that any
     substantive changes or deletions from the original are clearly
     marked.

   Choices about behavior that the RFC leaves open are substantive
   changes, and each is marked `DECISION`. Where the choice follows zlib
   instead of the RFC's text, it is marked `DECISION (zlib)`, and its
   comment gives the RFC-strict reading too.
-/
import Deflate.Huffman

namespace Deflate

/-- A row of §3.2.5's tables: how many extra bits follow the symbol, and the smallest and
    largest value that the symbol stands for. -/
structure Range where
  extra : Nat
  low : Nat
  high : Nat

/-- §3.2.5: length symbols 257 to 285, in order, as the RFC's table lists them, except for
    symbol 284.

    DECISION (zlib): symbol 284 covers lengths 227-258, so its 5 extra bits can all be used,
    and the value 31 means length 258. zlib 1.3 accepts this, found by testing it.

    The RFC-strict reading is different. The RFC's table gives 284 the range 227-257, and
    258 has its own symbol, 285. A strict decoder would reject 284 with extra bits 31, since
    the RFC defines no meaning for it. This specification accepts streams that the strict
    reading rejects. -/
def lengthRanges : List Range := [
  ⟨0, 3, 3⟩, ⟨0, 4, 4⟩, ⟨0, 5, 5⟩, ⟨0, 6, 6⟩, ⟨0, 7, 7⟩, ⟨0, 8, 8⟩, ⟨0, 9, 9⟩, ⟨0, 10, 10⟩,
  ⟨1, 11, 12⟩, ⟨1, 13, 14⟩, ⟨1, 15, 16⟩, ⟨1, 17, 18⟩,
  ⟨2, 19, 22⟩, ⟨2, 23, 26⟩, ⟨2, 27, 30⟩, ⟨2, 31, 34⟩,
  ⟨3, 35, 42⟩, ⟨3, 43, 50⟩, ⟨3, 51, 58⟩, ⟨3, 59, 66⟩,
  ⟨4, 67, 82⟩, ⟨4, 83, 98⟩, ⟨4, 99, 114⟩, ⟨4, 115, 130⟩,
  ⟨5, 131, 162⟩, ⟨5, 163, 194⟩, ⟨5, 195, 226⟩, ⟨5, 227, 258⟩,
  ⟨0, 258, 258⟩ ]

/-- §3.2.5: distance symbols 0 to 29, in order, as the RFC's table lists them. -/
def distanceRanges : List Range := [
  ⟨0, 1, 1⟩, ⟨0, 2, 2⟩, ⟨0, 3, 3⟩, ⟨0, 4, 4⟩,
  ⟨1, 5, 6⟩, ⟨1, 7, 8⟩, ⟨2, 9, 12⟩, ⟨2, 13, 16⟩,
  ⟨3, 17, 24⟩, ⟨3, 25, 32⟩, ⟨4, 33, 48⟩, ⟨4, 49, 64⟩,
  ⟨5, 65, 96⟩, ⟨5, 97, 128⟩, ⟨6, 129, 192⟩, ⟨6, 193, 256⟩,
  ⟨7, 257, 384⟩, ⟨7, 385, 512⟩, ⟨8, 513, 768⟩, ⟨8, 769, 1024⟩,
  ⟨9, 1025, 1536⟩, ⟨9, 1537, 2048⟩, ⟨10, 2049, 3072⟩, ⟨10, 3073, 4096⟩,
  ⟨11, 4097, 6144⟩, ⟨11, 6145, 8192⟩, ⟨12, 8193, 12288⟩, ⟨12, 12289, 16384⟩,
  ⟨13, 16385, 24576⟩, ⟨13, 24577, 32768⟩ ]

/-- §3.2.6: the fixed literal/length code lengths, for symbols 0 to 287. -/
def fixedLiteralLengths : List Nat :=
  List.replicate 144 8 ++ List.replicate 112 9 ++ List.replicate 24 7 ++ List.replicate 8 8

/-- §3.2.6: "Distance codes 0-31 are represented by (fixed-length) 5-bit codes". -/
def fixedDistanceLengths : List Nat := List.replicate 32 5

/-- §3.2.7: the order in which a dynamic block gives the lengths of the code-length code. -/
def codeLengthOrder : List Nat :=
  [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15]

/-! Checks of the tables.

    The decoder and the rules in `Relation.lean` share these tables, so the theorems that
    they agree can't find a mistake in one: it would be the same mistake on both sides. The
    tables are trusted, and checked three ways:
    - the theorems below. Some state the RFC's columns a second time, separately from the
      definitions above, so that editing one copy alone fails the build. The others check
      that the rows fit together. A mistake made the same way in both copies, or one that
      keeps the rows fitting together, still builds.
    - `audit/tables.py`, which compares the tables with the RFC's text.
    - the tests against zlib. -/

/-- §3.2.5's columns for the length symbols, typed a second time from the RFC: the extra
    bits, and the lowest length, of symbols 257 to 285. -/
theorem lengthRanges_columns :
    lengthRanges.map (·.extra) =
      [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0] ∧
    lengthRanges.map (·.low) =
      [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115,
        131, 163, 195, 227, 258] := by
  decide

/-- §3.2.5's columns for the distance symbols, typed a second time from the RFC: the extra
    bits, and the lowest distance, of symbols 0 to 29. -/
theorem distanceRanges_columns :
    distanceRanges.map (·.extra) =
      [0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12,
        13, 13] ∧
    distanceRanges.map (·.low) =
      [1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025,
        1537, 2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577] := by
  decide

/-- §3.2.7's order of the code-length code lengths, typed a second time from the RFC. -/
theorem codeLengthOrder_eq :
    codeLengthOrder = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15] := by
  decide

theorem lengthRanges_count : lengthRanges.length = 29 := by decide
theorem distanceRanges_count : distanceRanges.length = 30 := by decide

/-- Each length code's extra bits cover its range exactly. -/
theorem lengthRanges_extra :
    lengthRanges.all fun r => r.high + 1 - r.low == 2 ^ r.extra := by decide

/-- Each distance code's extra bits cover its range exactly. -/
theorem distanceRanges_extra :
    distanceRanges.all fun r => r.high + 1 - r.low == 2 ^ r.extra := by decide

/-- The length ranges follow each other without gaps from 3 to 258, except that 284's
    range and 285's both contain 258 (see `lengthRanges`). -/
theorem lengthRanges_contiguous :
    (lengthRanges.zip lengthRanges.tail).map (fun (a, b) => a.high + 1 == b.low) =
      List.replicate 27 true ++ [false] ∧
      lengthRanges.head?.map (·.low) = some 3 ∧ lengthRanges.getLast?.map (·.high) = some 258 := by
  decide

/-- The distance ranges follow each other without gaps, from 1 to 32768. -/

theorem distanceRanges_contiguous :
    (distanceRanges.zip distanceRanges.tail).all (fun (a, b) => a.high + 1 == b.low) ∧
      distanceRanges.head?.map (·.low) = some 1 ∧
      distanceRanges.getLast?.map (·.high) = some 32768 := by
  decide

theorem codeLengthOrder_perm : (List.range 19).all (codeLengthOrder.contains ·) ∧
    codeLengthOrder.length = 19 := by decide

/-- §3.2.6 shows the codes of the fixed literal/length code. These are its first and last
    codes for each range of symbols. -/
theorem fixedLiteral_codes :
    [0, 143, 144, 255, 256, 279, 280, 287].map (codeOf fixedLiteralLengths) =
      [some 0b00110000, some 0b10111111, some 0b110010000, some 0b111111111,
       some 0b0000000, some 0b0010111, some 0b11000000, some 0b11000111] := by
  decide +kernel

/-- Both fixed codes are complete, so a dynamic block's rules for codes would allow them. -/
theorem fixed_complete :
    kraftSum fixedLiteralLengths = 2 ^ 15 ∧ kraftSum fixedDistanceLengths = 2 ^ 15 := by
  decide +kernel

end Deflate
