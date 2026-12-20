/- Deflate.Relation: what a valid DEFLATE stream is, as rules over bits (RFC 1951 §3.2).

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
   changes, and each is marked `DECISION` where `Inflate.lean`,
   `Huffman.lean` or `Tables.lean` makes it. The rules here use those
   files' tables, canonical codes (`codeOf`) and rules for code lengths
   (`allowedLengths`), and so make the same decisions.
-/
import Deflate.Inflate

/-!
`Inflate.lean` says what a stream decodes to by decoding it, a bit at a time. This file says
the same thing as rules: each rule says how a part of a valid stream is made of smaller parts,
and which bits it is. There are no loops, no reader state and no errors. A stream is valid if
the rules can build it, and invalid if they can't.

The rules are meant to be read beside the RFC. `Proofs/Soundness.lean` and
`Proofs/Completeness.lean` prove that they and `inflate` agree: `inflateAfter_iff`.
-/

namespace Deflate.Relation

open Deflate

/-- §3.1.1: the `n` bits of a data element with value `v`, least-significant bit first. -/
def lsbBits (n v : Nat) : List Bool := (List.range n).map v.testBit

/-- §3.1.1: the `n` bits of a Huffman code with value `c`, most-significant bit first. -/
def msbBits (n c : Nat) : List Bool := (lsbBits n c).reverse

/-- §3.2.2: `w` is the code of symbol `s` in the canonical code with lengths `lens`. -/
def CodeWord (lens : List Nat) (s : Nat) (w : List Bool) : Prop :=
  ∃ c, codeOf lens s = some c ∧ lens[s]? = some w.length ∧ w = msbBits w.length c

/-- §3.2.3: the output after copying `length` bytes from `distance` bytes back, one byte at a
    time, so that a copy may overlap the bytes it writes. -/
def copied (out : List UInt8) (distance : Nat) : Nat → List UInt8
  | 0 => out
  | n + 1 =>
    let o := copied out distance n
    o ++ [o.getD (o.length - distance) 0]

/-- §3.2.5: `bits` are a length or distance symbol's extra bits, and `value` is what they
    give with that symbol's range. -/
def RangeValue (r : Range) (value : Nat) (bits : List Bool) : Prop :=
  ∃ v, v < 2 ^ r.extra ∧ value = r.low + v ∧ bits = lsbBits r.extra v

/-- §3.2.3 and §3.2.5: the compressed data of a block, with literal/length code lengths `lit`
    and distance code lengths `dist`. `Symbols lit dist out bits out'` says that the symbols in
    `bits`, ending with end-of-block, turn the output `out` into `out'`. -/
inductive Symbols (lit dist : List Nat) : List UInt8 → List Bool → List UInt8 → Prop
  /-- "if value = end of block (256) break from loop". -/
  | endOfBlock {out w} : CodeWord lit 256 w → Symbols lit dist out w out
  /-- "if value < 256 copy value (literal byte) to output stream". -/
  | literal {out w rest out'} (b : Nat) : b < 256 → CodeWord lit b w →
      Symbols lit dist (out ++ [b.toUInt8]) rest out' →
      Symbols lit dist out (w ++ rest) out'
  /-- "otherwise (value = 257..285) decode distance from input stream, move backwards
      distance bytes in the output stream, and copy length bytes from this position to the
      output stream". "a distance cannot refer past the beginning of the output stream". -/
  | copy {out w lr length lbits dw dr distance dbits rest out'} (s d : Nat) :
      CodeWord lit s w → lengthRanges[s - 257]? = some lr → 257 ≤ s → RangeValue lr length lbits →
      CodeWord dist d dw → distanceRanges[d]? = some dr → RangeValue dr distance dbits →
      distance ≤ out.length →
      Symbols lit dist (copied out distance length) rest out' →
      Symbols lit dist out (w ++ lbits ++ dw ++ dbits ++ rest) out'

/-- §3.2.7: the code lengths that a dynamic block's code-length code gives, with code-length
    code lengths `cl`. `prev` is the length before them, which code 16 repeats. -/
inductive LengthSeq (cl : List Nat) : Option Nat → List Nat → List Bool → Prop
  | nil {prev} : LengthSeq cl prev [] []
  /-- "0 - 15: Represent code lengths of 0 - 15". -/
  | length {prev w lens rest} (n : Nat) : n < 16 → CodeWord cl n w →
      LengthSeq cl (some n) lens rest → LengthSeq cl prev (n :: lens) (w ++ rest)
  /-- "16: Copy the previous code length 3 - 6 times. The next 2 bits indicate repeat
      length". DECISION: there must be a previous length. -/
  | repeatPrevious {w lens rest} (p v : Nat) : CodeWord cl 16 w → v < 4 →
      LengthSeq cl (some p) lens rest →
      LengthSeq cl (some p) (List.replicate (3 + v) p ++ lens) (w ++ lsbBits 2 v ++ rest)
  /-- "17: Repeat a code length of 0 for 3 - 10 times. (3 bits of length)". -/
  | zeros {prev w lens rest} (v : Nat) : CodeWord cl 17 w → v < 8 →
      LengthSeq cl (some 0) lens rest →
      LengthSeq cl prev (List.replicate (3 + v) 0 ++ lens) (w ++ lsbBits 3 v ++ rest)
  /-- "18: Repeat a code length of 0 for 11 - 138 times (7 bits of length)". -/
  | manyZeros {prev w lens rest} (v : Nat) : CodeWord cl 18 w → v < 128 →
      LengthSeq cl (some 0) lens rest →
      LengthSeq cl prev (List.replicate (11 + v) 0 ++ lens) (w ++ lsbBits 7 v ++ rest)

/-- §3.2.7: the code lengths of the code-length code, from the 3-bit values `vals` given in
    the order `codeLengthOrder`: each value, in turn, is the length of the next symbol in that
    order. Symbols that `vals` doesn't reach have length 0. -/
def clLensOf (vals : List Nat) : List Nat :=
  (codeLengthOrder.zip vals).foldl (fun lens (s, v) => lens.set s v) (List.replicate 19 0)

/-- §3.2.7: the header of a dynamic block, which gives literal/length code lengths `lit` and
    distance code lengths `dist`. -/
inductive Header : List Nat → List Nat → List Bool → Prop
  | mk {vals lens seq} (hlit hdist : Nat) :
      -- "HLIT, # of Literal/Length codes - 257 (257 - 286)"
      257 ≤ hlit → hlit ≤ 286 →
      -- "HDIST, # of Distance codes - 1 (1 - 32)". DECISION (zlib): at most 30.
      1 ≤ hdist → hdist ≤ 30 →
      -- "HCLEN, # of Code Length codes - 4 (4 - 19)", and "(HCLEN + 4) x 3 bits".
      4 ≤ vals.length → vals.length ≤ 19 → (∀ v ∈ vals, v < 8) →
      allowedLengths .codeLength (clLensOf vals) →
      -- "all code lengths form a single sequence of HLIT + HDIST + 258 values".
      LengthSeq (clLensOf vals) none lens seq → lens.length = hlit + hdist →
      allowedLengths .literalLength (lens.take hlit) →
      allowedLengths .distance (lens.drop hlit) →
      Header (lens.take hlit) (lens.drop hlit)
        (lsbBits 5 (hlit - 257) ++ lsbBits 5 (hdist - 1) ++ lsbBits 4 (vals.length - 4) ++
          vals.flatMap (lsbBits 3) ++ seq)

/-- §3.2.3: one block, which starts `pos` bits into the stream. `Block pos final out bits out'`
    says that the block in `bits`, with BFINAL `final`, turns the output `out` into `out'`. -/
inductive Block : Nat → Bool → List UInt8 → List Bool → List UInt8 → Prop
  /-- §3.2.4, BTYPE 00: "skip any remaining bits in current partially processed byte", then
      LEN, NLEN, "the one's complement of LEN", and LEN bytes. DECISION: the skipped bits
      may have any value. -/
  | stored {pos final out pad} (data : List UInt8) :
      pad.length = (8 - (pos + 3) % 8) % 8 → data.length < 65536 →
      Block pos final out
        ([final, false, false] ++ pad ++ lsbBits 16 data.length ++
          lsbBits 16 (65535 - data.length) ++ data.flatMap (fun b => lsbBits 8 b.toNat))
        (out ++ data)
  /-- §3.2.6, BTYPE 01: the fixed codes. -/
  | fixed {pos final out bits out'} :
      Symbols fixedLiteralLengths fixedDistanceLengths out bits out' →
      Block pos final out ([final, true, false] ++ bits) out'
  /-- §3.2.7, BTYPE 10: the codes the block's header gives. -/
  | dynamic {pos final out lit dist hbits bits out'} :
      Header lit dist hbits → Symbols lit dist out bits out' →
      Block pos final out ([final, false, true] ++ hbits ++ bits) out'

/-- §3.2.3: blocks, starting `pos` bits into the stream, up to and including the first with
    BFINAL set: "BFINAL is set if and only if this is the last block of the data set." -/
inductive Blocks : Nat → List UInt8 → List Bool → List UInt8 → Prop
  | last {pos out bits out'} : Block pos true out bits out' → Blocks pos out bits out'
  | more {pos out bits out' rest out''} : Block pos false out bits out' →
      Blocks (pos + bits.length) out' rest out'' → Blocks pos out (bits ++ rest) out''

/-- A valid DEFLATE stream at the start of `input`, after the bytes `history`, decodes to
    `output` and takes up `consumed` bytes. Bits after the stream may be anything. -/
def Decodes (history input output : List UInt8) (consumed : Nat) : Prop :=
  ∃ bits rest out, bitsOf input = bits ++ rest ∧ Blocks 0 history bits out ∧
    output = out.drop history.length ∧ consumed = (bits.length + 7) / 8

end Deflate.Relation
