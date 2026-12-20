/- Deflate.ZlibRelation: what a valid zlib stream is, as rules over its bytes (RFC 1950 §2.2).

   Part of a specification of the DEFLATE and zlib formats, written from RFC 1950 §2,
   RFC 1951, their errata, and black-box tests of zlib 1.3. See specs/Deflate/README.md.
   RFC 1950 has no errata. Its §9 sample code was not read.

   Copyright (c) 2026 Alan Oursland. MIT License, see LICENSE at the
   repository root.

   This file is a translation into Lean of parts of RFC 1950, which
   carries this notice:

     Copyright (c) 1996 L. Peter Deutsch and Jean-Loup Gailly

     Permission is granted to copy and distribute this document for any
     purpose and without charge, including translations into other
     languages and incorporation into compilations, provided that the
     copyright notice and this notice are preserved, and that any
     substantive changes or deletions from the original are clearly
     marked.

   Choices about behavior that the RFC leaves open are substantive
   changes, and each is marked `DECISION`, both where `Zlib.lean` makes
   it and here, at the rule that makes the same choice.
-/
import Deflate.Relation
import Deflate.Checksum

/-!
`Zlib.lean` says what a zlib stream decompresses to by checking it a field at a time. This
file says the same thing as rules: which bytes a valid stream is made of, field by field, as
§2.2 lays them out. The compressed data inside is a DEFLATE stream, which the rules in
`Relation.lean` define.

The rules don't use the decoder. They share `adler32` and `bigEndian` with it
(`Checksum.lean`), and `Proofs/Adler.lean` proves `adler32` equal to §2.2's definition.
`Proofs/ZlibAgreement.lean` proves that the rules and `Zlib.decompress` agree:
`decompress_iff`.
-/

namespace Deflate.Zlib.Relation

open Deflate Deflate.Zlib

/-- §2.2: the two header bytes, CMF and FLG. -/
structure ValidHeader (cmf flg : UInt8) : Prop where
  /-- "CM = 8 denotes the "deflate" compression method". CM is bits 0 to 3 of CMF. -/
  method : cmf.toNat % 16 = 8
  /-- "Values of CINFO above 7 are not allowed in this version of the specification." CINFO
      is bits 4 to 7 of CMF.

      DECISION (zlib): nothing else is required of CINFO. The window it gives isn't
      enforced; see `Zlib.decompress`. -/
  window : cmf.toNat / 16 ≤ 7
  /-- "The FCHECK value must be such that CMF and FLG, when viewed as a 16-bit unsigned
      integer stored in MSB order (CMF*256 + FLG), is a multiple of 31."

      FLEVEL, bits 6 and 7 of FLG, may have any value: "The information in FLEVEL is not
      needed for decompression". -/
  check : (cmf.toNat * 256 + flg.toNat) % 31 = 0

/-- FDICT, bit 5 of FLG. -/
def fdict (flg : UInt8) : Bool := flg.toNat / 32 % 2 == 1

/-- §2.2: the dictionary identifier. `Preset dictionary fdict dictid history` says that a
    stream with FDICT `fdict` has the bytes `dictid` after FLG, and that its compressed data
    starts with `history` before it. `dictionary` is the preset dictionary the caller knows,
    if any. -/
inductive Preset : Option (List UInt8) → Bool → List UInt8 → List UInt8 → Prop
  /-- FDICT is clear: no DICTID, and no dictionary.

      DECISION: a dictionary the caller gives is ignored. -/
  | none {dictionary} : Preset dictionary false [] []
  /-- "If FDICT is set, a DICT dictionary identifier is present immediately after the FLG
      byte." "DICT is the Adler-32 checksum of this sequence of bytes". The dictionary must be
      the one the caller gives: §2.3, "A compliant decompressor must give an error indication
      if FDICT is set and DICTID is not the identifier of a known preset dictionary." -/
  | some {dict dictid} : dictid.length = 4 → bigEndian dictid = adler32 dict →
      Preset (.some dict) true dictid dict

/-- A valid zlib stream at the start of `input` decompresses to `output` and takes up
    `consumed` bytes, when the caller knows the preset dictionary `dictionary`, if any.

    §2.2: the stream is CMF, FLG, DICTID if FDICT is set, the compressed data, and ADLER32.
    The compressed data is "stored in the deflate compressed data format", after the
    dictionary, and takes up `c` bytes. ADLER32 is "a checksum value of the uncompressed data
    (excluding any dictionary data)", stored "in most-significant-byte first (network)
    order". "Any data which may appear after ADLER32 are not part of the zlib stream." -/
def Decodes (dictionary : Option (List UInt8)) (input output : List UInt8) (consumed : Nat) :
    Prop :=
  ∃ cmf flg dictid history data c check rest,
    input = cmf :: flg :: (dictid ++ data) ∧
    ValidHeader cmf flg ∧
    Preset dictionary (fdict flg) dictid history ∧
    Deflate.Relation.Decodes history data output c ∧
    data.drop c = check ++ rest ∧ check.length = 4 ∧ bigEndian check = adler32 output ∧
    consumed = 2 + dictid.length + c + 4

end Deflate.Zlib.Relation
