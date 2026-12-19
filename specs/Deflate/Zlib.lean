/- Deflate.Zlib: the zlib compressed data format (RFC 1950), a header and an Adler-32
   checksum around a DEFLATE stream.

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
   changes, and each is marked `DECISION`. Where the choice follows zlib
   instead of the RFC's text, it is marked `DECISION (zlib)`, and its
   comment gives the RFC-strict reading too.
-/
import Deflate.Inflate

namespace Deflate.Zlib

/-- Why a zlib stream is rejected. A decoder that meets this specification must reject the
    same streams, but need not report the same reason. -/
inductive Error where
  /-- The input ends before the header, the dictionary identifier or the checksum does. -/
  | truncated
  /-- CMF * 256 + FLG isn't a multiple of 31 (§2.2, FCHECK). -/
  | headerCheck
  /-- CM isn't 8, deflate (§2.2, §2.3). -/
  | compressionMethod
  /-- CINFO is above 7 (§2.2). -/
  | windowSize
  /-- FDICT is set, and no preset dictionary was given (§2.3). -/
  | needDictionary
  /-- FDICT is set, and DICTID isn't the Adler-32 of the dictionary that was given (§2.3). -/
  | wrongDictionary
  /-- The DEFLATE stream is rejected. -/
  | deflate (e : Deflate.Error)
  /-- ADLER32 isn't the Adler-32 of the decompressed data (§2.3). -/
  | dataCheck
  deriving Repr, DecidableEq

/-- §2.2: "Both sums are done modulo 65521". -/
def adlerModulus : Nat := 65521

/-- One byte of Adler-32: add the byte to s1, then add s1 to s2. -/
def adlerStep (s : Nat × Nat) (b : UInt8) : Nat × Nat :=
  let s1 := (s.1 + b.toNat) % adlerModulus
  (s1, (s.2 + s1) % adlerModulus)

/-- §2.2: "Adler-32 is composed of two sums accumulated per byte: s1 is the sum of all
    bytes, s2 is the sum of all s1 values. Both sums are done modulo 65521. s1 is initialized
    to 1, s2 to zero. The Adler-32 checksum is stored as s2*65536 + s1".

    This computes it a byte at a time; `adler32_eq_sums` proves it equal to the sums as the
    RFC states them. -/
def adler32 (data : List UInt8) : Nat :=
  let s := data.foldl adlerStep (1, 0)
  s.2 * 65536 + s.1

/-- §2.1: "All multi-byte numbers in the format described here are stored with the
    MOST-significant byte first". -/
def bigEndian (bytes : List UInt8) : Nat :=
  bytes.foldl (fun n b => n * 256 + b.toNat) 0

/-- What a zlib stream decompresses to. -/
structure Decompressed where
  /-- The decompressed data, without the dictionary. -/
  output : List UInt8
  /-- How many bytes of the input the stream takes up, through ADLER32.

      §2.2: "Any data which may appear after ADLER32 are not part of the zlib stream." They
      aren't an error. -/
  consumed : Nat
  deriving Repr, DecidableEq

/-- §2.2: the preset dictionary, if FDICT is set, and the bytes after DICTID.

    §2.3: "A compliant decompressor must give an error indication if FDICT is set and DICTID
    is not the identifier of a known preset dictionary." The caller gives the dictionary it
    knows, or none.

    DECISION: a dictionary given for a stream without FDICT is ignored. -/
def presetDictionary (dictionary : Option (List UInt8)) (fdict : Bool) (rest : List UInt8) :
    Except Error (List UInt8 × List UInt8) :=
  if !fdict then .ok ([], rest)
  else if rest.length < 4 then .error .truncated
  else match dictionary with
    | none => .error .needDictionary
    | some dict =>
      if bigEndian (rest.take 4) != adler32 dict then .error .wrongDictionary
      else .ok (dict, rest.drop 4)

/-- The specification: what the zlib stream at the start of `input` decompresses to, or why
    it is rejected. `dictionary` is the preset dictionary the caller knows, if any.

    §2.3: "A compliant decompressor must check CMF, FLG, and ADLER32, and provide an error
    indication if any of these have incorrect values."

    DECISION: the checks are made in the order of the stream: FCHECK, which covers both
    header bytes, then CM, then CINFO, then DICTID, then the DEFLATE stream, then ADLER32.
    For the header, zlib 1.3 reports the same first failure.

    DECISION (zlib): the window size that CINFO gives is not enforced. A distance farther
    back than 2^(CINFO + 8) bytes is accepted, if the DEFLATE stream allows it, as zlib 1.3
    accepts it with `windowBits` 15, found by testing it. (With `windowBits` 0, zlib's answer
    depends on how its caller buffers the output; see the README.)

    The RFC-strict reading: §2.2 says that "CINFO is the base-2 logarithm of the LZ77 window
    size, minus eight", and §2.3 that a decompressor must give an error if CMF has an
    incorrect value. A stream whose distances reach farther than its window has an incorrect
    CINFO, and the strict reading rejects it. This specification accepts streams that the
    strict reading rejects.

    §2.2: "The information in FLEVEL is not needed for decompression", and §2.3: "A
    decompressor may ignore FLEVEL and still be compliant." It is ignored. -/
def decompress (dictionary : Option (List UInt8)) (input : List UInt8) :
    Except Error Decompressed :=
  match input with
  | cmf :: flg :: rest =>
    let cm := cmf.toNat % 16
    let cinfo := cmf.toNat / 16
    let fdict := flg.toNat / 32 % 2 == 1
    if (cmf.toNat * 256 + flg.toNat) % 31 != 0 then .error .headerCheck
    else if cm != 8 then .error .compressionMethod
    else if cinfo > 7 then .error .windowSize
    else match presetDictionary dictionary fdict rest with
      | .error e => .error e
      | .ok (history, body) =>
        match inflateAfter history body with
        | .error e => .error (.deflate e)
        | .ok d =>
          let trailer := body.drop d.consumed
          if trailer.length < 4 then .error .truncated
          else if bigEndian (trailer.take 4) != adler32 d.output then .error .dataCheck
          else .ok { output := d.output
                     consumed := input.length - body.length + d.consumed + 4 }
  | _ => .error .truncated

end Deflate.Zlib
