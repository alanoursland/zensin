/- Deflate.Checksum: Adler-32 and big-endian numbers (RFC 1950 §2.1, §2.2), which the zlib
   decoder in Zlib.lean and the rules in ZlibRelation.lean share.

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
-/

namespace Deflate.Zlib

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

end Deflate.Zlib
