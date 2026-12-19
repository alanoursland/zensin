/- Deflate.Bits: errors, and reading data elements from the bit stream (RFC 1951 §3.1.1).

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

namespace Deflate

/-- Why a stream is rejected. A decoder that meets this specification must reject the
    same streams, but need not report the same reason. -/
inductive Error where
  /-- The input ends before the final block does. -/
  | truncated
  /-- A block header has BTYPE = 11 (§3.2.3). -/
  | reservedBlockType
  /-- A stored block's NLEN isn't the one's complement of its LEN (§3.2.4). -/
  | storedLengthMismatch
  /-- A dynamic block has more than 286 literal/length codes (§3.2.7). -/
  | tooManyLiteralLengthCodes
  /-- A dynamic block has more than 30 distance codes. This follows zlib, not the RFC; see
      `dynamicCodes`. -/
  | tooManyDistanceCodes
  /-- A set of code lengths doesn't form a prefix code (§3.2.2). -/
  | oversubscribedCode
  /-- A code leaves bit patterns unused, and isn't one of the exceptions that zlib allows.
      This follows zlib, not the RFC; see `allowedLengths`. -/
  | incompleteCode
  /-- The next bits don't start the code of any symbol. -/
  | invalidCode
  /-- Code-length symbol 16 comes first, with no length to repeat (§3.2.7). -/
  | repeatWithoutPrevious
  /-- A code-length repeat goes past HLIT + HDIST + 258 lengths (§3.2.7). -/
  | repeatOverrun
  /-- Literal/length symbol 286 or 287 (§3.2.6). -/
  | invalidLength
  /-- Distance symbol 30 or 31 (§3.2.6). -/
  | invalidDistanceSymbol
  /-- A distance reaches before the start of the output (§3.2.3). -/
  | distanceTooFar
  /-- The decoder's loop bound ran out. A theorem still to be proved says that this never
      happens, because every step consumes input. -/
  | outOfFuel
  deriving Repr, DecidableEq, Inhabited

/-- §3.1.1: "Data elements are packed into bytes in order of increasing bit number within
    the byte, i.e., starting with the least-significant bit of the byte." -/
def bitsOf (input : List UInt8) : List Bool :=
  input.flatMap fun b => (List.range 8).map fun i => b.toNat.testBit i

/-- The bits not yet read, and how many have been read. -/
structure Reader where
  bits : List Bool
  pos : Nat

/-- A step of decoding: it reads from the stream, and can reject it. -/
abbrev Decoder := StateT Reader (Except Error)

def fail {α : Type} (e : Error) : Decoder α := throw e

def readBit : Decoder Bool := do
  let r ← get
  match r.bits with
  | [] => fail .truncated
  | b :: rest =>
    set ({ bits := rest, pos := r.pos + 1 } : Reader)
    pure b

/-- §3.1.1: "Data elements other than Huffman codes are packed starting with the
    least-significant bit of the data element."

    DECISION: this includes the extra bits of length and distance codes. §3.2.5 says that
    they are "stored with the most-significant bit first", which contradicts §3.1.1; we
    follow §3.1.1, as RFC 1951 erratum 7764 proposes. -/
def readBits : Nat → Decoder Nat
  | 0 => pure 0
  | n + 1 => do
    let low ← readBit
    let high ← readBits n
    pure ((if low then 1 else 0) + 2 * high)

/-- §3.2.4: "Any bits of input up to the next byte boundary are ignored."

    DECISION: they are ignored whatever their values, and need not be zero. -/
def skipToByte : Decoder Unit :=
  modify fun r =>
    let skip := (8 - r.pos % 8) % 8
    { bits := r.bits.drop skip, pos := r.pos + skip }

end Deflate
