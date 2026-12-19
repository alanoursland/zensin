/- Deflate.Inflate: the blocks of a DEFLATE stream, and what it decodes to
   (RFC 1951 §3.2.3 to §3.2.7).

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
import Deflate.Tables

namespace Deflate

/-- Builds a code from lengths that a dynamic block gives for an alphabet, rejecting the
    lengths that `allowedLengths` doesn't allow. -/
def checkedCode (a : Alphabet) (lens : List Nat) : Decoder Code :=
  if kraftSum lens > 2 ^ 15 then fail .oversubscribedCode
  else if allowedLengths a lens then pure (Code.ofLens lens)
  else fail .incompleteCode

/-- §3.2.3: "move backwards distance bytes in the output stream, and copy length bytes
    from this position to the output stream". The copy may overlap the bytes it writes,
    and "a distance cannot refer past the beginning of the output stream". -/
def copyMatch (out : Array UInt8) (distance length : Nat) : Decoder (Array UInt8) :=
  if distance > out.size then fail .distanceTooFar
  else
    let start := out.size - distance
    pure <| (List.range length).foldl (fun o i => o.push o[start + i]!) out

/-- Reads the value of a length or distance symbol: its extra bits, added to the low end
    of its range. Every range is as wide as its extra bits can count (`lengthRanges_extra`,
    `distanceRanges_extra`), so every value of the extra bits is allowed. -/
def readRangeValue (r : Range) : Decoder Nat := do
  pure (r.low + (← readBits r.extra))

/-- §3.2.3, the loop of a compressed block: literals and <length, distance> pairs until the
    end-of-block symbol, 256. Every symbol takes at least one bit, so the loop runs at most
    once per remaining bit. -/
def compressedData (lit dist : Code) (out : Array UInt8) : Decoder (Array UInt8) := do
  let mut out := out
  let bound := (← get).bits.length + 1
  for _ in List.range bound do
    let sym ← decodeSymbol lit
    if sym < 256 then
      out := out.push sym.toUInt8
    else if sym == 256 then
      return out
    else
      -- §3.2.6: "Literal/length values 286-287 will never actually occur".
      let some lr := lengthRanges[sym - 257]? | fail .invalidLength
      let length ← readRangeValue lr
      let dsym ← decodeSymbol dist
      -- §3.2.6: "distance codes 30-31 will never actually occur".
      let some dr := distanceRanges[dsym]? | fail .invalidDistanceSymbol
      let distance ← readRangeValue dr
      out ← copyMatch out distance length
  fail .outOfFuel

/-- §3.2.4: a stored block. LEN and NLEN are 16-bit data elements, so they are read least
    significant bit first (§3.1.1), which is the same as little-endian bytes. -/
def storedBlock (out : Array UInt8) : Decoder (Array UInt8) := do
  skipToByte
  let len ← readBits 16
  let nlen ← readBits 16
  if nlen != 65535 - len then fail .storedLengthMismatch
  let mut out := out
  for _ in List.range len do
    out := out.push (← readBits 8).toUInt8
  pure out

/-- §3.2.7: the HLIT + HDIST + 258 code lengths, decoded with the code-length code. Each
    symbol adds at least one length, so the loop runs at most `total` times. -/
def codeLengths (clCode : Code) (total : Nat) : Decoder (List Nat) := do
  let mut lens : Array Nat := #[]
  for _ in List.range total do
    if lens.size ≥ total then break
    let sym ← decodeSymbol clCode
    if sym < 16 then
      lens := lens.push sym
    else
      let (value, count) ← match sym with
        | 16 =>
          -- DECISION: 16 with no previous length is rejected. The RFC doesn't say.
          match lens.back? with
          | some prev => do pure (prev, 3 + (← readBits 2))
          | none => fail .repeatWithoutPrevious
        | 17 => do pure (0, 3 + (← readBits 3))
        | _ => do pure (0, 11 + (← readBits 7))
      -- "all code lengths form a single sequence of HLIT + HDIST + 258 values", so a
      -- repeat may cross from the literal/length lengths into the distance lengths.
      -- DECISION: a repeat past the end of that sequence is rejected.
      if lens.size + count > total then fail .repeatOverrun
      lens := lens ++ (List.replicate count value).toArray
  pure lens.toList

/-- §3.2.7: the header of a dynamic block, which defines its two codes.

    DECISION: HLIT + 257 above 286 is rejected, since the RFC gives its range as 257-286.
    zlib rejects it too.

    DECISION (zlib): HDIST + 1 above 30 is rejected, whatever the lengths it gives, as zlib
    1.3 does, found by testing it. Distance symbols 30 and 31 are then never part of a
    dynamic block's distance code.

    This departs from RFC compliance. The RFC gives the range of HDIST + 1 as 1-32 (§3.2.7),
    and §3.3 says that a compliant decompressor "must accept the full range of possible
    values defined in the previous section". The RFC-strict reading accepts HDIST + 1 of 31
    and 32, and rejects distance symbols 30 and 31 only if a block uses them (§3.2.6 says
    they "will never actually occur"). This specification rejects streams that the strict
    reading accepts.

    Erratum 8429: "one distance code of zero bits" means a single distance length of 0.
    Then the distance code is empty and the block has only literals: a distance symbol can't
    be decoded, so a length symbol is rejected. `allowedLengths` allows an empty distance
    code. -/
def dynamicCodes : Decoder (Code × Code) := do
  let hlit := (← readBits 5) + 257
  let hdist := (← readBits 5) + 1
  let hclen := (← readBits 4) + 4
  if hlit > 286 then fail .tooManyLiteralLengthCodes
  if hdist > 30 then fail .tooManyDistanceCodes
  let mut clLens : Array Nat := Array.replicate 19 0
  for i in List.range hclen do
    clLens := clLens.set! codeLengthOrder[i]! (← readBits 3)
  let clCode ← checkedCode .codeLength clLens.toList
  let lens ← codeLengths clCode (hlit + hdist)
  let lit ← checkedCode .literalLength (lens.take hlit)
  let dist ← checkedCode .distance (lens.drop hlit)
  pure (lit, dist)

/-- §3.2.3: the blocks, until the one with BFINAL set. Each block takes at least three bits,
    so the loop runs at most once per remaining bit. -/
def blocks : Decoder (Array UInt8) := do
  let mut out : Array UInt8 := #[]
  let bound := (← get).bits.length + 1
  for _ in List.range bound do
    let final ← readBits 1
    let btype ← readBits 2
    out ← match btype with
      | 0 => storedBlock out
      | 1 => compressedData (Code.ofLens fixedLiteralLengths) (Code.ofLens fixedDistanceLengths) out
      | 2 => do
        let (lit, dist) ← dynamicCodes
        compressedData lit dist out
      | _ => fail .reservedBlockType
    if final == 1 then return out
  fail .outOfFuel

/-- What a DEFLATE stream decodes to. -/
structure Decoded where
  /-- The decompressed data. -/
  output : List UInt8
  /-- How many bytes of the input the stream takes up, counting its last, partly used byte.

      DECISION: bytes after the final block aren't part of the stream. They aren't an error,
      and the caller gets their position, because formats such as zlib (RFC 1950) and gzip
      (RFC 1952) put a checksum there. -/
  consumed : Nat
  deriving Repr, DecidableEq

/-- The specification: what the DEFLATE stream at the start of `input` decodes to, or why
    it is rejected. -/
def inflate (input : List UInt8) : Except Error Decoded :=
  match blocks.run { bits := bitsOf input, pos := 0 } with
  | .ok (out, r) => .ok { output := out.toList, consumed := (r.pos + 7) / 8 }
  | .error e => .error e

end Deflate
