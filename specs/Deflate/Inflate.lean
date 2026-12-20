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
import Deflate.Progress

namespace Deflate

/-- Builds a code from lengths that a dynamic block gives for an alphabet, rejecting the
    lengths that `allowedLengths` doesn't allow. -/
def checkedCode (a : Alphabet) (lens : List Nat) : Decoder Code :=
  if kraftSum lens > 2 ^ 15 then fail .oversubscribedCode
  else if allowedLengths a lens then pure (Code.ofLens lens)
  else fail .incompleteCode

/-- How the decoder reads one symbol of a Huffman code: `decodeSymbol`, which `huffman` packages.

    The decoder takes it as a parameter for one reason: so that a theorem can say that it reads
    symbols only with codes that the prefix-code theorems cover. `inflateAfter_wellFormed` in
    `Proofs/WellFormedCodes.lean` shows that any reader that agrees with `decodeSymbol` on those
    codes gives `inflate` the same result on every input. A reader must read at least one bit,
    so that the decoder's loops end. -/
structure SymbolReader where
  read : Code → Decoder Nat
  readsSome : ∀ c, ReadsSome (read c)

/-- §3.2.2: reading a symbol bit by bit, as `decodeSymbol` does. -/
def huffman : SymbolReader := ⟨decodeSymbol, decodeSymbol_readsSome⟩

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

theorem readRangeValue_reads (r : Range) : Reads (readRangeValue r) :=
  (readBits_reads _).bind fun _ => Reads.pure _

theorem copyMatch_reads (out : Array UInt8) (distance length : Nat) :
    Reads (copyMatch out distance length) := by
  unfold copyMatch
  split
  · exact Reads.fail _
  · exact Reads.pure _

theorem checkedCode_reads (a : Alphabet) (lens : List Nat) : Reads (checkedCode a lens) := by
  unfold checkedCode
  split
  · exact Reads.fail _
  · split
    · exact Reads.pure _
    · exact Reads.fail _

/-- §3.2.3: after length symbol `sym`, reads the rest of a <length, backward distance> pair
    and copies the bytes it refers to. -/
@[irreducible] def lengthDistance (sr : SymbolReader) (dist : Code) (out : Array UInt8) (sym : Nat) : Decoder (Array UInt8) := do
  -- §3.2.6: "Literal/length values 286-287 will never actually occur".
  let some lr := lengthRanges[sym - 257]? | fail .invalidLength
  let length ← readRangeValue lr
  let dsym ← sr.read dist
  -- §3.2.6: "distance codes 30-31 will never actually occur".
  let some dr := distanceRanges[dsym]? | fail .invalidDistanceSymbol
  let distance ← readRangeValue dr
  copyMatch out distance length

theorem lengthDistance_reads (sr : SymbolReader) (dist : Code) (out : Array UInt8) (sym : Nat) :
    Reads (lengthDistance sr dist out sym) := by
  unfold lengthDistance
  split
  · refine (readRangeValue_reads _).bind fun _ => (sr.readsSome _).reads.bind fun _ => ?_
    split
    · exact (readRangeValue_reads _).bind fun _ => copyMatch_reads _ _ _
    · exact Reads.fail _
  · exact Reads.fail _

-- Lean's default limit is too low for the equation compiler on this definition. The
-- unused-variable linter misses the uses of `h` and `h'` in `decreasing_by`.
set_option maxRecDepth 2048 in
set_option linter.unusedVariables false in
/-- §3.2.3, the loop of a compressed block: literals and <length, distance> pairs until the
    end-of-block symbol, 256. Every symbol takes at least one bit, so each pass reads some of
    the input, and the loop ends. -/
def compressedData (sr : SymbolReader) (lit dist : Code) (out : Array UInt8) (r : Reader) :
    Except Error (Array UInt8 × Reader) :=
  match h : (sr.read lit).run r with
  | .error e => .error e
  | .ok (sym, r₁) =>
    if sym < 256 then
      compressedData sr lit dist (out.push sym.toUInt8) r₁
    else if sym == 256 then
      .ok (out, r₁)
    else
      match h' : (lengthDistance sr dist out sym).run r₁ with
      | .error e => .error e
      | .ok (out', r₂) => compressedData sr lit dist out' r₂
termination_by r.bits.length
decreasing_by
  · exact sr.readsSome lit r sym r₁ h
  · exact Nat.lt_of_le_of_lt (lengthDistance_reads sr dist out sym r₁ out' r₂ h')
      (sr.readsSome lit r sym r₁ h)

theorem compressedData_reads' (sr : SymbolReader) (lit dist : Code) (out : Array UInt8) (r : Reader)
    (a : Array UInt8) (r' : Reader) (h : compressedData sr lit dist out r = .ok (a, r')) :
    r'.bits.length ≤ r.bits.length := by
  rw [compressedData] at h
  split at h
  · cases h
  · rename_i sym r₁ h₁
    have h₁' := sr.readsSome lit r sym r₁ h₁
    split at h
    · exact Nat.le_trans (compressedData_reads' sr lit dist _ r₁ a r' h) (Nat.le_of_lt h₁')
    · split at h
      · cases h; exact Nat.le_of_lt h₁'
      · split at h
        · cases h
        · rename_i out' r₂ h₂
          have h₂' := lengthDistance_reads sr dist out sym r₁ out' r₂ h₂
          exact Nat.le_trans (compressedData_reads' sr lit dist out' r₂ a r' h)
            (Nat.le_trans h₂' (Nat.le_of_lt h₁'))
termination_by r.bits.length
decreasing_by
  · exact h₁'
  · exact Nat.lt_of_le_of_lt h₂' h₁'

theorem compressedData_reads (sr : SymbolReader) (lit dist : Code) (out : Array UInt8) :
    Reads (compressedData sr lit dist out) :=
  fun r a r' h => compressedData_reads' sr lit dist out r a r' h

/-- Reads `n` bytes into `out`. -/
def readBytes (out : Array UInt8) : Nat → Decoder (Array UInt8)
  | 0 => pure out
  | n + 1 => do readBytes (out.push (← readBits 8).toUInt8) n

theorem readBytes_reads : ∀ (n : Nat) (out : Array UInt8), Reads (readBytes out n)
  | 0, _ => Reads.pure _
  | n + 1, _ => (readBits_reads 8).bind fun _ => readBytes_reads n _

/-- §3.2.4: a stored block. LEN and NLEN are 16-bit data elements, so they are read least
    significant bit first (§3.1.1), which is the same as little-endian bytes. -/
def storedBlock (out : Array UInt8) : Decoder (Array UInt8) := do
  skipToByte
  let len ← readBits 16
  let nlen ← readBits 16
  if nlen != 65535 - len then fail .storedLengthMismatch
  else readBytes out len

theorem storedBlock_reads (out : Array UInt8) : Reads (storedBlock out) := by
  unfold storedBlock
  refine skipToByte_reads.bind fun _ => (readBits_reads _).bind fun len =>
    (readBits_reads _).bind fun _ => ?_
  split
  · exact Reads.fail _
  · exact readBytes_reads _ _

/-- §3.2.7: what code-length symbol 16, 17 or 18 repeats, and how many times. `prev` is the
    length before it. -/
def repeatOf (prev : Option Nat) (sym : Nat) : Decoder (Nat × Nat) :=
  match sym with
  | 16 =>
    -- DECISION: 16 with no previous length is rejected. The RFC doesn't say.
    match prev with
    | some p => do pure (p, 3 + (← readBits 2))
    | none => fail .repeatWithoutPrevious
  | 17 => do pure (0, 3 + (← readBits 3))
  | _ => do pure (0, 11 + (← readBits 7))

theorem repeatOf_reads (prev : Option Nat) (sym : Nat) : Reads (repeatOf prev sym) := by
  unfold repeatOf
  split
  · split
    · exact (readBits_reads _).bind fun _ => Reads.pure _
    · exact Reads.fail _
  · exact (readBits_reads _).bind fun _ => Reads.pure _
  · exact (readBits_reads _).bind fun _ => Reads.pure _

/-- §3.2.7: the next `remaining` code lengths, decoded with the code-length code. Each call
    gives one length. `prev` is the length before them, and a repeat may still owe `owed`
    copies of `value`.

    "all code lengths form a single sequence of HLIT + HDIST + 258 values", so a repeat may
    cross from the literal/length lengths into the distance lengths.
    DECISION: a repeat past the end of that sequence is rejected. -/
def codeLengths (sr : SymbolReader) (clCode : Code) (prev : Option Nat) :
    (remaining : Nat) → (value owed : Nat) → Decoder (List Nat)
  | 0, _, 0 => pure []
  | 0, _, _ + 1 => fail .repeatOverrun
  | n + 1, value, owed + 1 => do
    let rest ← codeLengths sr clCode (some value) n value owed
    pure (value :: rest)
  | n + 1, _, 0 => do
    let sym ← sr.read clCode
    if sym < 16 then
      let rest ← codeLengths sr clCode (some sym) n 0 0
      pure (sym :: rest)
    else
      let (value, count) ← repeatOf prev sym
      -- `count` is at least 3. This gives the first copy, and owes the rest.
      let rest ← codeLengths sr clCode (some value) n value (count - 1)
      pure (value :: rest)

theorem codeLengths_reads (sr : SymbolReader) (clCode : Code) :
    ∀ (n : Nat) (prev : Option Nat) (value owed : Nat), Reads (codeLengths sr clCode prev n value owed)
  | 0, _, _, 0 => Reads.pure _
  | 0, _, _, _ + 1 => Reads.fail _
  | n + 1, _, value, owed + 1 => by
    unfold codeLengths
    exact (codeLengths_reads sr clCode n _ _ _).bind fun _ => Reads.pure _
  | n + 1, prev, value, 0 => by
    unfold codeLengths
    refine (sr.readsSome _).reads.bind fun sym => ?_
    split
    · exact (codeLengths_reads sr clCode n _ _ _).bind fun _ => Reads.pure _
    · exact (repeatOf_reads prev sym).bind fun _ =>
        (codeLengths_reads sr clCode n _ _ _).bind fun _ => Reads.pure _

/-- §3.2.7: reads a 3-bit code length for each code-length symbol in `order`, into `lens`. -/
def codeLengthLengths (lens : Array Nat) : (order : List Nat) → Decoder (Array Nat)
  | [] => pure lens
  | sym :: rest => do codeLengthLengths (lens.set! sym (← readBits 3)) rest

theorem codeLengthLengths_reads : ∀ (order : List Nat) (lens : Array Nat),
    Reads (codeLengthLengths lens order)
  | [], _ => Reads.pure _
  | _ :: rest, _ => (readBits_reads 3).bind fun _ => codeLengthLengths_reads rest _

/-- §3.2.7: the code-length code, from HCLEN + 4 code lengths of 3 bits each. -/
def codeLengthCode (hclen : Nat) : Decoder Code := do
  let clLens ← codeLengthLengths (Array.replicate 19 0) (codeLengthOrder.take hclen)
  checkedCode .codeLength clLens.toList

theorem codeLengthCode_reads (hclen : Nat) : Reads (codeLengthCode hclen) :=
  (codeLengthLengths_reads _ _).bind fun _ => checkedCode_reads _ _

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

    §3.2.7: "One distance code of zero bits means that there are no distance codes used at
    all (the data is all literals)." Erratum 8429 reads this as a single distance code
    length of 0, since §3.2.2 gives no code zero bits. Then the distance code is empty and the block has only literals: a distance symbol can't
    be decoded, so a length symbol is rejected. `allowedLengths` allows an empty distance
    code. -/
def dynamicCodes (sr : SymbolReader) : Decoder (Code × Code) := do
  let hlit := (← readBits 5) + 257
  let hdist := (← readBits 5) + 1
  let hclen := (← readBits 4) + 4
  if hlit > 286 then fail .tooManyLiteralLengthCodes
  else if hdist > 30 then fail .tooManyDistanceCodes
  else do
    let clCode ← codeLengthCode hclen
    let lens ← codeLengths sr clCode none (hlit + hdist) 0 0
    let lit ← checkedCode .literalLength (lens.take hlit)
    let dist ← checkedCode .distance (lens.drop hlit)
    pure (lit, dist)

theorem dynamicCodes_reads (sr : SymbolReader) : Reads (dynamicCodes sr) := by
  unfold dynamicCodes
  refine (readBits_reads _).bind fun _ => (readBits_reads _).bind fun _ =>
    (readBits_reads _).bind fun _ => ?_
  split
  · exact Reads.fail _
  · split
    · exact Reads.fail _
    · exact (codeLengthCode_reads _).bind fun _ =>
        (codeLengths_reads sr _ _ _ _ _).bind fun _ => (checkedCode_reads _ _).bind fun _ =>
        (checkedCode_reads _ _).bind fun _ => Reads.pure _

/-- §3.2.3: the data of a block of type `btype`, after its header bits. -/
def blockData (sr : SymbolReader) (out : Array UInt8) (btype : Nat) : Decoder (Array UInt8) :=
  match btype with
  | 0 => storedBlock out
  | 1 => compressedData sr (Code.ofLens fixedLiteralLengths) (Code.ofLens fixedDistanceLengths) out
  | 2 => do
    let (lit, dist) ← dynamicCodes sr
    compressedData sr lit dist out
  | _ => fail .reservedBlockType

theorem blockData_reads (sr : SymbolReader) (out : Array UInt8) (btype : Nat) :
    Reads (blockData sr out btype) := by
  unfold blockData
  split
  · exact storedBlock_reads out
  · exact compressedData_reads sr _ _ out
  · exact (dynamicCodes_reads sr).bind fun _ => compressedData_reads sr _ _ _
  · exact Reads.fail _

/-- §3.2.3: one block, from its header to its end. Returns whether it is the final block,
    and the output so far. -/
def block (sr : SymbolReader) (out : Array UInt8) : Decoder (Bool × Array UInt8) := do
  let final ← readBits 1
  let btype ← readBits 2
  let out ← blockData sr out btype
  pure (final == 1, out)

theorem block_readsSome (sr : SymbolReader) (out : Array UInt8) : ReadsSome (block sr out) :=
  (readBits_readsSome 0).bind fun _ => (readBits_reads 2).bind fun btype =>
    (blockData_reads sr out btype).bind fun _ => Reads.pure _

set_option linter.unusedVariables false in
/-- §3.2.3: the blocks, until the one with BFINAL set. Each block reads some of the input, so
    the loop ends. -/
def blocks (sr : SymbolReader) (out : Array UInt8) (r : Reader) : Except Error (Array UInt8 × Reader) :=
  match h : (block sr out).run r with
  | .error e => .error e
  | .ok ((final, out'), r') => if final then .ok (out', r') else blocks sr out' r'
termination_by r.bits.length
decreasing_by exact block_readsSome sr out r _ r' h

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

/-- What the DEFLATE stream at the start of `input` decodes to, when the bytes of `history`
    come before its output, or why it is rejected. Copies may reach back into `history`, but
    the output doesn't include it.

    §3.2.3: "a distance cannot refer past the beginning of the output stream. (An
    application using a preset dictionary might discard part of the output stream; a
    distance can refer to that part of the output stream anyway)". A zlib stream (RFC 1950)
    with a preset dictionary is such a case: the dictionary is the history. -/
def inflateAfter (history : List UInt8) (input : List UInt8) : Except Error Decoded :=
  match blocks huffman history.toArray { bits := bitsOf input, pos := 0 } with
  | .ok (out, r) =>
    .ok { output := out.toList.drop history.length, consumed := (r.pos + 7) / 8 }
  | .error e => .error e

/-- The specification: what the DEFLATE stream at the start of `input` decodes to, or why
    it is rejected. -/
def inflate (input : List UInt8) : Except Error Decoded :=
  inflateAfter [] input

end Deflate
