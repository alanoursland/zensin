/- Deflate.Huffman: canonical Huffman codes (RFC 1951 §3.2.2).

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
import Deflate.Bits

namespace Deflate

/-- §3.2.2 step 1: `bl_count[N]`, the number of symbols whose code length is `N`, with
    `bl_count[0] = 0`. `lens[s]` is the code length of symbol `s`, and 0 means unused. -/
def blCount (lens : List Nat) (n : Nat) : Nat :=
  if n = 0 then 0 else lens.count n

/-- §3.2.2 step 2: `next_code[bits]`, the smallest code of length `bits`.
    `code = (code + bl_count[bits-1]) << 1`, starting from `code = 0`. -/
def nextCode (lens : List Nat) : Nat → Nat
  | 0 => 0
  | bits + 1 => (nextCode lens bits + blCount lens bits) * 2

/-- §3.2.2 step 3: the code of symbol `s`, as an integer read from its most-significant
    bit. Codes of one length are consecutive, in symbol order, and unused symbols have
    none. -/
def codeOf (lens : List Nat) (s : Nat) : Option Nat :=
  match lens[s]? with
  | none | some 0 => none
  | some len => some (nextCode lens len + (lens.take s).count len)

/-- How much of the code space the lengths use, in units of 2^-15: each code of length `l`
    takes 2^(15 - l). No length in DEFLATE exceeds 15 bits.

    - Above 2^15, the lengths are "oversubscribed": §3.2.2 would assign some code a value
      that doesn't fit in its length, and the codes don't form a prefix code.
    - At 2^15, the code is "complete": every sequence of bits starts with some symbol's code.
    - Below 2^15, the code is "incomplete": some bit patterns start no code. -/
def kraftSum (lens : List Nat) : Nat :=
  (lens.map fun l => if l = 0 then 0 else 2 ^ (15 - l)).sum

/-- The three alphabets whose codes a dynamic block defines (§3.2.7). -/
inductive Alphabet where
  | codeLength
  | literalLength
  | distance
  deriving DecidableEq

/-- Which sets of code lengths a stream may use for an alphabet.

    DECISION: oversubscribed lengths are rejected. The RFC doesn't cover them, but they don't
    define a prefix code, so they can't be decoded. zlib rejects them too.

    DECISION (zlib): an incomplete code is rejected, with two exceptions that zlib 1.3 makes,
    found by testing it:
    - a literal/length or distance code with exactly one code, of length 1;
    - a distance code with no codes at all.
    A code-length code must be complete. zlib makes no exception for it, and none would change
    which streams are accepted: with one code-length code, every literal/length length would be
    equal, and no such literal/length code is allowed; with none, not even the first length can
    be decoded. zlib rejects that last case later, but rejects it.

    The RFC can be read two ways here.
    (a) The RFC never requires a code to be complete, and an incomplete code still defines a
        prefix code, so a strict decoder would accept any incomplete code and reject only a bit
        pattern that starts no code. This specification rejects streams that this reading
        accepts.
    (b) §3.2.2 calls them Huffman codes, which are complete, and §3.2.7 makes one exception:
        "If only one distance code is used, it is encoded using one bit, not zero bits; in
        this case there is a single code length of one, with one unused code." Naming that
        exception suggests there are no others. Under this reading the specification agrees
        with the RFC, except that it also accepts a single literal/length code of length 1.
    Both readings allow no distance codes (§3.2.7, erratum 8429). -/
def allowedLengths (a : Alphabet) (lens : List Nat) : Bool :=
  let used := lens.filter (· != 0)
  kraftSum lens == 2 ^ 15 ||
    match a with
    | .codeLength => false
    | .literalLength => used == [1]
    | .distance => used == [1] || used == []

/-- A code, listed as (symbol, length, code) for each used symbol. -/
structure Code where
  entries : List (Nat × Nat × Nat)

def Code.ofLens (lens : List Nat) : Code where
  entries := (List.range lens.length).filterMap fun s =>
    (codeOf lens s).bind fun code => lens[s]?.map fun len => (s, len, code)

/-- The number that bits spell, read from the most-significant bit. -/
def bitsValue (bits : List Bool) : Nat :=
  bits.foldl (fun acc b => 2 * acc + (if b then 1 else 0)) 0

/-- §3.1.1: "Huffman codes are packed starting with the most-significant bit of the code."
    Reads bits one at a time, and returns the first symbol whose code they spell, with the
    number of bits read. `len` bits have been read so far, and they spell `code`. No length
    in DEFLATE exceeds 15 bits.

    For a prefix code, the result is the unique symbol whose code begins the bits
    (`Deflate.Proofs.decodeFrom_ofLens` and `Deflate.Proofs.decodeFrom_sound`). -/
def decodeFrom (c : Code) (len code : Nat) (bits : List Bool) : Except Error (Nat × Nat) :=
  if 15 ≤ len then .error .invalidCode else
  match bits with
  | [] => .error .truncated
  | b :: rest =>
    let code' := 2 * code + (if b then 1 else 0)
    match c.entries.find? fun (_, l, k) => l == len + 1 && k == code' with
    | some (s, _, _) => .ok (s, len + 1)
    | none => decodeFrom c (len + 1) code' rest

/-- Reads one symbol with `decodeFrom`. -/
def decodeSymbol (c : Code) : Decoder Nat := do
  let r ← get
  match decodeFrom c 0 0 r.bits with
  | .ok (s, n) =>
    set ({ bits := r.bits.drop n, pos := r.pos + n } : Reader)
    pure s
  | .error e => fail e

/-- §3.2.2's example: lengths (2, 1, 3, 3) for A, B, C, D give codes 10, 0, 110, 111. -/
theorem codeOf_example_ABCD :
    [0, 1, 2, 3].map (codeOf [2, 1, 3, 3]) = [some 0b10, some 0b0, some 0b110, some 0b111] := by
  decide

/-- §3.2.2's second example: lengths (3, 3, 3, 3, 3, 2, 4, 4) for A to H. -/
theorem codeOf_example_ABCDEFGH :
    (List.range 8).map (codeOf [3, 3, 3, 3, 3, 2, 4, 4]) =
      [some 0b010, some 0b011, some 0b100, some 0b101, some 0b110, some 0b00,
       some 0b1110, some 0b1111] := by
  decide

end Deflate
