/- Deflate.Huffman: canonical Huffman codes (RFC 1951 §3.2.2).

   Part of a specification of the DEFLATE format, written from RFC 1951
   and its errata only. See specs/Deflate/README.md.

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
   changes, and each is marked `DECISION`.
-/
import Deflate.Bits

namespace Deflate

/-- §3.2.2 step 1: `bl_count[N]`, the number of symbols whose code length is `N`, with
    `bl_count[0] = 0`. `lens[s]` is the code length of symbol `s`, and 0 means unused. -/
def blCount (lens : List Nat) (n : Nat) : Nat :=
  if n = 0 then 0 else (lens.filter (· == n)).length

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
  | some len => some (nextCode lens len + ((lens.take s).filter (· == len)).length)

/-- The code lengths form a prefix code: each code that §3.2.2 assigns fits in its length.

    DECISION: the RFC doesn't say what a decoder does with lengths that don't form a prefix
    code ("oversubscribed" lengths, such as three codes of length 1). They are rejected.

    DECISION: lengths that leave some bit patterns unused ("incomplete" codes) are accepted,
    and reading an unused pattern rejects the stream (`Error.invalidCode`). The RFC requires
    this for a single distance code of length 1 (§3.2.7), and doesn't otherwise mention
    incomplete codes. -/
def codesFit (lens : List Nat) : Bool :=
  (List.range lens.length).all fun s =>
    match codeOf lens s, lens[s]? with
    | some code, some len => code < 2 ^ len
    | _, _ => true

/-- A code, listed as (symbol, length, code) for each used symbol. -/
structure Code where
  entries : List (Nat × Nat × Nat)

def Code.ofLens (lens : List Nat) : Code where
  entries := (List.range lens.length).filterMap fun s =>
    match codeOf lens s, lens[s]? with
    | some code, some len => some (s, len, code)
    | _, _ => none

/-- §3.1.1: "Huffman codes are packed starting with the most-significant bit of the code."
    Reads bits one at a time and returns the symbol whose code they spell. For a prefix code
    at most one symbol matches, so this is the unique symbol whose code is a prefix of the
    remaining bits. No length in DEFLATE exceeds 15 bits. -/
def decodeSymbol (c : Code) : Decoder Nat := do
  let mut code := 0
  for len in List.range' 1 15 do
    let b ← readBit
    code := 2 * code + (if b then 1 else 0)
    match c.entries.find? fun (_, l, k) => l == len && k == code with
    | some (s, _, _) => return s
    | none => pure ()
  fail .invalidCode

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
