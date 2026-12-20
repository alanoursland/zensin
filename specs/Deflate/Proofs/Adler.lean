/- Deflate.Proofs.Adler: the byte-at-a-time Adler-32 in Zlib.lean is the checksum as RFC 1950
   §2.2 states it.

   Copyright (c) 2026 Alan Oursland. MIT License, see LICENSE at the repository root.
   Written from the definitions in specs/Deflate; see specs/Deflate/README.md. -/
import Deflate.Checksum

namespace Deflate.Proofs

open Deflate.Zlib

/-- The bytes as numbers. -/
def values (data : List UInt8) : List Nat := data.map UInt8.toNat

/-- §2.2, word for word: "s1 is the sum of all bytes, s2 is the sum of all s1 values ... s1
    is initialized to 1, s2 to zero". `s1Values` lists s1 after each byte. -/
def s1Values (data : List UInt8) : List Nat :=
  (List.range data.length).map fun k => 1 + (values (data.take (k + 1))).sum

/-- §2.2: "Both sums are done modulo 65521. ... The Adler-32 checksum is stored as
    s2*65536 + s1". -/
def adler32Sums (data : List UInt8) : Nat :=
  ((s1Values data).sum % adlerModulus) * 65536 + (1 + (values data).sum) % adlerModulus

/-- The step without the modulus. -/
def sumStep (s : Nat × Nat) (b : UInt8) : Nat × Nat :=
  (s.1 + b.toNat, s.2 + s.1 + b.toNat)

theorem foldl_adlerStep (data : List UInt8) (a b : Nat) :
    data.foldl adlerStep (a % adlerModulus, b % adlerModulus) =
      ((data.foldl sumStep (a, b)).1 % adlerModulus,
        (data.foldl sumStep (a, b)).2 % adlerModulus) := by
  induction data generalizing a b with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [← ih]
    simp only [adlerStep, sumStep, Nat.add_mod_mod, Nat.mod_add_mod]
    congr 2
    rw [Nat.add_assoc]

theorem foldl_sumStep (data : List UInt8) (a b : Nat) :
    data.foldl sumStep (a, b) =
      (a + (values data).sum,
        b + ((List.range data.length).map fun k => a + (values (data.take (k + 1))).sum).sum) := by
  induction data generalizing a b with
  | nil => simp [values]
  | cons x xs ih =>
    simp only [List.foldl_cons, sumStep, ih, values, List.map_cons, List.sum_cons,
      List.length_cons, List.range_succ_eq_map, List.map_map, List.take_succ_cons]
    simp only [Function.comp_def, List.take_zero, List.map_nil, List.sum_nil]
    refine Prod.ext (by simp only; omega) ?_
    simp only [Nat.succ_eq_add_one, Nat.add_zero, Nat.add_assoc]

/-- The checksum that `decompress` checks is Adler-32 as §2.2 defines it. -/
theorem adler32_eq_sums (data : List UInt8) : adler32 data = adler32Sums data := by
  have h := foldl_adlerStep data 1 0
  simp only [show (1 : Nat) % adlerModulus = 1 from rfl, show (0 : Nat) % adlerModulus = 0 from rfl]
    at h
  simp only [adler32, adler32Sums, h, foldl_sumStep, s1Values, Nat.zero_add]

/-- The checksum of no bytes is 1, the DICTID of an empty dictionary. -/
theorem adler32_nil : adler32 [] = 1 := rfl

end Deflate.Proofs
