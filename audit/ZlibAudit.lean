/- Audit scratch file for the zlib_inflate proof suite (not part of the build).
   Run: lake env lean audit/ZlibAudit.lean -/
import ZlibInflate

open Gen.ZlibInflate Proofs.ZlibInflate Deflate Deflate.Zlib

#print axioms Proofs.ZlibInflate.inflate_raw_correct
#print axioms Proofs.ZlibInflate.inflate_raw_ok_is_right
#print axioms Proofs.ZlibInflate.zlib_ok_is_right
#print axioms Proofs.ZlibInflate.zlib_accepts_what_spec_accepts
#print axioms Proofs.ZlibInflate.zlib_rejects_what_spec_rejects

namespace Audit

/-- A host state: the input at `input[0 ..]`, the dictionary at `window[0 ..]`, and garbage
    (all ones) everywhere else, including the high bits of the u8 cells. -/
def junk : Word := 0xFFFFFFFFFFFFFFFF#64

def mkMem (inp dict : List UInt8) : MemState where
  input := fun i => if h : i.toNat < inp.length then
      (BitVec.ofNat 64 (inp[i.toNat]'h).toNat) ||| 0xFF00#64 else junk
  window := fun i => if h : i.toNat < dict.length then BitVec.ofNat 64 (dict[i.toNat]'h).toNat
      else junk
  in_len := fun _ => junk
  bitpos := fun _ => junk
  out_len := fun _ => junk
  out_start := fun _ => junk
  consumed := fun _ => junk
  full := fun _ => junk
  lens := fun _ => junk
  hcount := fun _ => junk
  hsym := fun _ => junk
  next := fun _ => junk

/-- The input hypothesis holds for `mkMem` (even with high garbage bits in each input cell). -/
theorem mkMem_hbyte (inp dict : List UInt8) (hsmall : inp.length ≤ 2 ^ 20) :
    ∀ i (h : i < inp.length), (mkMem inp dict).input (w i) &&& 255#64 = w inp[i].toNat := by
  intro i h
  have hi : (w i).toNat = i := w_toNat (by omega)
  simp only [mkMem, hi, h, dite_true]
  apply BitVec.eq_of_toNat_eq
  have hb := UInt8.toNat_lt inp[i]
  simp [BitVec.toNat_and, BitVec.toNat_or, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : inp[i].toNat < 2^64)]
  rw [show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  rw [Nat.or_mod_two_pow]
  simp [Nat.mod_eq_of_lt hb]

/-- `DictIs` holds for `mkMem` with the dictionary present, and with none. -/
theorem mkMem_dict (inp dict : List UInt8) (hd : dict.length ≤ 2 ^ 23) :
    DictIs (mkMem inp dict) (w dict.length) 1#64 (some dict) := by
  refine ⟨rfl, rfl, hd, ?_⟩
  intro k hk
  have hm : k % 18446744073709551616 = k := Nat.mod_eq_of_lt (by omega)
  simp [mkMem, hm, hk]

theorem mkMem_nodict (inp : List UInt8) : DictIs (mkMem inp []) 0#64 0#64 none := by
  simp [DictIs]

end Audit

namespace Audit
/-- zlib.compress(b"hi") -/
def hiZ : List UInt8 := [120, 156, 203, 200, 4, 0, 1, 59, 0, 210]

theorem spec_hi_b : (match decompress none hiZ with
    | .ok d => d.output == [104, 105] && d.consumed == 10 | .error _ => false) = true := by
  decide +kernel

theorem spec_hi : decompress none hiZ = .ok { output := [104, 105], consumed := 10 } := by
  have := spec_hi_b
  revert this
  cases decompress none hiZ with
  | error e => simp
  | ok d => cases d; simp_all

/-- The headline theorem instantiated: on the concrete junk-filled state, the model says OK and
    the bytes from out_start to out_len are "hi". -/
example : ∃ m', zlib_decompress (mkMem hiZ []) (w hiZ.length) 0#64 0#64 (2 ^ 25) = some (OK, m') ∧
    ∃ hl o, OutIs m' o ∧ o.toList.drop hl = [104, 105] ∧ m'.out_start 0#64 = w hl := by
  obtain ⟨m', hl, o, h1, h2, h3, -, h5, -⟩ :=
    zlib_accepts_what_spec_accepts (by decide) (mkMem_hbyte hiZ [] (by decide)) (mkMem_nodict hiZ)
      (fuel := 2 ^ 25) (by decide) spec_hi (by decide)
  exact ⟨m', h1, hl, o, h2, h3, h5⟩
end Audit

-- Run the model itself (compiled evaluation, evidence only).
def runZ (inp dict : List UInt8) (hd : Bool) : Word × List Nat :=
  match zlib_decompress (Audit.mkMem inp dict) (w inp.length) (w dict.length) (if hd then 1#64 else 0#64) (2 ^ 25) with
  | none => (0xdead#64, [])
  | some (c, m) => (c, ((List.range (m.out_len 0#64).toNat).drop (m.out_start 0#64).toNat).map fun i => (m.window (w i)).toNat)
#eval runZ Audit.hiZ [] false
#eval runZ [120, 187, 6, 44, 2, 21, 203, 128, 19, 0, 22, 188, 4, 41] [104,101,108,108,111] true
#eval runZ [120, 187, 6, 44, 2, 21, 203, 128, 19, 0, 22, 188, 4, 41] [104,101,108,108,79] true

namespace Audit
/-- Finding: `inflate_raw_ok_is_right` doesn't say where the output starts, but the host reads
    from `out_start`. It does hold that `out_start` is 0; this closes the gap from the suite's own
    lemmas (`blocks_spec` carries `out_start`, `inflate_raw_spec` drops it). -/
theorem inflate_raw_ok_out_start {m m' : MemState} {inp : List UInt8} (hsmall : inp.length ≤ 2 ^ 20)
    (hbyte : ∀ i (h : i < inp.length), m.input (w i) &&& 255#64 = w inp[i].toNat)
    {fuel : Nat} (hf : 8 * inp.length + 70000 < fuel)
    (h : inflate_raw m (w inp.length) fuel = some (OK, m')) : m'.out_start 0#64 = 0#64 := by
  have hR : Reading ((fresh m (w inp.length)).set_bitpos 0#64 0#64) inp 0 ⟨bitsOf inp, 0⟩ :=
    ⟨⟨hsmall, by simp [MemState.set_bitpos, MemState.set_out_start, MemState.set_out_len,
        MemState.set_full, MemState.set_in_len], hbyte⟩,
      by simp, by simp [MemState.set_bitpos], by simp⟩
  have hO : OutIs (fresh m (w inp.length)) #[] :=
    ⟨by simp [MemState.set_out_start, MemState.set_out_len], by simp,
      fun i h => absurd h (by simp)⟩
  have hl := length_bitsOf inp
  obtain ⟨hok, herr⟩ := blocks_spec (base := 0) (by decide) hR hO (fuel := fuel)
    (by simp only [hl]; omega)
  obtain ⟨d, hd, hOd, -⟩ := inflate_raw_ok_is_right hsmall hbyte hf h
  unfold Deflate.inflate inflateAfter at hd
  rw [show ([] : List UInt8).toArray = #[] from rfl] at hd
  cases hb : Deflate.blocks huffman #[] ⟨bitsOf inp, 0⟩ with
  | error e => rw [hb] at hd; cases hd
  | ok p =>
    obtain ⟨out, r'⟩ := p
    rw [hb] at hd; simp only [Except.ok.injEq] at hd; subst hd
    have hsz : out.size ≤ 2 ^ 23 := by have := hOd.cap; simpa using this
    obtain ⟨m₂, hm₂, -, -, hS⟩ := (hok out r' hb).1 hsz
    unfold inflate_raw at h
    simp only [hm₂, ne_ERR (show 0 < 2 ^ 63 by omega), Bool.false_eq_true, ite_false,
      Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.2]
    simp [MemState.set_consumed, hS, MemState.set_out_start]
end Audit
