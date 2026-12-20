/- The proof suite of examples/zlib_inflate.zs: the decompressor written in Zensin agrees with
   the clean-room specification in specs/Deflate.

   The layers, each in its own file:
     ZlibInflateBits     `in_byte`, `read_bits`             refine `readBits`
     ZlibInflateHuffman  `decode`                           refines `decodeSymbol`
     ZlibInflateBuild    `build`                            refines `checkedCode`
     ZlibInflateOutput   `put`, `copy`                      append to `out`; `copy` refines `copyMatch`
     ZlibInflateCodes    the symbol loop                    refines `compressedData`
     ZlibInflateStored   `stored`                           refines `storedBlock`
     ZlibInflateFixed    `fixed`                            builds the fixed codes' tables
     ZlibInflateDynamic  `dynamic`                          refines `dynamicCodes`
     ZlibInflateBlocks   `blocks`                           refines `Deflate.blocks`
     ZlibInflateRaw      `inflate_raw`                      refines `Deflate.inflate`
     ZlibInflateZlib     `zlib_decompress`                  refines `Deflate.Zlib.decompress`

   This file states the results at the top, so that the proof gate audits their axioms. What
   they assume about the caller: the input is at most 1 MiB and sits in the `input` cells, a
   preset dictionary sits at the start of the window, and the fuel is large enough. The
   output cap is 8 MiB: a valid stream whose output (after its dictionary, if FDICT is set)
   doesn't fit gets `FULL`, which the specification doesn't do, and the theorems say exactly
   that. `BAD` always means the specification rejects the stream. The converse is not
   proved, and it fails for an invalid stream whose output runs out of room before its error
   is reached: that gets `FULL`.

   Copyright (c) 2026 Alan Oursland. MIT License, see LICENSE at the repository root. -/
import ZlibInflateZlib

namespace Proofs.ZlibInflate

open Gen.ZlibInflate Deflate Deflate.Zlib

/-- Raw DEFLATE (RFC 1951): `inflate_raw` decodes what the specification decodes, when it
    fits in the window, reports `FULL` when it doesn't fit, and rejects what the specification
    rejects. -/
theorem inflate_raw_correct {m : MemState} {inp : List UInt8} (hsmall : inp.length ≤ 2 ^ 20)
    (hbyte : ∀ i (h : i < inp.length), m.input (w i) &&& 255#64 = w inp[i].toNat)
    {fuel : Nat} (hf : 8 * inp.length + 70000 < fuel) :
    (∀ d, Deflate.inflate inp = .ok d → d.output.length ≤ 2 ^ 23 →
      ∃ m', inflate_raw m (w inp.length) fuel = some (OK, m') ∧ OutIs m' d.output.toArray ∧
        m'.out_start 0#64 = 0#64 ∧ m'.consumed 0#64 = w d.consumed) ∧
    (∀ d, Deflate.inflate inp = .ok d → 2 ^ 23 < d.output.length →
      ∃ m', inflate_raw m (w inp.length) fuel = some (FULL, m')) ∧
    (∀ e, Deflate.inflate inp = .error e →
      ∃ c m', inflate_raw m (w inp.length) fuel = some (c, m') ∧ c ≠ OK) :=
  inflate_raw_spec hsmall hbyte hf

/-- Raw DEFLATE: an `OK` from `inflate_raw` is always right. The output is the window from
    `out_start`, which is 0, to `out_len`. -/
theorem inflate_raw_ok_is_right {m m' : MemState} {inp : List UInt8}
    (hsmall : inp.length ≤ 2 ^ 20)
    (hbyte : ∀ i (h : i < inp.length), m.input (w i) &&& 255#64 = w inp[i].toNat)
    {fuel : Nat} (hf : 8 * inp.length + 70000 < fuel)
    (h : inflate_raw m (w inp.length) fuel = some (OK, m')) :
    ∃ d, Deflate.inflate inp = .ok d ∧ OutIs m' d.output.toArray ∧
      m'.out_start 0#64 = 0#64 ∧ m'.consumed 0#64 = w d.consumed :=
  inflate_raw_sound hsmall hbyte hf h

/-- zlib (RFC 1950): an `OK` from `zlib_decompress` is always right. The output is the
    window from `out_start` to `out_len`. -/
theorem zlib_ok_is_right {m m' : MemState} {inp : List UInt8} {dict? : Option (List UInt8)}
    {dict_n have_dict : Word} (hsmall : inp.length ≤ 2 ^ 20)
    (hbyte : ∀ i (h : i < inp.length), m.input (w i) &&& 255#64 = w inp[i].toNat)
    (hd : DictIs m dict_n have_dict dict?) {fuel : Nat}
    (hf : 8 * inp.length + 2 ^ 24 + 70000 < fuel)
    (h : zlib_decompress m (w inp.length) dict_n have_dict fuel = some (OK, m')) :
    ∃ d, decompress dict? inp = .ok d ∧ ∃ o, OutIs m' o ∧
      o.toList.drop (historyLength dict? inp) = d.output ∧ historyLength dict? inp ≤ o.size ∧
      m'.out_start 0#64 = w (historyLength dict? inp) ∧ m'.consumed 0#64 = w d.consumed :=
  zlib_decompress_sound hsmall hbyte hd hf h

/-- zlib: what the specification decompresses, `zlib_decompress` decompresses, when the
    output fits in the window after the history: the dictionary if FDICT is set, else none. -/
theorem zlib_accepts_what_spec_accepts {m : MemState} {inp : List UInt8}
    {dict? : Option (List UInt8)} {dict_n have_dict : Word} (hsmall : inp.length ≤ 2 ^ 20)
    (hbyte : ∀ i (h : i < inp.length), m.input (w i) &&& 255#64 = w inp[i].toNat)
    (hd : DictIs m dict_n have_dict dict?) {fuel : Nat}
    (hf : 8 * inp.length + 2 ^ 24 + 70000 < fuel) {d : Decompressed}
    (hs : decompress dict? inp = .ok d)
    (hfit : historyLength dict? inp + d.output.length ≤ 2 ^ 23) :
    ∃ m' o, zlib_decompress m (w inp.length) dict_n have_dict fuel = some (OK, m') ∧
      OutIs m' o ∧ o.toList.drop (historyLength dict? inp) = d.output ∧
      historyLength dict? inp ≤ o.size ∧ m'.out_start 0#64 = w (historyLength dict? inp) ∧
      m'.consumed 0#64 = w d.consumed :=
  zlib_decompress_complete hsmall hbyte hd hf hs hfit

/-- zlib: what the specification rejects, `zlib_decompress` rejects. -/
theorem zlib_rejects_what_spec_rejects {m : MemState} {inp : List UInt8}
    {dict? : Option (List UInt8)} {dict_n have_dict : Word} (hsmall : inp.length ≤ 2 ^ 20)
    (hbyte : ∀ i (h : i < inp.length), m.input (w i) &&& 255#64 = w inp[i].toNat)
    (hd : DictIs m dict_n have_dict dict?) {fuel : Nat}
    (hf : 8 * inp.length + 2 ^ 24 + 70000 < fuel) {e : Zlib.Error}
    (hs : decompress dict? inp = .error e) :
    ∃ c m', zlib_decompress m (w inp.length) dict_n have_dict fuel = some (c, m') ∧ c ≠ OK :=
  zlib_decompress_rejects hsmall hbyte hd hf hs

/-- Raw DEFLATE: `BAD` from `inflate_raw` means the specification rejects the stream. A stream
    the specification rejects can still get `FULL`, if its output runs out of room before the
    error is reached. -/
theorem inflate_raw_bad_is_invalid {m m' : MemState} {inp : List UInt8}
    (hsmall : inp.length ≤ 2 ^ 20)
    (hbyte : ∀ i (h : i < inp.length), m.input (w i) &&& 255#64 = w inp[i].toNat)
    {fuel : Nat} (hf : 8 * inp.length + 70000 < fuel)
    (h : inflate_raw m (w inp.length) fuel = some (BAD, m')) :
    ∃ e, Deflate.inflate inp = .error e :=
  inflate_raw_bad hsmall hbyte hf h

/-- zlib: `BAD` from `zlib_decompress` means the specification rejects the stream. -/
theorem zlib_bad_is_invalid {m m' : MemState} {inp : List UInt8} {dict? : Option (List UInt8)}
    {dict_n have_dict : Word} (hsmall : inp.length ≤ 2 ^ 20)
    (hbyte : ∀ i (h : i < inp.length), m.input (w i) &&& 255#64 = w inp[i].toNat)
    (hd : DictIs m dict_n have_dict dict?) {fuel : Nat}
    (hf : 8 * inp.length + 2 ^ 24 + 70000 < fuel)
    (h : zlib_decompress m (w inp.length) dict_n have_dict fuel = some (BAD, m')) :
    ∃ e, decompress dict? inp = .error e :=
  zlib_decompress_bad hsmall hbyte hd hf h

end Proofs.ZlibInflate
