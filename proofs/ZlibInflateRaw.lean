/- `inflate_raw` in examples/zlib_inflate.zs decodes a raw DEFLATE stream as `Deflate.inflate`
   does (RFC 1951).

   Copyright (c) 2026 Alan Oursland. MIT License, see LICENSE at the repository root. -/
import ZlibInflateBlocks

namespace Proofs.ZlibInflate

open Gen.ZlibInflate Deflate Deflate.Proofs Deflate.Relation

/-- `failure` never reports success. -/
theorem failure_ne_OK (m : MemState) : ∃ c, Gen.ZlibInflate.failure m = some (c, m) ∧ c ≠ OK := by
  unfold Gen.ZlibInflate.failure
  split
  · exact ⟨_, rfl, by decide⟩
  · exact ⟨_, rfl, by decide⟩

/-- When the output ran out of room, `failure` says so. -/
theorem failure_full {m : MemState} (h : Full m) : Gen.ZlibInflate.failure m = some (FULL, m) := by
  unfold Gen.ZlibInflate.failure
  have : (m.full 0#64 != 0#64) = true := by simpa [bne, Full] using h
  simp only [this, ite_true]

/-- The state `inflate_raw` and `zlib_decompress` start from, with `n` bytes of input. -/
abbrev fresh (m : MemState) (n : Word) : MemState :=
  (((m.set_in_len 0#64 n).set_full 0#64 0#64).set_out_len 0#64 0#64).set_out_start 0#64 0#64

theorem inflate_raw_spec {m : MemState} {inp : List UInt8} (hsmall : inp.length ≤ 2 ^ 20)
    (hbyte : ∀ i (h : i < inp.length), m.input (w i) &&& 255#64 = w inp[i].toNat)
    {fuel : Nat} (hf : 8 * inp.length + 70000 < fuel) :
    (∀ d, Deflate.inflate inp = .ok d → d.output.length ≤ 2 ^ 23 →
      ∃ m', inflate_raw m (w inp.length) fuel = some (OK, m') ∧ OutIs m' d.output.toArray ∧
        m'.out_start 0#64 = 0#64 ∧ m'.consumed 0#64 = w d.consumed) ∧
    (∀ d, Deflate.inflate inp = .ok d → 2 ^ 23 < d.output.length →
      ∃ m', inflate_raw m (w inp.length) fuel = some (FULL, m')) ∧
    (∀ e, Deflate.inflate inp = .error e →
      ∃ c m', inflate_raw m (w inp.length) fuel = some (c, m') ∧ c ≠ OK) := by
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
  unfold Deflate.inflate inflateAfter inflate_raw
  rw [show ([] : List UInt8).toArray = #[] from rfl]
  simp only [List.length_nil, List.drop_zero]
  cases hb : Deflate.blocks huffman #[] ⟨bitsOf inp, 0⟩ with
  | error e =>
    obtain ⟨m', hm'⟩ := herr e hb
    obtain ⟨c, hc, hne⟩ := failure_ne_OK m'
    simp only [hm', beq_self_eq_true, ite_true, hc]
    exact ⟨fun _ h => (nomatch h), fun _ h => (nomatch h), fun _ _ => ⟨c, m', rfl, hne⟩⟩
  | ok p =>
    obtain ⟨out, r'⟩ := p
    refine ⟨fun d h hd => ?_, fun d h hd => ?_, fun _ h => (nomatch h)⟩
    · simp only [Except.ok.injEq] at h
      subst h
      simp only [Array.length_toList] at hd
      obtain ⟨m', hm', hR', hO', hS'⟩ := (hok out r' hb).1 hd
      have hpos := hR'.pos
      have hle := hR'.le
      simp only [hm', ne_ERR (show 0 < 2 ^ 63 by omega), Bool.false_eq_true, ite_false]
      refine ⟨_, rfl, by rw [Array.toArray_toList]; exact hO'.of_eq rfl rfl,
        by show m'.out_start 0#64 = 0#64; rw [hS']; simp, ?_⟩
      simp only [MemState.set_consumed, beq_self_eq_true, ite_true, hpos, show (7#64) = w 7 from rfl, w_add,
        Nat.zero_add]
      rw [w_shr3 _ (by omega)]
    · simp only [Except.ok.injEq] at h
      subst h
      simp only [Array.length_toList] at hd
      obtain ⟨m', hm', hF⟩ := (hok out r' hb).2 hd
      simp only [hm', beq_self_eq_true, ite_true, failure_full hF]
      exact ⟨m', rfl⟩

/-- What `inflate_raw` reports as decoded is what the specification decodes: an `OK` result
    is always right. -/
theorem inflate_raw_sound {m m' : MemState} {inp : List UInt8} (hsmall : inp.length ≤ 2 ^ 20)
    (hbyte : ∀ i (h : i < inp.length), m.input (w i) &&& 255#64 = w inp[i].toNat)
    {fuel : Nat} (hf : 8 * inp.length + 70000 < fuel)
    (h : inflate_raw m (w inp.length) fuel = some (OK, m')) :
    ∃ d, Deflate.inflate inp = .ok d ∧ OutIs m' d.output.toArray ∧
      m'.out_start 0#64 = 0#64 ∧ m'.consumed 0#64 = w d.consumed := by
  obtain ⟨hok, hbig, herr⟩ := inflate_raw_spec hsmall hbyte hf
  cases hi : Deflate.inflate inp with
  | error e =>
    obtain ⟨c, m'', hc, hne⟩ := herr e hi
    rw [h] at hc; cases hc; exact absurd rfl hne
  | ok d =>
    by_cases hd : d.output.length ≤ 2 ^ 23
    · obtain ⟨m'', hc, hO, hS, hcons⟩ := hok d hi hd
      rw [h] at hc; cases hc
      exact ⟨d, rfl, hO, hS, hcons⟩
    · obtain ⟨m'', hc⟩ := hbig d hi (by omega)
      rw [h] at hc
      simp only [Option.some.injEq, Prod.mk.injEq] at hc
      exact absurd hc.1 (by decide)

/-- `BAD` from `inflate_raw` means the specification rejects the stream. (`FULL` means the
    output ran out of room; the stream may be valid or not.) -/
theorem inflate_raw_bad {m m' : MemState} {inp : List UInt8} (hsmall : inp.length ≤ 2 ^ 20)
    (hbyte : ∀ i (h : i < inp.length), m.input (w i) &&& 255#64 = w inp[i].toNat)
    {fuel : Nat} (hf : 8 * inp.length + 70000 < fuel)
    (h : inflate_raw m (w inp.length) fuel = some (BAD, m')) :
    ∃ e, Deflate.inflate inp = .error e := by
  obtain ⟨hok, hbig, -⟩ := inflate_raw_spec hsmall hbyte hf
  cases hi : Deflate.inflate inp with
  | error e => exact ⟨e, rfl⟩
  | ok d =>
    by_cases hd : d.output.length ≤ 2 ^ 23
    · obtain ⟨m'', hc, -⟩ := hok d hi hd
      rw [h] at hc
      simp only [Option.some.injEq, Prod.mk.injEq] at hc
      exact absurd hc.1 (by decide)
    · obtain ⟨m'', hc⟩ := hbig d hi (by omega)
      rw [h] at hc
      simp only [Option.some.injEq, Prod.mk.injEq] at hc
      exact absurd hc.1 (by decide)

end Proofs.ZlibInflate
