/- The output of examples/zlib_inflate.zs: `put` appends the byte that the specification
   pushes, and `copy` makes the copy that `Deflate.copyMatch` makes (RFC 1951 §3.2.3).

   Copyright (c) 2026 Alan Oursland. MIT License, see LICENSE at the repository root. -/
import ZlibInflateBuild

namespace Proofs.ZlibInflate

open Gen.ZlibInflate Deflate Deflate.Proofs Deflate.Relation

/-- The module's input, bit position and decoding tables are as in `m`: what a write to the
    output leaves alone. -/
structure Keeps (m m' : MemState) : Prop where
  input : m'.input = m.input
  in_len : m'.in_len = m.in_len
  bitpos : m'.bitpos = m.bitpos
  hcount : m'.hcount = m.hcount
  hsym : m'.hsym = m.hsym
  out_start : m'.out_start = m.out_start

theorem Keeps.refl (m : MemState) : Keeps m m := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem Keeps.trans {a b c : MemState} (h1 : Keeps a b) (h2 : Keeps b c) : Keeps a c :=
  ⟨h2.input.trans h1.input, h2.in_len.trans h1.in_len, h2.bitpos.trans h1.bitpos,
    h2.hcount.trans h1.hcount, h2.hsym.trans h1.hsym, h2.out_start.trans h1.out_start⟩

theorem Reading.of_keeps {m m' : MemState} {inp : List UInt8} {base : Nat} {r : Reader}
    (h : Reading m inp base r) (k : Keeps m m') : Reading m' inp base r :=
  ⟨h.input.of_eq k.in_len k.input, h.bits, k.bitpos ▸ h.pos, h.le⟩

theorem TableFor.of_keeps {m m' : MemState} {c : Nat} {lens : List Nat} (h : TableFor m c lens)
    (k : Keeps m m') : TableFor m' c lens :=
  h.of_eq k.hcount k.hsym

/-- `window[0 ..]` holds the bytes `a`. -/
def WinIs (m : MemState) (a : Array UInt8) : Prop :=
  ∀ i (h : i < a.size), m.window (w i) = w a[i].toNat

/-- The output so far is `out`: the module's window holds it and `out_len` is its length. -/
structure OutIs (m : MemState) (out : Array UInt8) : Prop where
  len : m.out_len 0#64 = w out.size
  cap : out.size ≤ 2 ^ 23
  win : WinIs m out

/-- What reading leaves alone: the output. -/
theorem OutIs.of_eq {m m' : MemState} {out : Array UInt8} (h : OutIs m out)
    (h1 : m'.out_len = m.out_len) (h2 : m'.window = m.window) : OutIs m' out :=
  ⟨h1 ▸ h.len, h.cap, fun i hi => h2 ▸ h.win i hi⟩

theorem OutIs.atPos {m : MemState} {out : Array UInt8} (h : OutIs m out) (q : Nat) :
    OutIs (atPos m q) out :=
  h.of_eq rfl rfl

theorem toNat_toUInt8 {v : Nat} (h : v < 256) : v.toUInt8.toNat = v := by
  simp [Nat.toUInt8, UInt8.toNat, UInt8.ofNat, Nat.mod_eq_of_lt h]

theorem w_and255 {x : Nat} (h : x < 256) : w x &&& 255#64 = w x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, w_toNat (by omega), show (255#64).toNat = 2 ^ 8 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  omega

/-! ## `put` -/

theorem put_ok {m : MemState} {out : Array UInt8} {v : Nat} (h : OutIs m out) (hv : v < 256)
    (hc : out.size < 2 ^ 23) :
    ∃ m', put m (w v) = some (0#64, m') ∧ OutIs m' (out.push v.toUInt8) ∧ Keeps m m' := by
  have hcap : ¬ (OUT_CAP ≤ w out.size) := by
    rw [show OUT_CAP = w (2 ^ 23) from rfl, BitVec.le_def, w_toNat (by omega), w_toNat (by omega)]
    omega
  refine ⟨(m.set_window (w out.size) (w v)).set_out_len 0#64 (w (out.size + 1)), ?_, ⟨?_, ?_, ?_⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  · unfold put
    simp only [h.len, hcap, ite_False_eq_True, decide_false, Bool.false_eq_true, ite_false]
    rw [show (1#64) = w 1 from rfl, w_add]
  · simp [MemState.set_out_len]
  · simp; omega
  · intro i hi
    simp only [Array.size_push] at hi
    by_cases hi' : i = out.size
    · subst hi'
      simp [MemState.set_out_len, MemState.set_window, toNat_toUInt8 hv]
    · have hlt : i < out.size := by omega
      have : w i ≠ w out.size := w_ne (by omega) (by have := h.cap; omega) hi'
      simp [MemState.set_out_len, MemState.set_window, this, Array.getElem_push_lt hlt, h.win i hlt]

/-- The output ran out of room: `failure` will report `FULL`. -/
def Full (m : MemState) : Prop := m.full 0#64 ≠ 0#64

theorem full_set (m : MemState) : Full (m.set_full 0#64 1#64) := by
  simp [Full, MemState.set_full]

theorem put_full {m : MemState} {out : Array UInt8} {v : Nat} (h : OutIs m out)
    (hc : 2 ^ 23 ≤ out.size) : ∃ m', put m (w v) = some (ERR, m') ∧ Full m' := by
  have hcap : OUT_CAP ≤ w out.size := by
    rw [show OUT_CAP = w (2 ^ 23) from rfl, BitVec.le_def, w_toNat (by omega),
      w_toNat (by have := h.cap; omega)]
    omega
  refine ⟨m.set_full 0#64 1#64, ?_, full_set m⟩
  unfold put
  simp only [h.len, hcap, decide_true, ite_true]

/-! ## `copy` -/

/-- The first `k` bytes of a copy from `d` bytes back. -/
def copied (out : Array UInt8) (d : Nat) (k : Nat) : Array UInt8 :=
  (List.range k).foldl (fun o i => o.push o[out.size - d + i]!) out

theorem copied_succ (out : Array UInt8) (d k : Nat) :
    copied out d (k + 1) = (copied out d k).push (copied out d k)[out.size - d + k]! := by
  simp [copied, List.range_succ, List.foldl_append]

theorem size_copied (out : Array UInt8) (d : Nat) : ∀ k, (copied out d k).size = out.size + k
  | 0 => by simp [copied]
  | k + 1 => by rw [copied_succ, Array.size_push, size_copied out d k]; omega

theorem copyMatch_eq (out : Array UInt8) {d : Nat} (hd : d ≤ out.size) (len : Nat) :
    copyMatch out d len = pure (copied out d len) := by
  unfold copyMatch
  simp [show ¬ d > out.size by omega, copied]

theorem copy_loop {d P len : Nat} (out : Array UInt8) (hP : P = out.size) (hd1 : 1 ≤ d)
    (hd : d ≤ P) (hcap : P + len ≤ 2 ^ 23) :
    ∀ k K fuel (m : MemState), K + k = len → k < fuel → WinIs m (copied out d K) →
    ∃ W, copy.__loop_0 (w d) (w (P + len)) fuel m (w (P + K)) =
        some (.next ({ m with window := W }, w (P + len))) ∧
      WinIs { m with window := W } (copied out d len) := by
  intro k
  induction k with
  | zero =>
    intro K fuel m hK hf hw
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    simp only [Nat.add_zero] at hK; subst hK
    refine ⟨m.window, ?_, hw⟩
    rw [copy.__loop_0.eq_2]; simp
  | succ k ih =>
    intro K fuel m hK hf hw
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    rw [copy.__loop_0.eq_2]
    have hgo : w (P + K) < w (P + len) := by
      rw [BitVec.lt_def, w_toNat (by omega), w_toNat (by omega)]; omega
    simp only [hgo, ite_true]
    have hsz := size_copied out d K
    have hidx : P + K - d < (copied out d K).size := by omega
    rw [w_sub (by omega) (by omega), hw _ hidx, w_and255 (UInt8.toNat_lt _),
      show (1#64) = w 1 from rfl, w_add]
    have hw' : WinIs (m.set_window (w (P + K)) (w (copied out d K)[P + K - d].toNat))
        (copied out d (K + 1)) := by
      intro i hi
      rw [size_copied] at hi
      have e : (copied out d (K + 1)) = (copied out d K).push (copied out d K)[P + K - d] := by
        rw [copied_succ, show out.size - d + K = P + K - d by omega, getElem!_pos (copied out d K) (P + K - d) hidx]
      simp only [e]
      by_cases hi' : i = P + K
      · subst hi'
        simp [MemState.set_window, hP]
        rw [Array.getElem_push]; simp [hsz]
      · have hlt : i < (copied out d K).size := by omega
        have : w i ≠ w (P + K) := w_ne (by omega) (by omega) hi'
        simp [MemState.set_window, this, Array.getElem_push_lt hlt, hw i hlt]
    obtain ⟨W, hloop, hW⟩ := ih (K + 1) f _ (by omega) (by omega) hw'
    rw [show P + K + 1 = P + (K + 1) by omega]
    exact ⟨W, by rw [hloop]; rfl, hW⟩

theorem copy_far {m : MemState} {out : Array UInt8} {d len fuel : Nat} (h : OutIs m out)
    (hd64 : d < 2 ^ 64) (hd : out.size < d) : copy m (w d) (w len) fuel = some (ERR, m) := by
  have hlt : w out.size < w d := by
    rw [BitVec.lt_def, w_toNat (by have := h.cap; omega), w_toNat hd64]; exact hd
  unfold copy
  simp [h.len, hlt]

theorem copy_ok {m : MemState} {out : Array UInt8} {d len fuel : Nat} (h : OutIs m out)
    (hd1 : 1 ≤ d) (hd : d ≤ out.size) (hcap : out.size + len ≤ 2 ^ 23) (hf : len < fuel) :
    ∃ m', copy m (w d) (w len) fuel = some (0#64, m') ∧ OutIs m' (copied out d len) ∧
      Keeps m m' := by
  have hc := h.cap
  have h0 : (w d == 0#64) = false := by
    rw [show (0#64) = w 0 from rfl, w_beq (by omega) (by omega)]; simp; omega
  have hnf : ¬ (w out.size < w d) := by
    rw [BitVec.lt_def, w_toNat (by omega), w_toNat (by omega)]; omega
  have hnc : ¬ (OUT_CAP < w out.size) := by
    rw [show OUT_CAP = w (2 ^ 23) from rfl, BitVec.lt_def, w_toNat (by omega), w_toNat (by omega)]
    omega
  have hnl : ¬ (OUT_CAP - w out.size < w len) := by
    rw [show OUT_CAP = w (2 ^ 23) from rfl, w_sub (by omega) (by omega), BitVec.lt_def,
      w_toNat (by omega), w_toNat (by omega)]
    omega
  obtain ⟨W, hloop, hW⟩ := copy_loop out rfl hd1 hd hcap len 0 fuel m (by omega) hf
    (by unfold copied; exact h.win)
  refine ⟨({ m with window := W } : MemState).set_out_len 0#64 (w (out.size + len)), ?_, ⟨?_, ?_, ?_⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  · unfold copy
    simp only [h.len, h0, hnf, hnc, hnl, Bool.false_or, Bool.or_false, decide_false,
      Bool.false_eq_true, ite_false, ite_False_eq_True, w_add]
    simp only [Nat.add_zero] at hloop
    rw [hloop]
  · simp [MemState.set_out_len, size_copied]
  · rw [size_copied]; exact hcap
  · intro i hi; exact hW i hi

theorem copy_full {m : MemState} {out : Array UInt8} {d len fuel : Nat} (h : OutIs m out)
    (hd1 : 1 ≤ d) (hd : d ≤ out.size) (hl : len < 2 ^ 64) (hcap : 2 ^ 23 < out.size + len) :
    ∃ m', copy m (w d) (w len) fuel = some (ERR, m') ∧ Full m' := by
  have hc := h.cap
  have h0 : (w d == 0#64) = false := by
    rw [show (0#64) = w 0 from rfl, w_beq (by omega) (by omega)]; simp; omega
  have hnf : ¬ (w out.size < w d) := by
    rw [BitVec.lt_def, w_toNat (by omega), w_toNat (by omega)]; omega
  have hl' : OUT_CAP - w out.size < w len := by
    rw [show OUT_CAP = w (2 ^ 23) from rfl, w_sub (by omega) (by omega), BitVec.lt_def,
      w_toNat (by omega), w_toNat hl]
    omega
  refine ⟨m.set_full 0#64 1#64, ?_, full_set m⟩
  unfold copy
  simp only [h.len, h0, hnf, hl', Bool.false_or, Bool.or_true, decide_false, decide_true,
    Bool.false_eq_true, ite_false, ite_true, ite_False_eq_True]

end Proofs.ZlibInflate
