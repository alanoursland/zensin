import Std.Tactic.BVDecide
import Gen.LspServer

namespace Proofs.LspServer
open Gen.LspServer

/-- Data-independent control of one input step. The source checker in
    scripts/check_lsp.lean expands direct calls in declaration order.
    Branches may take either path and loops may exit at any test. -/
inductive Plan where
  | op
  | seq (left right : Plan)
  | branch (yes no : Plan)
  | loop (ticks : Word) (test body : Plan)
  deriving Inhabited

def weight : Plan → Nat
  | .op => 1
  | .seq a b => 1 + weight a + weight b
  | .branch a b => 1 + max (weight a) (weight b)
  | .loop t g b => (t.toNat + 1) * (1 + weight g) + t.toNat * weight b

def remaining (stack : List Plan) : Nat := (stack.map weight).sum

/-- An upper envelope for evaluation. It charges even the skipped side of
    short-circuit operators and the suffix following an early return. -/
inductive Step : List Plan → List Plan → Prop where
  | op {k} : Step (.op :: k) k
  | seq {k a b} : Step (.seq a b :: k) (a :: b :: k)
  | left {k a b} : Step (.branch a b :: k) (a :: k)
  | right {k a b} : Step (.branch a b :: k) (b :: k)
  | stop {k t g b} : Step (.loop t g b :: k) (g :: k)
  | more {k g b} {t : Word} (positive : t > 0#64) :
      Step (.loop t g b :: k) (g :: b :: .loop (t - 1#64) g b :: k)

theorem tick_decreases (t : Word) (positive : t > 0#64) :
    (t - 1#64).toNat + 1 = t.toNat := by
  have h : 1#64 ≤ t := by bv_decide
  rw [BitVec.toNat_sub_of_le h]
  simp only [BitVec.lt_def] at positive
  simp
  omega

theorem step_decreases (s s' : List Plan) (h : Step s s') :
    remaining s' < remaining s := by
  cases h with
  | stop =>
    simp only [remaining, List.map_cons, List.sum_cons, weight, Nat.succ_mul]
    omega
  | more positive =>
    have ht := tick_decreases _ positive
    simp only [remaining, List.map_cons, List.sum_cons, weight]
    conv => rhs; rw [← ht]
    simp only [Nat.succ_mul]
    omega
  | _ => simp [remaining, weight] <;> omega

/-- No input, including a malformed document, can select an infinite path. -/
theorem well_founded : WellFounded (fun s' s => Step s s') :=
  Subrelation.wf (fun h => step_decreases _ _ h) (measure remaining).wf

inductive Trace : List Plan → Nat → Prop where
  | done {k} : Trace k 0
  | next {k j n} : Step k j → Trace j n → Trace k (n + 1)

theorem bounded_trace (k : List Plan) (n : Nat) (h : Trace k n) :
    n ≤ remaining k := by
  induction h with
  | done => omega
  | next h _ ih => exact Nat.lt_of_le_of_lt ih (step_decreases _ _ h)

/-- Every retry in the actual generated entry point consumed input. Even a
    partial header or body cannot cause the host pump to spin at EOF. -/
theorem retry_consumes_input (ext : ExtEnv) (m m' : MemState) (fuel : Nat)
    (h : lsp_step ext m fuel = some (2#64, m')) :
    let n := (ext.lsp_read m (MemState.slice_chunk 0 4096) 4096).1
    0 < n ∧ n ≤ 4096 := by
  unfold lsp_step at h
  generalize ext.lsp_read m (MemState.slice_chunk 0 4096) 4096 = read at *
  obtain ⟨n, after⟩ := read
  change 0 < n ∧ n ≤ 4096
  by_cases over : 4096#64 < n
  · simp only [over, ite_true, Option.some.injEq, Prod.mk.injEq] at h
    exact absurd h.1 (by decide)
  by_cases zero : n = 0
  · subst n
    simp at h
    split at h
    · split at h <;> simp at h
    · simp at h
  bv_decide

/-- A prefix of a finite session with an arbitrary host and arbitrary
    branches at every read. Charge each retry its actual byte count. The
    final step may include a truncated frame, EOF, or early exit. -/
inductive Session (p : Plan) : MemState → Nat → Nat → Prop where
  | last {m bytes cost} : Trace [p] cost → Session p m bytes cost
  | retry {m m' bytes cost rest fuel} (ext : ExtEnv)
      (again : lsp_step ext m fuel = some (2#64, m'))
      (trace : Trace [p] cost) (tail : Session p m' bytes rest) :
      Session p m ((ext.lsp_read m (MemState.slice_chunk 0 4096) 4096).1.toNat + bytes)
        (cost + rest)

theorem stream_bound (p : Plan) (m : MemState) (bytes cost : Nat)
    (h : Session p m bytes cost) : cost ≤ (bytes + 1) * weight p := by
  induction h with
  | last trace =>
    have h := bounded_trace _ _ trace
    simp only [remaining, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.add_zero] at h
    rw [Nat.succ_mul]
    omega
  | @retry m m' bytes cost rest fuel ext again trace _ ih =>
    have h : cost ≤ weight p := by simpa [remaining] using bounded_trace _ _ trace
    have pos := (retry_consumes_input ext m m' fuel again).1
    have one : 1 ≤ (ext.lsp_read m (MemState.slice_chunk 0 4096) 4096).1.toNat := by
      apply Nat.succ_le_of_lt
      simpa [BitVec.lt_def] using pos
    rw [Nat.add_assoc, Nat.add_mul]
    exact Nat.add_le_add (Nat.le_trans h (by simpa using Nat.mul_le_mul_right (weight p) one)) ih

/-- On every input, even if the cursor already overflowed, the generated
    writer either touches exactly one in-range byte or latches failure. -/
theorem writer_safe (m : MemState) (ch : Word) :
    ∃ m', put m ch = some ((), m') ∧
      (∀ i, m'.output i ≠ m.output i → i < OUTPUT_MAX ∧ m'.output i < 256) ∧
      (m'.out_pos 0 = BAD ∨ m'.out_pos 0 ≤ OUTPUT_MAX) := by
  by_cases h : m.out_pos 0#64 < OUTPUT_MAX
  · refine ⟨(m.set_output (m.out_pos 0#64) (ch &&& 255#64)).set_out_pos 0
      (m.out_pos 0#64 + 1), by simp [put, h], ?_, Or.inr ?_⟩
    · intro i hi
      by_cases he : i = m.out_pos 0#64
      · subst i
        exact ⟨h, by simp; bv_decide⟩
      · simp [he] at hi
    · simp
      bv_decide
  · refine ⟨m.set_out_pos 0 BAD, by simp [put, h], ?_, Or.inl (by simp)⟩
    simp

theorem packet_read_total (m : MemState) (i : Word) :
    packet_at m i = some ((if i < BODY_MAX then m.packet i &&& 255#64 else 0), m) := by
  by_cases h : i < BODY_MAX <;> simp [packet_at, h]

theorem decoded_write_isolated (m : MemState) (i ch : Word) :
    ∃ m', store_unit m i ch = some ((), m') ∧
      ∀ j, m'.units j ≠ m.units j → j = i ∧ j < BODY_MAX := by
  by_cases h : i < BODY_MAX
  · refine ⟨m.set_units i ch, by simp [store_unit, h], ?_⟩
    intro j hj
    by_cases he : j = i
    · exact ⟨he, he.symm ▸ h⟩
    · simp [he] at hj
  · exact ⟨m, by simp [store_unit, h], by simp⟩

end Proofs.LspServer
