/- Authored Stateful Indirect-Dispatch, Local-Lens (`#acc`), and Telemetry Isolation Theorems
   for `examples/trap_dispatch.zs` over `Gen.TrapDispatch.MemState`.
   Checked in under `proofs/`; routine `must` and UB obligations are auto-discharged
   in `build/lean/Gate/TrapDispatchGate.lean` via `zs_discharge_or`. -/

import Std.Tactic.BVDecide
import Gen.TrapDispatch

namespace Proofs.TrapDispatch
open Gen.TrapDispatch

private theorem clamp_sub_le_lhs (a b : Word) :
    sys_clamp_sub a b <= a := by
  unfold sys_clamp_sub
  split <;> bv_decide

/-- Stateful correctness & telemetry counter isolation for `SYS_ADD` (`#sys_add` indirect call):
    Dispatching `SYS_ADD` computes `arg0 + arg1` through the `#acc` stack-cell lens, increments
    `syscall_stats[0]` by `1`, and leaves every other counter `k ≠ 0` strictly unchanged. -/
theorem dispatch_sys_add_correct_and_isolated
    (mem : Gen.TrapDispatch.MemState) (arg0 arg1 : Word) :
    ∃ mem' : Gen.TrapDispatch.MemState,
      dispatch_syscall mem SYS_ADD arg0 arg1 = some (arg0 + arg1, mem') ∧
      mem'.syscall_stats (0#64) = mem.syscall_stats (0#64) + (1#64) ∧
      (∀ k : Word, k ≠ (0#64) → mem'.syscall_stats k = mem.syscall_stats k) := by
  dsimp only [dispatch_syscall, bump_counter, sys_add, SYS_ADD,
    MemState.ref_syscall_stats, MemState.set_syscall_stats]
  simp only [beq_self_eq_true, ↓reduceIte]
  refine ⟨_, rfl, rfl, ?_⟩
  intro k hNe
  have hBeq : (k == (0#64)) = false := beq_eq_false_iff_ne.mpr hNe
  simp [hBeq]

/-- Stateful correctness & telemetry counter isolation for `SYS_XOR` (`#sys_xor` indirect call):
    Dispatching `SYS_XOR` computes `arg0 ^^^ arg1` through the `#acc` stack-cell lens, increments
    `syscall_stats[1]` by `1`, and leaves every other counter `k ≠ 1` strictly unchanged. -/
theorem dispatch_sys_xor_correct_and_isolated
    (mem : Gen.TrapDispatch.MemState) (arg0 arg1 : Word) :
    ∃ mem' : Gen.TrapDispatch.MemState,
      dispatch_syscall mem SYS_XOR arg0 arg1 = some (arg0 ^^^ arg1, mem') ∧
      mem'.syscall_stats (1#64) = mem.syscall_stats (1#64) + (1#64) ∧
      (∀ k : Word, k ≠ (1#64) → mem'.syscall_stats k = mem.syscall_stats k) := by
  have h10 : (SYS_XOR == SYS_ADD) = false := by decide
  dsimp only [dispatch_syscall, bump_counter, sys_xor]
  simp only [h10, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
    MemState.ref_syscall_stats, MemState.set_syscall_stats]
  refine ⟨_, rfl, rfl, ?_⟩
  intro k hNe
  have hBeq : (k == (1#64)) = false := beq_eq_false_iff_ne.mpr hNe
  simp [hBeq]

/-- Stateful underflow-freedom & telemetry counter isolation for `SYS_CLAMP_SUB`
    (`#sys_clamp_sub` indirect call): result never exceeds `arg0`, `syscall_stats[2]` increments
    by `1`, and every other counter `k ≠ 2` is strictly unchanged. -/
theorem dispatch_sys_clamp_sub_no_underflow_and_isolated
    (mem : Gen.TrapDispatch.MemState) (arg0 arg1 : Word) :
    ∃ (res : Word) (mem' : Gen.TrapDispatch.MemState),
      dispatch_syscall mem SYS_CLAMP_SUB arg0 arg1 = some (res, mem') ∧
      res <= arg0 ∧
      mem'.syscall_stats (2#64) = mem.syscall_stats (2#64) + (1#64) ∧
      (∀ k : Word, k ≠ (2#64) → mem'.syscall_stats k = mem.syscall_stats k) := by
  have h20 : (SYS_CLAMP_SUB == SYS_ADD) = false := by decide
  have h21 : (SYS_CLAMP_SUB == SYS_XOR) = false := by decide
  have hClamp := clamp_sub_le_lhs arg0 arg1
  dsimp only [dispatch_syscall, bump_counter]
  simp only [h20, h21, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
    MemState.ref_syscall_stats, MemState.set_syscall_stats]
  refine ⟨sys_clamp_sub arg0 arg1, _, rfl, hClamp, rfl, ?_⟩
  intro k hNe
  have hBeq : (k == (2#64)) = false := beq_eq_false_iff_ne.mpr hNe
  simp [hBeq]

/-- Unknown-Syscall Fail-Closed Theorem:
    Any invalid `sysno ∉ {SYS_ADD, SYS_XOR, SYS_CLAMP_SUB}` returns sentinel `0xffffffffffffffff`,
    never invokes the uninitialized indirect handler, increments `syscall_stats[3]`, and preserves
    all valid syscall counters `k ≠ 3`. -/
theorem dispatch_unknown_syscall_traps_cleanly
    (mem : Gen.TrapDispatch.MemState) (sysno arg0 arg1 : Word)
    (hNotAdd : (sysno == SYS_ADD) = false)
    (hNotXor : (sysno == SYS_XOR) = false)
    (hNotSub : (sysno == SYS_CLAMP_SUB) = false) :
    ∃ mem' : Gen.TrapDispatch.MemState,
      dispatch_syscall mem sysno arg0 arg1 = some (0xffffffffffffffff#64, mem') ∧
      mem'.syscall_stats (3#64) = mem.syscall_stats (3#64) + (1#64) ∧
      (∀ k : Word, k ≠ (3#64) → mem'.syscall_stats k = mem.syscall_stats k) := by
  dsimp only [dispatch_syscall, bump_counter]
  simp only [hNotAdd, hNotXor, hNotSub, Bool.false_eq_true, ↓reduceIte,
    MemState.ref_syscall_stats, MemState.set_syscall_stats]
  refine ⟨_, rfl, rfl, ?_⟩
  intro k hNe
  have hBeq : (k == (3#64)) = false := beq_eq_false_iff_ne.mpr hNe
  simp [hBeq]

/-- Higher-Order Double-Application Theorem (`apply_twice` with `#sys_add`):
    Passing `#sys_add` into `apply_twice` updates the target `MemRef` cell to `seed + arg + arg`
    while preserving all unrelated `syscall_stats` entries. -/
theorem apply_twice_sys_add_updates_target_ref
    (mem : Gen.TrapDispatch.MemState) (idx seed arg : Word) :
    ∃ mem' : Gen.TrapDispatch.MemState,
      apply_twice mem
        (fun m a b => some (sys_add a b, m))
        seed arg (MemState.ref_syscall_stats idx) = some ((), mem') ∧
      mem'.syscall_stats idx = (seed + arg) + arg ∧
      (∀ other : Word, other ≠ idx → mem'.syscall_stats other = mem.syscall_stats other) := by
  dsimp only [apply_twice, sys_add, MemState.ref_syscall_stats, MemState.set_syscall_stats]
  refine ⟨_, rfl, ?_, ?_⟩
  · simp
  · intro other hNe
    have hBeq : (other == idx) = false := beq_eq_false_iff_ne.mpr hNe
    simp [hBeq]

end Proofs.TrapDispatch
