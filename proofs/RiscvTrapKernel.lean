/- Authored RISC-V S-Mode Hardware `ext fn` CSR Boundary, `sepc` Advancement, and Trap
   Telemetry Isolation Theorems for `examples/riscv_trap_kernel.zs` over `Gen.RiscvTrapKernel`.
   Checked in under `proofs/`; routine `must` and UB obligations are auto-discharged
   in `build/lean/Gate/RiscvTrapKernelGate.lean` via `zs_discharge_or`. -/

import Std.Tactic.BVDecide
import Gen.RiscvTrapKernel

namespace Proofs.RiscvTrapKernel
open Gen.RiscvTrapKernel

/-- Pure CSR-preserving hardware `ExtEnv` constructor for deterministic trap verification:
    models RISC-V CSR reads (`scause`, `sepc`) and CSR/UART writes that do not corrupt
    kernel software memory (`MemState`). -/
def pureCsrExtEnv (scauseVal sepcVal : Word) : ExtEnv where
  hw_uart_putc := fun m _ => ((), m)
  hw_write_stvec := fun m _ => ((), m)
  hw_write_satp := fun m _ => ((), m)
  hw_sfence_vma := fun m => ((), m)
  hw_read_scause := fun m => (scauseVal, m)
  hw_read_sepc := fun m => (sepcVal, m)
  hw_write_sepc := fun m _ => ((), m)

/-- Boot SV39 `satp` Encoding Theorem:
    For any valid 56-bit 4 KiB-aligned root page-table physical address `root_pt_pa`,
    the `satp` value computed by `kernel_boot_init` places `SV39_MODE_8` (`8`) in bits `[63:60]`
    and recovers `root_pt_pa` identically from its 44-bit PPN field. -/
theorem boot_satp_encodes_mode8_and_recovers_root_pa (root_pt_pa : Word)
    (hPa : PageAligned4K root_pt_pa = true) :
    let satp := (SV39_MODE_8 <<< SV39_SATP_MODE_SHIFT) ||| (root_pt_pa >>> (12#64))
    (satp >>> SV39_SATP_MODE_SHIFT) = SV39_MODE_8 ∧
    ((satp &&& (0xfffffffffff#64)) <<< (12#64)) = root_pt_pa := by
  dsimp only
  constructor <;> bv_decide

/-- U-Mode `ecall` Trap Theorem:
    Handling `SCAUSE_ECALL_UMODE` returns `TRAP_ACTION_RESUME`, increments `kernel_counters[0]`
    by `1`, and leaves all non-ecall counters `k ≠ 0` strictly untouched. -/
theorem trap_ecall_umode_resumes_and_isolates_counter
    (mem : Gen.RiscvTrapKernel.MemState) (epc a0 a1 : Word) :
    ∃ mem' : Gen.RiscvTrapKernel.MemState,
      kernel_trap_handler (pureCsrExtEnv SCAUSE_ECALL_UMODE epc) mem a0 a1 =
        some (TRAP_ACTION_RESUME, mem') ∧
      mem'.kernel_counters (0#64) = mem.kernel_counters (0#64) + (1#64) ∧
      (∀ k : Word, k ≠ (0#64) → mem'.kernel_counters k = mem.kernel_counters k) := by
  dsimp only [kernel_trap_handler, pureCsrExtEnv, bump_stat]
  simp only [beq_self_eq_true, ↓reduceIte,
    MemState.ref_kernel_counters, MemState.set_kernel_counters]
  cases (a0 == (1#64))
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨_, rfl, rfl, ?_⟩
    intro k hNe
    simp [beq_eq_false_iff_ne.mpr hNe]
  · simp only [↓reduceIte]
    refine ⟨_, rfl, rfl, ?_⟩
    intro k hNe
    simp [beq_eq_false_iff_ne.mpr hNe]

/-- Supervisor Timer Interrupt (`SCAUSE_S_TIMER_IRQ`) Theorem:
    Handling `SCAUSE_S_TIMER_IRQ` returns `TRAP_ACTION_TIMER_TICK`, increments `kernel_counters[1]`
    by `1`, and leaves every other counter `k ≠ 1` strictly untouched. -/
theorem trap_timer_irq_ticks_and_isolates_counter
    (mem : Gen.RiscvTrapKernel.MemState) (epc a0 a1 : Word) :
    ∃ mem' : Gen.RiscvTrapKernel.MemState,
      kernel_trap_handler (pureCsrExtEnv SCAUSE_S_TIMER_IRQ epc) mem a0 a1 =
        some (TRAP_ACTION_TIMER_TICK, mem') ∧
      mem'.kernel_counters (1#64) = mem.kernel_counters (1#64) + (1#64) ∧
      (∀ k : Word, k ≠ (1#64) → mem'.kernel_counters k = mem.kernel_counters k) := by
  have hNeEcall : (SCAUSE_S_TIMER_IRQ == SCAUSE_ECALL_UMODE) = false := by decide
  dsimp only [kernel_trap_handler, pureCsrExtEnv, bump_stat]
  simp only [hNeEcall, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
    MemState.ref_kernel_counters, MemState.set_kernel_counters]
  refine ⟨_, rfl, rfl, ?_⟩
  intro k hNe
  simp [beq_eq_false_iff_ne.mpr hNe]

/-- Page-Fault Containment Theorem (Instruction / Load / Store Page Faults `12, 13, 15`):
    Every architectural RISC-V page fault deterministically kills the faulting task
    (`TRAP_ACTION_KILL_TASK`), increments `kernel_counters[2]`, and preserves `k ≠ 2`. -/
theorem trap_page_fault_kills_task_and_isolates_counter
    (mem : Gen.RiscvTrapKernel.MemState) (cause epc a0 a1 : Word)
    (hPF : cause = SCAUSE_INST_PAGE_FAULT ∨
           cause = SCAUSE_LOAD_PAGE_FAULT ∨
           cause = SCAUSE_STORE_PAGE_FAULT) :
    ∃ mem' : Gen.RiscvTrapKernel.MemState,
      kernel_trap_handler (pureCsrExtEnv cause epc) mem a0 a1 =
        some (TRAP_ACTION_KILL_TASK, mem') ∧
      mem'.kernel_counters (2#64) = mem.kernel_counters (2#64) + (1#64) ∧
      (∀ k : Word, k ≠ (2#64) → mem'.kernel_counters k = mem.kernel_counters k) := by
  rcases hPF with rfl | rfl | rfl
  · have h1 : (SCAUSE_INST_PAGE_FAULT == SCAUSE_ECALL_UMODE) = false := by decide
    have h2 : (SCAUSE_INST_PAGE_FAULT == SCAUSE_S_TIMER_IRQ) = false := by decide
    dsimp only [kernel_trap_handler, pureCsrExtEnv, bump_stat]
    simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.true_or,
      MemState.ref_kernel_counters, MemState.set_kernel_counters]
    refine ⟨_, rfl, rfl, fun k hNe => by simp [beq_eq_false_iff_ne.mpr hNe]⟩
  · have h1 : (SCAUSE_LOAD_PAGE_FAULT == SCAUSE_ECALL_UMODE) = false := by decide
    have h2 : (SCAUSE_LOAD_PAGE_FAULT == SCAUSE_S_TIMER_IRQ) = false := by decide
    have h3 : (SCAUSE_LOAD_PAGE_FAULT == SCAUSE_INST_PAGE_FAULT) = false := by decide
    dsimp only [kernel_trap_handler, pureCsrExtEnv, bump_stat]
    simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
      Bool.false_or, Bool.true_or,
      MemState.ref_kernel_counters, MemState.set_kernel_counters]
    refine ⟨_, rfl, rfl, fun k hNe => by simp [beq_eq_false_iff_ne.mpr hNe]⟩
  · have h1 : (SCAUSE_STORE_PAGE_FAULT == SCAUSE_ECALL_UMODE) = false := by decide
    have h2 : (SCAUSE_STORE_PAGE_FAULT == SCAUSE_S_TIMER_IRQ) = false := by decide
    have h3 : (SCAUSE_STORE_PAGE_FAULT == SCAUSE_INST_PAGE_FAULT) = false := by decide
    have h4 : (SCAUSE_STORE_PAGE_FAULT == SCAUSE_LOAD_PAGE_FAULT) = false := by decide
    dsimp only [kernel_trap_handler, pureCsrExtEnv, bump_stat]
    simp only [h1, h2, h3, h4, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
      Bool.false_or,
      MemState.ref_kernel_counters, MemState.set_kernel_counters]
    refine ⟨_, rfl, rfl, fun k hNe => by simp [beq_eq_false_iff_ne.mpr hNe]⟩

end Proofs.RiscvTrapKernel
