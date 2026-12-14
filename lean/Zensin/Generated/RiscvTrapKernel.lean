/- Auto-generated Lean 4 formal model, stateful semantics, and proof obligations for `RiscvTrapKernel`.
   Every `must(...)`, contract boundary, and UB-safety check in `.zs` becomes
   an explicit Lean 4 theorem obligation below. -/

namespace RiscvTrapKernel

set_option linter.unusedVariables false

abbrev Word := BitVec 64

/-- First-class functional lens for Zs `#` / `@` references (`u64#`). -/
structure MemRef (M : Type) (α : Type) where
  get : M → α
  set : M → α → M

/-- Structured control-flow outcome for join-points and fuel-bounded loops. -/
inductive ExecStep (R : Type) (S : Type) where
  | next : S → ExecStep R S
  | done : R → ExecStep R S

abbrev SCAUSE_INTERRUPT_BIT : Word := (0x8000000000000000#64)
abbrev SCAUSE_S_TIMER_IRQ : Word := (0x8000000000000005#64)
abbrev SCAUSE_ECALL_UMODE : Word := (8#64)
abbrev SCAUSE_INST_PAGE_FAULT : Word := (12#64)
abbrev SCAUSE_LOAD_PAGE_FAULT : Word := (13#64)
abbrev SCAUSE_STORE_PAGE_FAULT : Word := (15#64)
abbrev SV39_SATP_MODE_SHIFT : Word := (0x3c#64)
abbrev SV39_MODE_8 : Word := (8#64)
abbrev TRAP_ACTION_RESUME : Word := (1#64)
abbrev TRAP_ACTION_TIMER_TICK : Word := (2#64)
abbrev TRAP_ACTION_KILL_TASK : Word := (3#64)
abbrev TRAP_ACTION_UNHANDLED : Word := (0xff#64)

/-- Contiguous module memory state record. -/
structure MemState where
  kernel_counters : Word → Word

@[simp] def MemState.set_kernel_counters (m : MemState) (idx : Word) (val : Word) : MemState :=
  { m with kernel_counters := fun i => if i == idx then val else m.kernel_counters i }

@[simp] def MemState.ref_kernel_counters (idx : Word) : MemRef MemState Word :=
  { get := fun m => m.kernel_counters idx, set := fun m v => m.set_kernel_counters idx v }

/-- External hardware / assembly hook environment (`ext fn` boundary). -/
structure ExtEnv where
  hw_uart_putc : MemState → Word → (Unit × MemState)
  hw_write_stvec : MemState → Word → (Unit × MemState)
  hw_write_satp : MemState → Word → (Unit × MemState)
  hw_sfence_vma : MemState → (Unit × MemState)
  hw_read_scause : MemState → (Word × MemState)
  hw_read_sepc : MemState → (Word × MemState)
  hw_write_sepc : MemState → Word → (Unit × MemState)

abbrev ValidAscii7 (b : Word) : Bool :=
  (b <= (0x7f#64))

abbrev AlignedTrapVec (addr : Word) : Bool :=
  ((addr != (0#64)) && ((addr &&& (3#64)) == (0#64)))

abbrev EvenInstAddr (pc : Word) : Bool :=
  ((pc &&& (1#64)) == (0#64))

abbrev PageAligned4K (pa : Word) : Bool :=
  (((pa != (0#64)) && ((pa &&& (0xfff#64)) == (0#64))) && ((pa >>> (0x38#64)) == (0#64)))

def bump_stat (ext : ExtEnv) (mem : MemState) (ptr : (MemRef MemState Word)) : Option (Unit × MemState) :=
  let mem : MemState := (ptr).set mem (((ptr).get mem) + (1#64))
  some ((), mem)

def kernel_boot_init (ext : ExtEnv) (mem : MemState) (trap_vec_addr : Word) (root_pt_pa : Word) : Option (Unit × MemState) :=
  let ((), mem) := ext.hw_write_stvec mem trap_vec_addr
  let ppn : Word := (root_pt_pa >>> (12#64))
  let satp : Word := ((SV39_MODE_8 <<< SV39_SATP_MODE_SHIFT) ||| ppn)
  let ((), mem) := ext.hw_write_satp mem satp
  let ((), mem) := ext.hw_sfence_vma mem
  let ((), mem) := ext.hw_uart_putc mem (0x5a#64)
  let ((), mem) := ext.hw_uart_putc mem (0x53#64)
  let ((), mem) := ext.hw_uart_putc mem (0x30#64)
  let ((), mem) := ext.hw_uart_putc mem (10#64)
  some ((), mem)

def kernel_trap_handler (ext : ExtEnv) (mem : MemState) (a0 : Word) (a1 : Word) : Option (Word × MemState) :=
  let (__res_0, mem) := ext.hw_read_scause mem
  let cause : Word := __res_0
  let (__res_1, mem) := ext.hw_read_sepc mem
  let epc : Word := __res_1
  if (cause == SCAUSE_ECALL_UMODE) = true then
    let next_epc : Word := (epc + (4#64))
    let ((), mem) := ext.hw_write_sepc mem next_epc
    match bump_stat ext mem (MemState.ref_kernel_counters (0#64)) with
    | none => none
    | some ((), mem) =>
      match (
        if (a0 == (1#64)) = true then
          let ((), mem) := ext.hw_uart_putc mem (0x2e#64)
          some (ExecStep.next mem)
        else
          some (ExecStep.next mem)
      ) with
      | none => none
      | some (ExecStep.done __ret) => some __ret
      | some (ExecStep.next mem) =>
        let unused_a1 : Word := a1
        some (TRAP_ACTION_RESUME, mem)
  else
    if (cause == SCAUSE_S_TIMER_IRQ) = true then
      match bump_stat ext mem (MemState.ref_kernel_counters (1#64)) with
      | none => none
      | some ((), mem) =>
        some (TRAP_ACTION_TIMER_TICK, mem)
    else
      if (((cause == SCAUSE_INST_PAGE_FAULT) || (cause == SCAUSE_LOAD_PAGE_FAULT)) || (cause == SCAUSE_STORE_PAGE_FAULT)) = true then
        match bump_stat ext mem (MemState.ref_kernel_counters (2#64)) with
        | none => none
        | some ((), mem) =>
          let ((), mem) := ext.hw_uart_putc mem (0x21#64)
          some (TRAP_ACTION_KILL_TASK, mem)
      else
        match bump_stat ext mem (MemState.ref_kernel_counters (3#64)) with
        | none => none
        | some ((), mem) =>
          let ((), mem) := ext.hw_uart_putc mem (0x3f#64)
          some (TRAP_ACTION_UNHANDLED, mem)

/- =========================================================================
   Extracted Proof Obligations (`must`, Preconditions, Postconditions, UB-Free)
   ========================================================================= -/

/-- [CALL_PRECOND] at 58:19: Precondition 'AlignedTrapVec(vec_addr)' for call to 'hw_write_stvec' -/
abbrev kernel_boot_init_ob_0_Prop : Prop :=
  ∀ (trap_vec_addr : Word) (root_pt_pa : Word),
    ((AlignedTrapVec trap_vec_addr) = true) → ((PageAligned4K root_pt_pa) = true) → ((AlignedTrapVec trap_vec_addr) = true)

/-- [UB_SHIFT] at 61:26: Shift amount < 64 in 'root_pt_pa >> 12' -/
abbrev kernel_boot_init_ob_1_Prop : Prop :=
  ∀ (trap_vec_addr : Word) (root_pt_pa : Word),
    ((AlignedTrapVec trap_vec_addr) = true) → ((PageAligned4K root_pt_pa) = true) → (((12#64) < (0x40#64)) = true)

/-- [UB_SHIFT] at 62:29: Shift amount < 64 in 'SV39_MODE_8 << SV39_SATP_MODE_SHIFT' -/
abbrev kernel_boot_init_ob_2_Prop : Prop :=
  ∀ (trap_vec_addr : Word) (root_pt_pa : Word) (ppn : Word),
    ((AlignedTrapVec trap_vec_addr) = true) → ((PageAligned4K root_pt_pa) = true) → ((ppn == (root_pt_pa >>> (12#64))) = true) → ((SV39_SATP_MODE_SHIFT < (0x40#64)) = true)

/-- [CALL_PRECOND] at 67:17: Precondition 'ValidAscii7(byte)' for call to 'hw_uart_putc' -/
abbrev kernel_boot_init_ob_3_Prop : Prop :=
  ∀ (trap_vec_addr : Word) (root_pt_pa : Word) (ppn : Word) (satp : Word),
    ((AlignedTrapVec trap_vec_addr) = true) → ((PageAligned4K root_pt_pa) = true) → ((ppn == (root_pt_pa >>> (12#64))) = true) → ((satp == ((SV39_MODE_8 <<< SV39_SATP_MODE_SHIFT) ||| ppn)) = true) → ((ValidAscii7 (0x5a#64)) = true)

/-- [CALL_PRECOND] at 68:17: Precondition 'ValidAscii7(byte)' for call to 'hw_uart_putc' -/
abbrev kernel_boot_init_ob_4_Prop : Prop :=
  ∀ (trap_vec_addr : Word) (root_pt_pa : Word) (ppn : Word) (satp : Word),
    ((AlignedTrapVec trap_vec_addr) = true) → ((PageAligned4K root_pt_pa) = true) → ((ppn == (root_pt_pa >>> (12#64))) = true) → ((satp == ((SV39_MODE_8 <<< SV39_SATP_MODE_SHIFT) ||| ppn)) = true) → ((ValidAscii7 (0x53#64)) = true)

/-- [CALL_PRECOND] at 69:17: Precondition 'ValidAscii7(byte)' for call to 'hw_uart_putc' -/
abbrev kernel_boot_init_ob_5_Prop : Prop :=
  ∀ (trap_vec_addr : Word) (root_pt_pa : Word) (ppn : Word) (satp : Word),
    ((AlignedTrapVec trap_vec_addr) = true) → ((PageAligned4K root_pt_pa) = true) → ((ppn == (root_pt_pa >>> (12#64))) = true) → ((satp == ((SV39_MODE_8 <<< SV39_SATP_MODE_SHIFT) ||| ppn)) = true) → ((ValidAscii7 (0x30#64)) = true)

/-- [CALL_PRECOND] at 70:17: Precondition 'ValidAscii7(byte)' for call to 'hw_uart_putc' -/
abbrev kernel_boot_init_ob_6_Prop : Prop :=
  ∀ (trap_vec_addr : Word) (root_pt_pa : Word) (ppn : Word) (satp : Word),
    ((AlignedTrapVec trap_vec_addr) = true) → ((PageAligned4K root_pt_pa) = true) → ((ppn == (root_pt_pa >>> (12#64))) = true) → ((satp == ((SV39_MODE_8 <<< SV39_SATP_MODE_SHIFT) ||| ppn)) = true) → ((ValidAscii7 (10#64)) = true)

/-- [INTERNAL_MUST] at 75:5: Type predicate on 'let epc: EvenInstAddr' -/
abbrev kernel_trap_handler_ob_0_Prop : Prop :=
  ∀ (epc : Word),
    ((EvenInstAddr epc) = true) → ((EvenInstAddr epc) = true)

/-- [CALL_PRECOND] at 82:22: Precondition 'EvenInstAddr(next_epc)' for call to 'hw_write_sepc' -/
abbrev kernel_trap_handler_ob_1_Prop : Prop :=
  ∀ (cause : Word) (epc : Word) (next_epc : Word),
    ((EvenInstAddr epc) = true) → ((EvenInstAddr epc) = true) → ((cause == SCAUSE_ECALL_UMODE) = true) → ((next_epc == (epc + (4#64))) = true) → ((EvenInstAddr next_epc) = true)

/-- [UB_BOUNDS] at 83:35: Index in bounds '0 < 4' for 'kernel_counters' -/
abbrev kernel_trap_handler_ob_2_Prop : Prop :=
  ∀ (cause : Word) (epc : Word) (next_epc : Word),
    ((EvenInstAddr epc) = true) → ((EvenInstAddr epc) = true) → ((cause == SCAUSE_ECALL_UMODE) = true) → ((next_epc == (epc + (4#64))) = true) → (((0#64) < (4#64)) = true)

/-- [CALL_PRECOND] at 86:25: Precondition 'ValidAscii7(byte)' for call to 'hw_uart_putc' -/
abbrev kernel_trap_handler_ob_3_Prop : Prop :=
  ∀ (a0 : Word) (cause : Word) (epc : Word) (next_epc : Word),
    ((EvenInstAddr epc) = true) → ((EvenInstAddr epc) = true) → ((cause == SCAUSE_ECALL_UMODE) = true) → ((next_epc == (epc + (4#64))) = true) → ((a0 == (1#64)) = true) → ((ValidAscii7 (0x2e#64)) = true)

/-- [UB_BOUNDS] at 94:35: Index in bounds '1 < 4' for 'kernel_counters' -/
abbrev kernel_trap_handler_ob_4_Prop : Prop :=
  ∀ (cause : Word) (epc : Word),
    ((EvenInstAddr epc) = true) → ((EvenInstAddr epc) = true) → ((!(cause == SCAUSE_ECALL_UMODE)) = true) → ((cause == SCAUSE_S_TIMER_IRQ) = true) → (((1#64) < (4#64)) = true)

/-- [UB_BOUNDS] at 99:35: Index in bounds '2 < 4' for 'kernel_counters' -/
abbrev kernel_trap_handler_ob_5_Prop : Prop :=
  ∀ (cause : Word) (epc : Word),
    ((EvenInstAddr epc) = true) → ((EvenInstAddr epc) = true) → ((!(cause == SCAUSE_ECALL_UMODE)) = true) → ((!(cause == SCAUSE_S_TIMER_IRQ)) = true) → ((((cause == SCAUSE_INST_PAGE_FAULT) || (cause == SCAUSE_LOAD_PAGE_FAULT)) || (cause == SCAUSE_STORE_PAGE_FAULT)) = true) → (((2#64) < (4#64)) = true)

/-- [CALL_PRECOND] at 101:21: Precondition 'ValidAscii7(byte)' for call to 'hw_uart_putc' -/
abbrev kernel_trap_handler_ob_6_Prop : Prop :=
  ∀ (cause : Word) (epc : Word),
    ((EvenInstAddr epc) = true) → ((EvenInstAddr epc) = true) → ((!(cause == SCAUSE_ECALL_UMODE)) = true) → ((!(cause == SCAUSE_S_TIMER_IRQ)) = true) → ((((cause == SCAUSE_INST_PAGE_FAULT) || (cause == SCAUSE_LOAD_PAGE_FAULT)) || (cause == SCAUSE_STORE_PAGE_FAULT)) = true) → ((ValidAscii7 (0x21#64)) = true)

/-- [UB_BOUNDS] at 105:31: Index in bounds '3 < 4' for 'kernel_counters' -/
abbrev kernel_trap_handler_ob_7_Prop : Prop :=
  ∀ (cause : Word) (epc : Word),
    ((EvenInstAddr epc) = true) → ((EvenInstAddr epc) = true) → ((!(cause == SCAUSE_ECALL_UMODE)) = true) → ((!(cause == SCAUSE_S_TIMER_IRQ)) = true) → ((!(((cause == SCAUSE_INST_PAGE_FAULT) || (cause == SCAUSE_LOAD_PAGE_FAULT)) || (cause == SCAUSE_STORE_PAGE_FAULT))) = true) → (((3#64) < (4#64)) = true)

/-- [CALL_PRECOND] at 106:17: Precondition 'ValidAscii7(byte)' for call to 'hw_uart_putc' -/
abbrev kernel_trap_handler_ob_8_Prop : Prop :=
  ∀ (cause : Word) (epc : Word),
    ((EvenInstAddr epc) = true) → ((EvenInstAddr epc) = true) → ((!(cause == SCAUSE_ECALL_UMODE)) = true) → ((!(cause == SCAUSE_S_TIMER_IRQ)) = true) → ((!(((cause == SCAUSE_INST_PAGE_FAULT) || (cause == SCAUSE_LOAD_PAGE_FAULT)) || (cause == SCAUSE_STORE_PAGE_FAULT))) = true) → ((ValidAscii7 (0x3f#64)) = true)

/-- Complete module proof gate: every obligation must be inhabited without `sorry`. -/
structure ProofSuite : Prop where
  kernel_boot_init_ob_0_holds : kernel_boot_init_ob_0_Prop
  kernel_boot_init_ob_1_holds : kernel_boot_init_ob_1_Prop
  kernel_boot_init_ob_2_holds : kernel_boot_init_ob_2_Prop
  kernel_boot_init_ob_3_holds : kernel_boot_init_ob_3_Prop
  kernel_boot_init_ob_4_holds : kernel_boot_init_ob_4_Prop
  kernel_boot_init_ob_5_holds : kernel_boot_init_ob_5_Prop
  kernel_boot_init_ob_6_holds : kernel_boot_init_ob_6_Prop
  kernel_trap_handler_ob_0_holds : kernel_trap_handler_ob_0_Prop
  kernel_trap_handler_ob_1_holds : kernel_trap_handler_ob_1_Prop
  kernel_trap_handler_ob_2_holds : kernel_trap_handler_ob_2_Prop
  kernel_trap_handler_ob_3_holds : kernel_trap_handler_ob_3_Prop
  kernel_trap_handler_ob_4_holds : kernel_trap_handler_ob_4_Prop
  kernel_trap_handler_ob_5_holds : kernel_trap_handler_ob_5_Prop
  kernel_trap_handler_ob_6_holds : kernel_trap_handler_ob_6_Prop
  kernel_trap_handler_ob_7_holds : kernel_trap_handler_ob_7_Prop
  kernel_trap_handler_ob_8_holds : kernel_trap_handler_ob_8_Prop

end RiscvTrapKernel
