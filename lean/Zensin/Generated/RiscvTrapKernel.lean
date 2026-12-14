/- Auto-generated Lean 4 formal model and proof obligations for `RiscvTrapKernel`.
   Every `must(...)`, contract boundary, and UB-safety check in `.zs` becomes
   an explicit Lean 4 theorem obligation below. -/

namespace RiscvTrapKernel

abbrev Word := BitVec 64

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

/- Contiguous memory state record -/
structure MemState where
  kernel_counters : Word → Word

abbrev ValidAscii7 (b : Word) : Bool :=
  (b <= (0x7f#64))

abbrev AlignedTrapVec (addr : Word) : Bool :=
  ((addr != (0#64)) && ((addr &&& (3#64)) == (0#64)))

abbrev EvenInstAddr (pc : Word) : Bool :=
  ((pc &&& (1#64)) == (0#64))

abbrev PageAligned4K (pa : Word) : Bool :=
  (((pa != (0#64)) && ((pa &&& (0xfff#64)) == (0#64))) && ((pa >>> (0x38#64)) == (0#64)))

/- =========================================================================
   Extracted Proof Obligations (`must`, Preconditions, Postconditions, UB-Free)
   ========================================================================= -/

/-- [CALL_PRECOND] at 58:19: Precondition 'AlignedTrapVec(vec_addr)' for call to 'hw_write_stvec' -/
abbrev kernel_boot_init_ob_0_Prop : Prop :=
  ∀ (trap_vec_addr : Word) (root_pt_pa : Word) (h0 : ((AlignedTrapVec trap_vec_addr) = true)) (h1 : ((PageAligned4K root_pt_pa) = true)),
    ((AlignedTrapVec trap_vec_addr) = true)

/-- [UB_SHIFT] at 61:26: Shift amount < 64 in 'root_pt_pa >> 12' -/
abbrev kernel_boot_init_ob_1_Prop : Prop :=
  ∀ (trap_vec_addr : Word) (root_pt_pa : Word) (h0 : ((AlignedTrapVec trap_vec_addr) = true)) (h1 : ((PageAligned4K root_pt_pa) = true)),
    (((12#64) < (0x40#64)) = true)

/-- [UB_SHIFT] at 62:29: Shift amount < 64 in 'SV39_MODE_8 << SV39_SATP_MODE_SHIFT' -/
abbrev kernel_boot_init_ob_2_Prop : Prop :=
  ∀ (trap_vec_addr : Word) (root_pt_pa : Word) (ppn : Word) (h0 : ((AlignedTrapVec trap_vec_addr) = true)) (h1 : ((PageAligned4K root_pt_pa) = true)) (h2 : ((ppn == (root_pt_pa >>> (12#64))) = true)),
    ((SV39_SATP_MODE_SHIFT < (0x40#64)) = true)

/-- [CALL_PRECOND] at 67:17: Precondition 'ValidAscii7(byte)' for call to 'hw_uart_putc' -/
abbrev kernel_boot_init_ob_3_Prop : Prop :=
  ∀ (trap_vec_addr : Word) (root_pt_pa : Word) (ppn : Word) (satp : Word) (h0 : ((AlignedTrapVec trap_vec_addr) = true)) (h1 : ((PageAligned4K root_pt_pa) = true)) (h2 : ((ppn == (root_pt_pa >>> (12#64))) = true)) (h3 : ((satp == ((SV39_MODE_8 <<< SV39_SATP_MODE_SHIFT) ||| ppn)) = true)),
    ((ValidAscii7 (0x5a#64)) = true)

/-- [CALL_PRECOND] at 68:17: Precondition 'ValidAscii7(byte)' for call to 'hw_uart_putc' -/
abbrev kernel_boot_init_ob_4_Prop : Prop :=
  ∀ (trap_vec_addr : Word) (root_pt_pa : Word) (ppn : Word) (satp : Word) (h0 : ((AlignedTrapVec trap_vec_addr) = true)) (h1 : ((PageAligned4K root_pt_pa) = true)) (h2 : ((ppn == (root_pt_pa >>> (12#64))) = true)) (h3 : ((satp == ((SV39_MODE_8 <<< SV39_SATP_MODE_SHIFT) ||| ppn)) = true)),
    ((ValidAscii7 (0x53#64)) = true)

/-- [CALL_PRECOND] at 69:17: Precondition 'ValidAscii7(byte)' for call to 'hw_uart_putc' -/
abbrev kernel_boot_init_ob_5_Prop : Prop :=
  ∀ (trap_vec_addr : Word) (root_pt_pa : Word) (ppn : Word) (satp : Word) (h0 : ((AlignedTrapVec trap_vec_addr) = true)) (h1 : ((PageAligned4K root_pt_pa) = true)) (h2 : ((ppn == (root_pt_pa >>> (12#64))) = true)) (h3 : ((satp == ((SV39_MODE_8 <<< SV39_SATP_MODE_SHIFT) ||| ppn)) = true)),
    ((ValidAscii7 (0x30#64)) = true)

/-- [CALL_PRECOND] at 70:17: Precondition 'ValidAscii7(byte)' for call to 'hw_uart_putc' -/
abbrev kernel_boot_init_ob_6_Prop : Prop :=
  ∀ (trap_vec_addr : Word) (root_pt_pa : Word) (ppn : Word) (satp : Word) (h0 : ((AlignedTrapVec trap_vec_addr) = true)) (h1 : ((PageAligned4K root_pt_pa) = true)) (h2 : ((ppn == (root_pt_pa >>> (12#64))) = true)) (h3 : ((satp == ((SV39_MODE_8 <<< SV39_SATP_MODE_SHIFT) ||| ppn)) = true)),
    ((ValidAscii7 (10#64)) = true)

/-- [INTERNAL_MUST] at 75:5: Type predicate on 'let epc: EvenInstAddr' -/
abbrev kernel_trap_handler_ob_0_Prop : Prop :=
  ∀ (epc : Word) (h0 : ((EvenInstAddr epc) = true)),
    ((EvenInstAddr epc) = true)

/-- [CALL_PRECOND] at 82:22: Precondition 'EvenInstAddr(next_epc)' for call to 'hw_write_sepc' -/
abbrev kernel_trap_handler_ob_1_Prop : Prop :=
  ∀ (cause : Word) (epc : Word) (next_epc : Word) (h0 : ((EvenInstAddr epc) = true)) (h1 : ((EvenInstAddr epc) = true)) (h2 : ((cause == SCAUSE_ECALL_UMODE) = true)) (h3 : ((next_epc == (epc + (4#64))) = true)),
    ((EvenInstAddr next_epc) = true)

/-- [UB_BOUNDS] at 83:35: Index in bounds '0 < 4' for 'kernel_counters' -/
abbrev kernel_trap_handler_ob_2_Prop : Prop :=
  ∀ (cause : Word) (epc : Word) (next_epc : Word) (h0 : ((EvenInstAddr epc) = true)) (h1 : ((EvenInstAddr epc) = true)) (h2 : ((cause == SCAUSE_ECALL_UMODE) = true)) (h3 : ((next_epc == (epc + (4#64))) = true)),
    (((0#64) < (4#64)) = true)

/-- [CALL_PRECOND] at 86:25: Precondition 'ValidAscii7(byte)' for call to 'hw_uart_putc' -/
abbrev kernel_trap_handler_ob_3_Prop : Prop :=
  ∀ (a0 : Word) (cause : Word) (epc : Word) (next_epc : Word) (h0 : ((EvenInstAddr epc) = true)) (h1 : ((EvenInstAddr epc) = true)) (h2 : ((cause == SCAUSE_ECALL_UMODE) = true)) (h3 : ((next_epc == (epc + (4#64))) = true)) (h4 : ((a0 == (1#64)) = true)),
    ((ValidAscii7 (0x2e#64)) = true)

/-- [UB_BOUNDS] at 94:35: Index in bounds '1 < 4' for 'kernel_counters' -/
abbrev kernel_trap_handler_ob_4_Prop : Prop :=
  ∀ (cause : Word) (epc : Word) (h0 : ((EvenInstAddr epc) = true)) (h1 : ((EvenInstAddr epc) = true)) (h2 : ((!(cause == SCAUSE_ECALL_UMODE)) = true)) (h3 : ((cause == SCAUSE_S_TIMER_IRQ) = true)),
    (((1#64) < (4#64)) = true)

/-- [UB_BOUNDS] at 99:35: Index in bounds '2 < 4' for 'kernel_counters' -/
abbrev kernel_trap_handler_ob_5_Prop : Prop :=
  ∀ (cause : Word) (epc : Word) (h0 : ((EvenInstAddr epc) = true)) (h1 : ((EvenInstAddr epc) = true)) (h2 : ((!(cause == SCAUSE_ECALL_UMODE)) = true)) (h3 : ((!(cause == SCAUSE_S_TIMER_IRQ)) = true)) (h4 : ((((cause == SCAUSE_INST_PAGE_FAULT) || (cause == SCAUSE_LOAD_PAGE_FAULT)) || (cause == SCAUSE_STORE_PAGE_FAULT)) = true)),
    (((2#64) < (4#64)) = true)

/-- [CALL_PRECOND] at 101:21: Precondition 'ValidAscii7(byte)' for call to 'hw_uart_putc' -/
abbrev kernel_trap_handler_ob_6_Prop : Prop :=
  ∀ (cause : Word) (epc : Word) (h0 : ((EvenInstAddr epc) = true)) (h1 : ((EvenInstAddr epc) = true)) (h2 : ((!(cause == SCAUSE_ECALL_UMODE)) = true)) (h3 : ((!(cause == SCAUSE_S_TIMER_IRQ)) = true)) (h4 : ((((cause == SCAUSE_INST_PAGE_FAULT) || (cause == SCAUSE_LOAD_PAGE_FAULT)) || (cause == SCAUSE_STORE_PAGE_FAULT)) = true)),
    ((ValidAscii7 (0x21#64)) = true)

/-- [UB_BOUNDS] at 105:31: Index in bounds '3 < 4' for 'kernel_counters' -/
abbrev kernel_trap_handler_ob_7_Prop : Prop :=
  ∀ (cause : Word) (epc : Word) (h0 : ((EvenInstAddr epc) = true)) (h1 : ((EvenInstAddr epc) = true)) (h2 : ((!(cause == SCAUSE_ECALL_UMODE)) = true)) (h3 : ((!(cause == SCAUSE_S_TIMER_IRQ)) = true)) (h4 : ((!(((cause == SCAUSE_INST_PAGE_FAULT) || (cause == SCAUSE_LOAD_PAGE_FAULT)) || (cause == SCAUSE_STORE_PAGE_FAULT))) = true)),
    (((3#64) < (4#64)) = true)

/-- [CALL_PRECOND] at 106:17: Precondition 'ValidAscii7(byte)' for call to 'hw_uart_putc' -/
abbrev kernel_trap_handler_ob_8_Prop : Prop :=
  ∀ (cause : Word) (epc : Word) (h0 : ((EvenInstAddr epc) = true)) (h1 : ((EvenInstAddr epc) = true)) (h2 : ((!(cause == SCAUSE_ECALL_UMODE)) = true)) (h3 : ((!(cause == SCAUSE_S_TIMER_IRQ)) = true)) (h4 : ((!(((cause == SCAUSE_INST_PAGE_FAULT) || (cause == SCAUSE_LOAD_PAGE_FAULT)) || (cause == SCAUSE_STORE_PAGE_FAULT))) = true)),
    ((ValidAscii7 (0x3f#64)) = true)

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
