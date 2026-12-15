/- Compositional Cross-Module Security, Transactional OOM Rollback, SEU Fault-Containment,
   and End-to-End Badged Syscall-IPC Rendezvous Proofs for `examples/microkernel_boot.zs`.

   Demonstrates Milestone C compositional proof reuse across Zensin's multi-file `import` DAG:
   `MicrokernelBoot` imports and applies theorems already proven in:
     1. `Proofs.FrameAllocator`   (`examples/frame_allocator.zs`)
     2. `Proofs.CapabilityVault`  (`examples/capability_vault.zs`)
     3. `Proofs.Sv39MmuGrown`     (`examples/sv39_mmu_grown.zs`)
     4. `Proofs.MicrokernelIpc`   (`examples/microkernel_ipc.zs`)
     5. `Proofs.RiscvTrapKernel`  (`examples/riscv_trap_kernel.zs`)
   lifting each subsystem theorem across `Gen.MicrokernelBoot.MemState` via the generated
   `MemState.to<Subsystem>` / `MemState.with<Subsystem>` projection-injection lenses. -/

import Std.Tactic.BVDecide
import Gen.MicrokernelBoot
import FrameAllocator
import CapabilityVault
import Sv39MmuGrown
import MicrokernelIpc
import RiscvTrapKernel

namespace Proofs.MicrokernelBoot
open Gen.MicrokernelBoot

/- =========================================================================
   1. Pure CSR Hardware Environment & Helper Lemmas
   ========================================================================= -/

/-- Pure CSR-preserving hardware `ExtEnv` on the composed 5-subsystem `MemState`,
    mirroring `Proofs.RiscvTrapKernel.pureCsrExtEnv`. -/
def pureBootExtEnv (scauseVal sepcVal : Word) : Gen.MicrokernelBoot.ExtEnv where
  hw_uart_putc := fun m _ => ((), m)
  hw_write_stvec := fun m _ => ((), m)
  hw_write_satp := fun m _ => ((), m)
  hw_sfence_vma := fun m => ((), m)
  hw_read_scause := fun m => (scauseVal, m)
  hw_read_sepc := fun m => (sepcVal, m)
  hw_write_sepc := fun m _ => ((), m)

/-- Every valid frame index `idx < 256` allocated from `RAM_BASE` (`0x8000_0000`) produces a
    non-zero 4 KiB-aligned 56-bit SV39 physical address with room for a 4 KiB capability page. -/
private theorem frame_pa_sv39_and_cap_safe (idx : Word)
    (hIdx : ValidFrameIndex idx = true) :
    let pa := RAM_BASE + (idx <<< (12#64))
    ((pa == ALLOC_OOM) || ((pa >>> (0x38#64)) != (0#64))) = false ∧
    ((pa == ALLOC_OOM) || (((0xffffffffffffffff#64) - PAGE_SIZE_4K) < pa)) = false ∧
    Gen.Sv39MmuGrown.PageAligned4K pa = true := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩ <;> bv_decide

private theorem unlift_frame_alloc {α : Type} (m m' : MemState) (r : α)
    (subOp : Option (α × Gen.FrameAllocator.MemState))
    (h : subOp.map (fun (x, s) => (x, m.withFrameAllocator s)) = some (r, m')) :
    subOp = some (r, m'.toFrameAllocator) := by
  cases subOp with
  | none => cases h
  | some p =>
      rcases p with ⟨x, s⟩
      dsimp only [Option.map] at h
      injection h with hPair
      rcases Prod.mk.inj hPair with ⟨rfl, rfl⟩
      cases s; rfl

private theorem unlift_cap_vault {α : Type} (m m' : MemState) (r : α)
    (subOp : Option (α × Gen.CapabilityVault.MemState))
    (h : subOp.map (fun (x, s) => (x, m.withCapabilityVault s)) = some (r, m')) :
    subOp = some (r, m'.toCapabilityVault) := by
  cases subOp with
  | none => cases h
  | some p =>
      rcases p with ⟨x, s⟩
      dsimp only [Option.map] at h
      injection h with hPair
      rcases Prod.mk.inj hPair with ⟨rfl, rfl⟩
      cases s; rfl

private theorem spawn_two_commutes_with_init_endpoint
    (m0 m_ep m_t1 m_t2 : Gen.MicrokernelIpc.MemState)
    (ep recv_tid recv_dom send_tid send_dom : Word)
    (hInit : Gen.MicrokernelIpc.init_endpoint m0 ep = some ((), m_ep))
    (hSp1 : Gen.MicrokernelIpc.spawn_thread m_ep recv_tid recv_dom = some ((), m_t1))
    (hSp2 : Gen.MicrokernelIpc.spawn_thread m_t1 send_tid send_dom = some ((), m_t2)) :
    ∃ s_t1 s_t2,
      Gen.MicrokernelIpc.spawn_thread m0 recv_tid recv_dom = some ((), s_t1) ∧
      Gen.MicrokernelIpc.spawn_thread s_t1 send_tid send_dom = some ((), s_t2) ∧
      Gen.MicrokernelIpc.init_endpoint s_t2 ep = some ((), m_t2) := by
  dsimp only [Gen.MicrokernelIpc.init_endpoint] at hInit ⊢
  dsimp only [Gen.MicrokernelIpc.spawn_thread] at hSp1 hSp2 ⊢
  by_cases hE : ((ep * Gen.MicrokernelIpc.EP_STRIDE) + (3#64)) < (0x10#64)
  · by_cases hR : ((recv_tid * Gen.MicrokernelIpc.TCB_STRIDE) + (3#64)) < (0x20#64)
    · by_cases hS : ((send_tid * Gen.MicrokernelIpc.TCB_STRIDE) + (3#64)) < (0x20#64)
      · simp only [hE, hR, hS, eq_self, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hInit hSp1 hSp2 ⊢
        injection hInit with hI
        injection hSp1 with h1
        injection hSp2 with h2
        rcases Prod.mk.inj hI with ⟨_, rfl⟩
        rcases Prod.mk.inj h1 with ⟨_, rfl⟩
        rcases Prod.mk.inj h2 with ⟨_, rfl⟩
        exact ⟨_, _, rfl, rfl, rfl⟩
      · simp only [hS, eq_iff_iff, false_iff, not_true_eq_false, decide_false, Bool.not_false, ↓reduceIte] at hSp2
        cases hSp2
    · simp only [hR, eq_iff_iff, false_iff, not_true_eq_false, decide_false, Bool.not_false, ↓reduceIte] at hSp1
      cases hSp1
  · simp only [hE, eq_iff_iff, false_iff, not_true_eq_false, decide_false, Bool.not_false, ↓reduceIte] at hInit
    cases hInit

/- =========================================================================
   2. Subsystem `MemState` Projection / Lifting Simulation Lemmas
   ========================================================================= -/

theorem is_frame_allocated_lifts (m : MemState) (idx : Word) :
    is_frame_allocated m idx =
      (Gen.FrameAllocator.is_frame_allocated m.toFrameAllocator idx).map
        (fun (r, sub') => (r, m.withFrameAllocator sub')) := by
  dsimp only [is_frame_allocated, Gen.FrameAllocator.is_frame_allocated,
    BITMAP_WORDS, Gen.FrameAllocator.BITMAP_WORDS,
    MemState.toFrameAllocator, MemState.withFrameAllocator]
  iterate 3 (try (split <;> try rfl))

theorem alloc_specific_frame_lifts (m : MemState) (idx : Word) :
    alloc_specific_frame m idx =
      (Gen.FrameAllocator.alloc_specific_frame m.toFrameAllocator idx).map
        (fun (r, sub') => (r, m.withFrameAllocator sub')) := by
  dsimp only [alloc_specific_frame, Gen.FrameAllocator.alloc_specific_frame,
    set_bit_via_ref, Gen.FrameAllocator.set_bit_via_ref,
    BITMAP_WORDS, Gen.FrameAllocator.BITMAP_WORDS,
    ALLOC_OOM, Gen.FrameAllocator.ALLOC_OOM,
    RAM_BASE, Gen.FrameAllocator.RAM_BASE,
    MemState.toFrameAllocator, MemState.withFrameAllocator,
    MemState.ref_frame_bitmap, Gen.FrameAllocator.MemState.ref_frame_bitmap,
    MemState.set_frame_bitmap, Gen.FrameAllocator.MemState.set_frame_bitmap]
  split; · rfl
  split; · rfl
  split; · rfl
  simp only [beq_self_eq_true, ↓reduceIte]
  cases (((m.frame_bitmap (idx >>> (6#64)) ||| ((1#64) <<< (idx &&& (0x3f#64)))) &&&
          ((1#64) <<< (idx &&& (0x3f#64)))) != (0#64))
  · rfl
  · simp only [eq_self, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    iterate 3 (try (split <;> try rfl))

theorem free_frame_lifts (m : MemState) (pa : Word) :
    free_frame m pa =
      (Gen.FrameAllocator.free_frame m.toFrameAllocator pa).map
        (fun (r, sub') => (r, m.withFrameAllocator sub')) := by
  dsimp only [free_frame, Gen.FrameAllocator.free_frame,
    clear_bit_via_ref, Gen.FrameAllocator.clear_bit_via_ref,
    RAM_BASE, Gen.FrameAllocator.RAM_BASE,
    TOTAL_FRAMES, Gen.FrameAllocator.TOTAL_FRAMES,
    BITMAP_WORDS, Gen.FrameAllocator.BITMAP_WORDS,
    MemState.toFrameAllocator, MemState.withFrameAllocator,
    MemState.ref_frame_bitmap, Gen.FrameAllocator.MemState.ref_frame_bitmap,
    MemState.set_frame_bitmap, Gen.FrameAllocator.MemState.set_frame_bitmap]
  split; · rfl
  split; · rfl
  split; · rfl
  split; · rfl
  simp only [beq_self_eq_true, ↓reduceIte]
  cases (((m.frame_bitmap (((pa - (0x80000000#64)) >>> (12#64)) >>> (6#64)) &&&
          (~~~((1#64) <<< (((pa - (0x80000000#64)) >>> (12#64)) &&& (0x3f#64))))) &&&
          ((1#64) <<< (((pa - (0x80000000#64)) >>> (12#64)) &&& (0x3f#64)))) == (0#64)) <;> rfl

theorem register_address_space_lifts (m : MemState) (slot root_pa : Word) :
    register_address_space m slot root_pa =
      (Gen.Sv39MmuGrown.register_address_space m.toSv39MmuGrown slot root_pa).map
        (fun (r, sub') => (r, m.withSv39MmuGrown sub')) := by
  dsimp only [register_address_space, Gen.Sv39MmuGrown.register_address_space,
    AsidTable_set_active, Gen.Sv39MmuGrown.AsidTable_set_active,
    AsidTable_set_root_pt_pa, Gen.Sv39MmuGrown.AsidTable_set_root_pt_pa,
    AsidTable_set_satp_cached, Gen.Sv39MmuGrown.AsidTable_set_satp_cached,
    SatpCsr_ppn_Fits, Gen.Sv39MmuGrown.SatpCsr_ppn_Fits,
    SatpCsr_asid_Fits, Gen.Sv39MmuGrown.SatpCsr_asid_Fits,
    SatpCsr_set_ppn, Gen.Sv39MmuGrown.SatpCsr_set_ppn,
    SatpCsr_set_asid, Gen.Sv39MmuGrown.SatpCsr_set_asid,
    SatpCsr_set_mode, Gen.Sv39MmuGrown.SatpCsr_set_mode,
    SV39_MODE_VAL, Gen.Sv39MmuGrown.SV39_MODE_VAL,
    MemState.toSv39MmuGrown, MemState.withSv39MmuGrown,
    MemState.set_AsidTable_mem, Gen.Sv39MmuGrown.MemState.set_AsidTable_mem]
  split; · rfl
  split; · rfl
  by_cases hB0 : (slot * (4#64)) < (0x40#64)
  · simp only [hB0, eq_self, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases hB1 : ((slot * (4#64)) + (1#64)) < (0x40#64)
    · simp only [hB1, eq_self, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      by_cases hB2 : ((slot * (4#64)) + (2#64)) < (0x40#64)
      · simp only [hB2, eq_self, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rfl
      · simp only [hB2, eq_iff_iff, false_iff, not_true_eq_false, decide_false, Bool.not_false, ↓reduceIte]
        rfl
    · simp only [hB1, eq_iff_iff, false_iff, not_true_eq_false, decide_false, Bool.not_false, ↓reduceIte]
      rfl
  · simp only [hB0, eq_iff_iff, false_iff, not_true_eq_false, decide_false, Bool.not_false, ↓reduceIte]
    rfl

theorem AsidTable_get_active_lifts (m : MemState) (slot : Word) :
    AsidTable_get_active m slot =
      (Gen.Sv39MmuGrown.AsidTable_get_active m.toSv39MmuGrown slot).map
        (fun (r, sub') => (r, m.withSv39MmuGrown sub')) := by
  dsimp only [AsidTable_get_active, Gen.Sv39MmuGrown.AsidTable_get_active,
    MemState.toSv39MmuGrown, MemState.withSv39MmuGrown]
  split <;> rfl

theorem AsidTable_get_root_pt_pa_lifts (m : MemState) (slot : Word) :
    AsidTable_get_root_pt_pa m slot =
      (Gen.Sv39MmuGrown.AsidTable_get_root_pt_pa m.toSv39MmuGrown slot).map
        (fun (r, sub') => (r, m.withSv39MmuGrown sub')) := by
  dsimp only [AsidTable_get_root_pt_pa, Gen.Sv39MmuGrown.AsidTable_get_root_pt_pa,
    MemState.toSv39MmuGrown, MemState.withSv39MmuGrown]
  split <;> rfl

theorem AsidTable_get_satp_cached_lifts (m : MemState) (slot : Word) :
    AsidTable_get_satp_cached m slot =
      (Gen.Sv39MmuGrown.AsidTable_get_satp_cached m.toSv39MmuGrown slot).map
        (fun (r, sub') => (r, m.withSv39MmuGrown sub')) := by
  dsimp only [AsidTable_get_satp_cached, Gen.Sv39MmuGrown.AsidTable_get_satp_cached,
    MemState.toSv39MmuGrown, MemState.withSv39MmuGrown]
  split <;> rfl

theorem mint_root_cap_lifts (m : MemState) (slot base size perms : Word) :
    mint_root_cap m slot base size perms =
      (Gen.CapabilityVault.mint_root_cap m.toCapabilityVault slot base size perms).map
        (fun (r, sub') => (r, m.withCapabilityVault sub')) := by
  dsimp only [mint_root_cap, Gen.CapabilityVault.mint_root_cap,
    compute_cap_tag, Gen.CapabilityVault.compute_cap_tag,
    CAP_STRIDE, Gen.CapabilityVault.CAP_STRIDE,
    CAP_ACTIVE_BIT, Gen.CapabilityVault.CAP_ACTIVE_BIT,
    CAP_MAGIC, Gen.CapabilityVault.CAP_MAGIC,
    MemState.toCapabilityVault, MemState.withCapabilityVault,
    MemState.set_cap_table, Gen.CapabilityVault.MemState.set_cap_table]
  split <;> rfl

theorem check_cap_access_lifts (m : MemState) (slot req_addr req_len req_perms : Word) :
    check_cap_access m slot req_addr req_len req_perms =
      (Gen.CapabilityVault.check_cap_access m.toCapabilityVault slot req_addr req_len req_perms).map
        (fun (r, sub') => (r, m.withCapabilityVault sub')) := by
  dsimp only [check_cap_access, Gen.CapabilityVault.check_cap_access,
    compute_cap_tag, Gen.CapabilityVault.compute_cap_tag,
    CAP_STRIDE, Gen.CapabilityVault.CAP_STRIDE,
    CAP_ACTIVE_BIT, Gen.CapabilityVault.CAP_ACTIVE_BIT,
    CAP_PERM_MASK, Gen.CapabilityVault.CAP_PERM_MASK,
    CAP_MAGIC, Gen.CapabilityVault.CAP_MAGIC,
    STATUS_OK, Gen.CapabilityVault.STATUS_OK,
    STATUS_DENIED, Gen.CapabilityVault.STATUS_DENIED,
    STATUS_CORRUPT_FAULT, Gen.CapabilityVault.STATUS_CORRUPT_FAULT,
    MemState.toCapabilityVault, MemState.withCapabilityVault]
  iterate 8 (try (split <;> try rfl))

theorem spawn_thread_lifts (m : MemState) (tid dom : Word) :
    spawn_thread m tid dom =
      (Gen.MicrokernelIpc.spawn_thread m.toMicrokernelIpc tid dom).map
        (fun (r, sub') => (r, m.withMicrokernelIpc sub')) := by
  dsimp only [spawn_thread, Gen.MicrokernelIpc.spawn_thread,
    TCB_STRIDE, Gen.MicrokernelIpc.TCB_STRIDE,
    THREAD_READY, Gen.MicrokernelIpc.THREAD_READY,
    MemState.toMicrokernelIpc, MemState.withMicrokernelIpc,
    MemState.set_tcb_table, Gen.MicrokernelIpc.MemState.set_tcb_table]
  split <;> rfl

theorem init_endpoint_lifts (m : MemState) (ep : Word) :
    init_endpoint m ep =
      (Gen.MicrokernelIpc.init_endpoint m.toMicrokernelIpc ep).map
        (fun (r, sub') => (r, m.withMicrokernelIpc sub')) := by
  dsimp only [init_endpoint, Gen.MicrokernelIpc.init_endpoint,
    compute_ipc_tag, Gen.MicrokernelIpc.compute_ipc_tag,
    EP_STRIDE, Gen.MicrokernelIpc.EP_STRIDE,
    NO_THREAD, Gen.MicrokernelIpc.NO_THREAD,
    IPC_TAG_MAGIC, Gen.MicrokernelIpc.IPC_TAG_MAGIC,
    MemState.toMicrokernelIpc, MemState.withMicrokernelIpc,
    MemState.set_endpoints, Gen.MicrokernelIpc.MemState.set_endpoints]
  split <;> rfl

theorem mint_ep_cap_lifts (m : MemState) (cslot owner ep rights badge : Word) :
    mint_ep_cap m cslot owner ep rights badge =
      (Gen.MicrokernelIpc.mint_ep_cap m.toMicrokernelIpc cslot owner ep rights badge).map
        (fun (r, sub') => (r, m.withMicrokernelIpc sub')) := by
  dsimp only [mint_ep_cap, Gen.MicrokernelIpc.mint_ep_cap,
    compute_ipc_tag, Gen.MicrokernelIpc.compute_ipc_tag,
    CAP_STRIDE, Gen.MicrokernelIpc.CAP_STRIDE,
    CAP_ACTIVE, Gen.MicrokernelIpc.CAP_ACTIVE,
    IPC_TAG_MAGIC, Gen.MicrokernelIpc.IPC_TAG_MAGIC,
    MemState.toMicrokernelIpc, MemState.withMicrokernelIpc,
    MemState.set_ep_caps, Gen.MicrokernelIpc.MemState.set_ep_caps]
  split <;> rfl

private def opaqueIpcTag (a b c : Word) : Word :=
  compute_ipc_tag a b c

private theorem compute_ipc_tag_opaque (a b c : Word) :
    compute_ipc_tag a b c = opaqueIpcTag a b c := rfl

private theorem sub_compute_ipc_tag_opaque (a b c : Word) :
    Gen.MicrokernelIpc.compute_ipc_tag a b c = opaqueIpcTag a b c := rfl

attribute [irreducible] opaqueIpcTag

theorem ipc_wait_recv_lifts (m : MemState) (caller_tid cslot : Word) :
    ipc_wait_recv m caller_tid cslot =
      (Gen.MicrokernelIpc.ipc_wait_recv m.toMicrokernelIpc caller_tid cslot).map
        (fun (r, sub') => (r, m.withMicrokernelIpc sub')) := by
  dsimp only [ipc_wait_recv, Gen.MicrokernelIpc.ipc_wait_recv,
    write_word_at, Gen.MicrokernelIpc.write_word_at,
    CAP_STRIDE, Gen.MicrokernelIpc.CAP_STRIDE,
    CAP_ACTIVE, Gen.MicrokernelIpc.CAP_ACTIVE,
    RIGHT_RECV, Gen.MicrokernelIpc.RIGHT_RECV,
    MAX_ENDPOINTS, Gen.MicrokernelIpc.MAX_ENDPOINTS,
    EP_STRIDE, Gen.MicrokernelIpc.EP_STRIDE,
    NO_THREAD, Gen.MicrokernelIpc.NO_THREAD,
    TCB_STRIDE, Gen.MicrokernelIpc.TCB_STRIDE,
    THREAD_READY, Gen.MicrokernelIpc.THREAD_READY,
    THREAD_BLOCKED_RECV, Gen.MicrokernelIpc.THREAD_BLOCKED_RECV,
    IPC_OK, Gen.MicrokernelIpc.IPC_OK,
    IPC_ERR_DENIED, Gen.MicrokernelIpc.IPC_ERR_DENIED,
    IPC_ERR_BUSY, Gen.MicrokernelIpc.IPC_ERR_BUSY,
    IPC_ERR_CORRUPT, Gen.MicrokernelIpc.IPC_ERR_CORRUPT,
    MemState.toMicrokernelIpc, MemState.withMicrokernelIpc,
    MemState.ref_tcb_table, Gen.MicrokernelIpc.MemState.ref_tcb_table,
    MemState.set_tcb_table, Gen.MicrokernelIpc.MemState.set_tcb_table,
    MemState.set_endpoints, Gen.MicrokernelIpc.MemState.set_endpoints]
  simp only [compute_ipc_tag_opaque, sub_compute_ipc_tag_opaque]
  by_cases h1 : ((cslot * (4#64)) + (3#64)) < (0x40#64)
  · simp only [h1, eq_self, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases (m.ep_caps ((cslot * (4#64)) + (3#64)) != opaqueIpcTag (m.ep_caps (cslot * (4#64))) (m.ep_caps ((cslot * (4#64)) + (1#64))) (m.ep_caps ((cslot * (4#64)) + (2#64))))
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases ((m.ep_caps ((cslot * (4#64)) + (2#64)) &&& (8#64)) == (0#64))
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases (m.ep_caps (cslot * (4#64)) != caller_tid)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases ((m.ep_caps ((cslot * (4#64)) + (2#64)) &&& (2#64)) == (0#64))
          · simp only [Bool.false_eq_true, ↓reduceIte]
            by_cases h5 : (4#64) <= m.ep_caps ((cslot * (4#64)) + (1#64))
            · simp only [h5, eq_self, ↓reduceIte]; rfl
            · simp only [h5, eq_iff_iff, false_iff, not_true_eq_false, ↓reduceIte]
              by_cases h6 : ((m.ep_caps ((cslot * (4#64)) + (1#64)) * (4#64)) + (3#64)) < (0x10#64)
              · simp only [h6, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                cases (m.endpoints ((m.ep_caps ((cslot * (4#64)) + (1#64)) * (4#64)) + (3#64)) != opaqueIpcTag (m.endpoints (m.ep_caps ((cslot * (4#64)) + (1#64)) * (4#64))) (m.endpoints ((m.ep_caps ((cslot * (4#64)) + (1#64)) * (4#64)) + (1#64))) (m.endpoints ((m.ep_caps ((cslot * (4#64)) + (1#64)) * (4#64)) + (2#64))))
                · simp only [Bool.false_eq_true, ↓reduceIte]
                  cases (m.endpoints (m.ep_caps ((cslot * (4#64)) + (1#64)) * (4#64)) != (0xff#64))
                  · simp only [Bool.false_eq_true, ↓reduceIte]
                    by_cases h9 : (caller_tid * (4#64)) < (0x20#64)
                    · simp only [h9, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                      cases (m.tcb_table (caller_tid * (4#64)) != (1#64)) <;> rfl
                    · simp only [h9, false_iff, not_true_eq_false, decide_false, Bool.not_false, ↓reduceIte]; rfl
                  · rfl
                · rfl
              · simp only [h6, false_iff, not_true_eq_false, decide_false, Bool.not_false, ↓reduceIte]; rfl
          · rfl
        · rfl
      · rfl
    · rfl
  · simp only [h1, eq_iff_iff, false_iff, not_true_eq_false, decide_false, Bool.not_false, ↓reduceIte]; rfl

theorem ipc_send_sync_lifts (m : MemState) (caller_tid cslot payload : Word) :
    ipc_send_sync m caller_tid cslot payload =
      (Gen.MicrokernelIpc.ipc_send_sync m.toMicrokernelIpc caller_tid cslot payload).map
        (fun (r, sub') => (r, m.withMicrokernelIpc sub')) := by
  dsimp only [ipc_send_sync, Gen.MicrokernelIpc.ipc_send_sync,
    write_word_at, Gen.MicrokernelIpc.write_word_at,
    CAP_STRIDE, Gen.MicrokernelIpc.CAP_STRIDE,
    CAP_ACTIVE, Gen.MicrokernelIpc.CAP_ACTIVE,
    RIGHT_SEND, Gen.MicrokernelIpc.RIGHT_SEND,
    MAX_ENDPOINTS, Gen.MicrokernelIpc.MAX_ENDPOINTS,
    MAX_THREADS, Gen.MicrokernelIpc.MAX_THREADS,
    EP_STRIDE, Gen.MicrokernelIpc.EP_STRIDE,
    NO_THREAD, Gen.MicrokernelIpc.NO_THREAD,
    TCB_STRIDE, Gen.MicrokernelIpc.TCB_STRIDE,
    THREAD_READY, Gen.MicrokernelIpc.THREAD_READY,
    THREAD_BLOCKED_RECV, Gen.MicrokernelIpc.THREAD_BLOCKED_RECV,
    IPC_OK, Gen.MicrokernelIpc.IPC_OK,
    IPC_ERR_DENIED, Gen.MicrokernelIpc.IPC_ERR_DENIED,
    IPC_ERR_WOULD_BLOCK, Gen.MicrokernelIpc.IPC_ERR_WOULD_BLOCK,
    IPC_ERR_CORRUPT, Gen.MicrokernelIpc.IPC_ERR_CORRUPT,
    MemState.toMicrokernelIpc, MemState.withMicrokernelIpc,
    MemState.ref_tcb_table, Gen.MicrokernelIpc.MemState.ref_tcb_table,
    MemState.set_tcb_table, Gen.MicrokernelIpc.MemState.set_tcb_table,
    MemState.set_endpoints, Gen.MicrokernelIpc.MemState.set_endpoints]
  simp only [compute_ipc_tag_opaque, sub_compute_ipc_tag_opaque]
  by_cases h1 : ((cslot * (4#64)) + (3#64)) < (0x40#64)
  · simp only [h1, eq_self, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases (m.ep_caps ((cslot * (4#64)) + (3#64)) != opaqueIpcTag (m.ep_caps (cslot * (4#64))) (m.ep_caps ((cslot * (4#64)) + (1#64))) (m.ep_caps ((cslot * (4#64)) + (2#64))))
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases ((m.ep_caps ((cslot * (4#64)) + (2#64)) &&& (8#64)) == (0#64))
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases (m.ep_caps (cslot * (4#64)) != caller_tid)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases ((m.ep_caps ((cslot * (4#64)) + (2#64)) &&& (1#64)) == (0#64))
          · simp only [Bool.false_eq_true, ↓reduceIte]
            by_cases h5 : (4#64) <= m.ep_caps ((cslot * (4#64)) + (1#64))
            · simp only [h5, eq_self, ↓reduceIte]; rfl
            · simp only [h5, eq_iff_iff, false_iff, not_true_eq_false, ↓reduceIte]
              by_cases h6 : ((m.ep_caps ((cslot * (4#64)) + (1#64)) * (4#64)) + (3#64)) < (0x10#64)
              · simp only [h6, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                cases (m.endpoints ((m.ep_caps ((cslot * (4#64)) + (1#64)) * (4#64)) + (3#64)) != opaqueIpcTag (m.endpoints (m.ep_caps ((cslot * (4#64)) + (1#64)) * (4#64))) (m.endpoints ((m.ep_caps ((cslot * (4#64)) + (1#64)) * (4#64)) + (1#64))) (m.endpoints ((m.ep_caps ((cslot * (4#64)) + (1#64)) * (4#64)) + (2#64))))
                · simp only [Bool.false_eq_true, ↓reduceIte]
                  cases (m.endpoints (m.ep_caps ((cslot * (4#64)) + (1#64)) * (4#64)) == (0xff#64))
                  · simp only [Bool.false_eq_true, ↓reduceIte]
                    by_cases h9 : (8#64) <= m.endpoints (m.ep_caps ((cslot * (4#64)) + (1#64)) * (4#64))
                    · simp only [h9, ↓reduceIte]; rfl
                    · simp only [h9, false_iff, not_true_eq_false, ↓reduceIte]
                      cases (m.endpoints (m.ep_caps ((cslot * (4#64)) + (1#64)) * (4#64)) == caller_tid)
                      · simp only [Bool.false_eq_true, ↓reduceIte]
                        by_cases h11 : ((m.endpoints (m.ep_caps ((cslot * (4#64)) + (1#64)) * (4#64)) * (4#64)) + (3#64)) < (0x20#64)
                        · simp only [h11, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                          cases (m.tcb_table (m.endpoints (m.ep_caps ((cslot * (4#64)) + (1#64)) * (4#64)) * (4#64)) != (2#64)) <;> rfl
                        · simp only [h11, false_iff, not_true_eq_false, decide_false, Bool.not_false, ↓reduceIte]; rfl
                      · rfl
                  · rfl
                · rfl
              · simp only [h6, false_iff, not_true_eq_false, decide_false, Bool.not_false, ↓reduceIte]; rfl
          · rfl
        · rfl
      · rfl
    · rfl
  · simp only [h1, eq_iff_iff, false_iff, not_true_eq_false, decide_false, Bool.not_false, ↓reduceIte]; rfl

theorem read_thread_state_lifts (m : MemState) (tid : Word) :
    read_thread_state m tid =
      (Gen.MicrokernelIpc.read_thread_state m.toMicrokernelIpc tid).map
        (fun (r, sub') => (r, m.withMicrokernelIpc sub')) := by
  dsimp only [read_thread_state, Gen.MicrokernelIpc.read_thread_state,
    TCB_STRIDE, Gen.MicrokernelIpc.TCB_STRIDE,
    MemState.toMicrokernelIpc, MemState.withMicrokernelIpc]
  split <;> rfl

theorem read_thread_msg_lifts (m : MemState) (tid : Word) :
    read_thread_msg m tid =
      (Gen.MicrokernelIpc.read_thread_msg m.toMicrokernelIpc tid).map
        (fun (r, sub') => (r, m.withMicrokernelIpc sub')) := by
  dsimp only [read_thread_msg, Gen.MicrokernelIpc.read_thread_msg,
    TCB_STRIDE, Gen.MicrokernelIpc.TCB_STRIDE,
    MemState.toMicrokernelIpc, MemState.withMicrokernelIpc]
  split <;> rfl

theorem read_thread_badge_lifts (m : MemState) (tid : Word) :
    read_thread_badge m tid =
      (Gen.MicrokernelIpc.read_thread_badge m.toMicrokernelIpc tid).map
        (fun (r, sub') => (r, m.withMicrokernelIpc sub')) := by
  dsimp only [read_thread_badge, Gen.MicrokernelIpc.read_thread_badge,
    TCB_STRIDE, Gen.MicrokernelIpc.TCB_STRIDE,
    MemState.toMicrokernelIpc, MemState.withMicrokernelIpc]
  split <;> rfl

theorem kernel_boot_init_pure_csr (scauseVal sepcVal : Word) (m : MemState) (trap_vec root_pt_pa : Word) :
    kernel_boot_init (pureBootExtEnv scauseVal sepcVal) m trap_vec root_pt_pa = some ((), m) :=
  rfl

theorem kernel_trap_handler_lifts (scauseVal sepcVal : Word) (m : MemState) (a0 a1 : Word) :
    kernel_trap_handler (pureBootExtEnv scauseVal sepcVal) m a0 a1 =
      (Gen.RiscvTrapKernel.kernel_trap_handler
        (Proofs.RiscvTrapKernel.pureCsrExtEnv scauseVal sepcVal)
        m.toRiscvTrapKernel a0 a1).map
        (fun (r, sub') => (r, m.withRiscvTrapKernel sub')) := by
  dsimp only [kernel_trap_handler, Gen.RiscvTrapKernel.kernel_trap_handler,
    pureBootExtEnv, Proofs.RiscvTrapKernel.pureCsrExtEnv,
    bump_stat, Gen.RiscvTrapKernel.bump_stat,
    SCAUSE_ECALL_UMODE, Gen.RiscvTrapKernel.SCAUSE_ECALL_UMODE,
    SCAUSE_S_TIMER_IRQ, Gen.RiscvTrapKernel.SCAUSE_S_TIMER_IRQ,
    SCAUSE_INST_PAGE_FAULT, Gen.RiscvTrapKernel.SCAUSE_INST_PAGE_FAULT,
    SCAUSE_LOAD_PAGE_FAULT, Gen.RiscvTrapKernel.SCAUSE_LOAD_PAGE_FAULT,
    SCAUSE_STORE_PAGE_FAULT, Gen.RiscvTrapKernel.SCAUSE_STORE_PAGE_FAULT,
    TRAP_ACTION_RESUME, Gen.RiscvTrapKernel.TRAP_ACTION_RESUME,
    TRAP_ACTION_TIMER_TICK, Gen.RiscvTrapKernel.TRAP_ACTION_TIMER_TICK,
    TRAP_ACTION_KILL_TASK, Gen.RiscvTrapKernel.TRAP_ACTION_KILL_TASK,
    TRAP_ACTION_UNHANDLED, Gen.RiscvTrapKernel.TRAP_ACTION_UNHANDLED,
    MemState.toRiscvTrapKernel, MemState.withRiscvTrapKernel,
    MemState.ref_kernel_counters, Gen.RiscvTrapKernel.MemState.ref_kernel_counters,
    MemState.set_kernel_counters, Gen.RiscvTrapKernel.MemState.set_kernel_counters]
  split
  · cases (a0 == (1#64)) <;> rfl
  · split
    · rfl
    · split <;> rfl

/- =========================================================================
   3. Flagship Compositional Cross-Module Microkernel Theorems
   ========================================================================= -/

/-- Theorem 1 — Transactional Partition Boot OOM Rollback & Full 5-Subsystem Restoration:
    Reusing `Proofs.FrameAllocator.alloc_then_free_roundtrip` and
    `Proofs.FrameAllocator.alloc_specific_frame_oom_when_taken`:
    If `pt_frame_idx` is free in `mem0` while `mem_frame_idx` is already allocated,
    `boot_partition_domain` rolls back the first allocation via `free_frame`, returns
    `BOOT_ERR_OOM`, restores `frame_bitmap` pointwise at every word `w`, and leaves
    `cap_table`, `AsidTable_mem`, `tcb_table`, `endpoints`, `ep_caps`, and `kernel_counters`
    strictly untouched. -/
theorem boot_partition_oom_rollback_restores_all_subsystems
    (mem0 : MemState)
    (scauseVal sepcVal pt_frame_idx mem_frame_idx asid_slot trap_vec cap_slot perms tid domain_id : Word)
    (hPtIdx : ValidFrameIndex pt_frame_idx = true)
    (hMemIdx : ValidFrameIndex mem_frame_idx = true)
    (hDistinct : (pt_frame_idx != mem_frame_idx) = true)
    (hPtFree : is_frame_allocated mem0 pt_frame_idx = some (false, mem0))
    (hMemTaken : is_frame_allocated mem0 mem_frame_idx = some (true, mem0)) :
    ∃ mem_rb : MemState,
      boot_partition_domain (pureBootExtEnv scauseVal sepcVal) mem0
        pt_frame_idx mem_frame_idx asid_slot trap_vec cap_slot perms tid domain_id =
          some (BOOT_ERR_OOM, mem_rb) ∧
      is_frame_allocated mem_rb pt_frame_idx = some (false, mem_rb) ∧
      (∀ w : Word, mem_rb.frame_bitmap w = mem0.frame_bitmap w) ∧
      mem_rb.cap_table = mem0.cap_table ∧
      mem_rb.AsidTable_mem = mem0.AsidTable_mem ∧
      mem_rb.tcb_table = mem0.tcb_table ∧
      mem_rb.endpoints = mem0.endpoints ∧
      mem_rb.ep_caps = mem0.ep_caps ∧
      mem_rb.kernel_counters = mem0.kernel_counters := by
  have hPtFreeSub :=
    unlift_frame_alloc mem0 mem0 false _ (by rwa [is_frame_allocated_lifts] at hPtFree)
  have hMemTakenSub :=
    unlift_frame_alloc mem0 mem0 true _ (by rwa [is_frame_allocated_lifts] at hMemTaken)
  rcases Proofs.FrameAllocator.alloc_specific_frame_correct mem0.toFrameAllocator pt_frame_idx hPtIdx hPtFreeSub with
    ⟨fa1_corr, hAlloc1Corr, _, _, _⟩
  rcases Proofs.FrameAllocator.alloc_then_free_roundtrip mem0.toFrameAllocator pt_frame_idx hPtIdx hPtFreeSub with
    ⟨pt_pa, fa1, fa2, hAlloc1, hFree1, hFreeAfter, hBitmapRestore⟩
  have hPaEq : pt_pa = RAM_BASE + (pt_frame_idx <<< (12#64)) := by
    rw [hAlloc1Corr] at hAlloc1
    injection hAlloc1 with hPair
    exact (congrArg Prod.fst hPair).symm
  subst hPaEq
  have hNeSym : (mem_frame_idx != pt_frame_idx) = true := by
    revert hDistinct; bv_decide
  have hMemStillTaken :
      Gen.FrameAllocator.is_frame_allocated fa1 mem_frame_idx = some (true, fa1) :=
    Proofs.FrameAllocator.alloc_specific_frame_non_interference
      mem0.toFrameAllocator fa1 pt_frame_idx mem_frame_idx
      (RAM_BASE + (pt_frame_idx <<< (12#64))) true
      hPtIdx hMemIdx hNeSym hAlloc1 hMemTakenSub
  have hOom2 :
      Gen.FrameAllocator.alloc_specific_frame fa1 mem_frame_idx =
        some (Gen.FrameAllocator.ALLOC_OOM, fa1) :=
    Proofs.FrameAllocator.alloc_specific_frame_oom_when_taken fa1 mem_frame_idx hMemIdx hMemStillTaken
  rcases frame_pa_sv39_and_cap_safe pt_frame_idx hPtIdx with ⟨hPtGuardFalse, _, _⟩
  let mem1 := mem0.withFrameAllocator fa1
  let mem_rb := mem1.withFrameAllocator fa2
  have hToFa1 : mem1.toFrameAllocator = fa1 := by cases fa1; rfl
  have hToFa2 : mem_rb.toFrameAllocator = fa2 := by cases fa2; rfl
  refine ⟨mem_rb, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · dsimp only [boot_partition_domain]
    rw [alloc_specific_frame_lifts mem0 pt_frame_idx, hAlloc1]
    dsimp only [Option.map]
    rw [hPtGuardFalse]
    simp only [Bool.false_eq_true, ↓reduceIte]
    change (match alloc_specific_frame mem1 mem_frame_idx with
      | none => none
      | some (__res_1, mem) => _) = _
    rw [alloc_specific_frame_lifts mem1 mem_frame_idx, hToFa1, hOom2]
    dsimp only [Option.map]
    have hOomGuard :
        ((Gen.FrameAllocator.ALLOC_OOM == ALLOC_OOM) ||
         (((0xffffffffffffffff#64) - PAGE_SIZE_4K) < Gen.FrameAllocator.ALLOC_OOM)) = true := by decide
    rw [hOomGuard]
    simp only [↓reduceIte]
    have hWithFa1Id : mem1.withFrameAllocator fa1 = mem1 := rfl
    rw [hWithFa1Id, free_frame_lifts mem1 (RAM_BASE + (pt_frame_idx <<< (12#64))), hToFa1, hFree1]
    rfl
  · rw [is_frame_allocated_lifts, hToFa2, hFreeAfter]
    rfl
  · intro w
    exact hBitmapRestore w

/-- Theorem 2 — 5-Subsystem Compositional Partition Boot Correctness & Cross-Domain Isolation:
    Composes `Proofs.FrameAllocator`, `Proofs.Sv39MmuGrown`, `Proofs.CapabilityVault`,
    `Proofs.MicrokernelIpc`, and `Proofs.RiscvTrapKernel` across `boot_partition_domain`:
    When both `pt_frame_idx` and `mem_frame_idx` (`pt_frame_idx != mem_frame_idx`) are free,
    booting a partition domain succeeds deterministically and simultaneously guarantees:
      1. Both frames become allocated while every other frame `other` is untouched.
      2. SV39 mode-8 `satp` is registered for `asid_slot` with PPN decoding to `root_pt_pa`,
         while every other ASID row `other_asid != asid_slot` is untouched.
      3. An active 4 KiB capability covering `mem_pa` is minted in `cap_slot` (passing
         `check_cap_access` with `STATUS_OK`) while isolating every `other_cap != cap_slot`.
      4. Thread `tid` is spawned in `THREAD_READY` while isolating every `other_tid != tid`
         and preserving `endpoints`, `ep_caps`, and `kernel_counters` untouched. -/
theorem boot_partition_domain_compositional_correctness_and_isolation
    (mem0 : MemState)
    (scauseVal sepcVal pt_frame_idx mem_frame_idx asid_slot trap_vec cap_slot perms tid domain_id : Word)
    (hPtIdx : ValidFrameIndex pt_frame_idx = true)
    (hMemIdx : ValidFrameIndex mem_frame_idx = true)
    (hDistinctFrames : (pt_frame_idx != mem_frame_idx) = true)
    (hAsid : AsidTable_Row asid_slot = true)
    (hCapSlot : ValidSlot cap_slot = true)
    (hPerms : ValidPerms perms = true)
    (hPermsNz : (perms != (0#64)) = true)
    (hTid : ValidTid tid = true)
    (hPtFree : is_frame_allocated mem0 pt_frame_idx = some (false, mem0))
    (hMemFree : is_frame_allocated mem0 mem_frame_idx = some (false, mem0)) :
    let root_pt_pa := RAM_BASE + (pt_frame_idx <<< (12#64))
    let mem_pa := RAM_BASE + (mem_frame_idx <<< (12#64))
    ∃ (satp : Word) (mem_boot : MemState),
      boot_partition_domain (pureBootExtEnv scauseVal sepcVal) mem0
        pt_frame_idx mem_frame_idx asid_slot trap_vec cap_slot perms tid domain_id =
          some (satp, mem_boot) ∧
      -- (1) FrameAllocator invariants:
      is_frame_allocated mem_boot pt_frame_idx = some (true, mem_boot) ∧
      is_frame_allocated mem_boot mem_frame_idx = some (true, mem_boot) ∧
      (∀ (other : Word) (used : Bool),
        ValidFrameIndex other = true →
        (other != pt_frame_idx) = true →
        (other != mem_frame_idx) = true →
        is_frame_allocated mem0 other = some (used, mem0) →
        is_frame_allocated mem_boot other = some (used, mem_boot)) ∧
      -- (2) Sv39MmuGrown invariants:
      SatpCsr_get_mode satp = SV39_MODE_VAL ∧
      SatpCsr_get_asid satp = asid_slot ∧
      (SatpCsr_get_ppn satp <<< (12#64)) = root_pt_pa ∧
      AsidTable_get_active mem_boot asid_slot = some (1#64, mem_boot) ∧
      AsidTable_get_root_pt_pa mem_boot asid_slot = some (root_pt_pa, mem_boot) ∧
      (∀ (other_asid off : Word),
        AsidTable_Row other_asid = true →
        (other_asid != asid_slot) = true →
        off < (4#64) →
        mem_boot.AsidTable_mem ((other_asid * (4#64)) + off) =
          mem0.AsidTable_mem ((other_asid * (4#64)) + off)) ∧
      -- (3) CapabilityVault invariants:
      check_cap_access mem_boot cap_slot mem_pa (8#64) perms = some (STATUS_OK, mem_boot) ∧
      (∀ (other_slot off : Word),
        ValidSlot other_slot = true →
        (cap_slot != other_slot) = true →
        off < (4#64) →
        mem_boot.cap_table ((other_slot * CAP_STRIDE) + off) =
          mem0.cap_table ((other_slot * CAP_STRIDE) + off)) ∧
      -- (4) MicrokernelIpc & RiscvTrapKernel invariants:
      read_thread_state mem_boot tid = some (THREAD_READY, mem_boot) ∧
      (∀ (other_tid off : Word),
        ValidTid other_tid = true →
        (other_tid != tid) = true →
        off < (4#64) →
        mem_boot.tcb_table ((other_tid * TCB_STRIDE) + off) =
          mem0.tcb_table ((other_tid * TCB_STRIDE) + off)) ∧
      mem_boot.endpoints = mem0.endpoints ∧
      mem_boot.ep_caps = mem0.ep_caps ∧
      mem_boot.kernel_counters = mem0.kernel_counters := by
  intro root_pt_pa mem_pa
  have hPtFreeSub :=
    unlift_frame_alloc mem0 mem0 false _ (by rwa [is_frame_allocated_lifts] at hPtFree)
  have hMemFreeSub :=
    unlift_frame_alloc mem0 mem0 false _ (by rwa [is_frame_allocated_lifts] at hMemFree)
  -- Step 1: Allocate `pt_frame_idx` and `mem_frame_idx` via `Proofs.FrameAllocator`
  rcases Proofs.FrameAllocator.alloc_specific_frame_correct
      mem0.toFrameAllocator pt_frame_idx hPtIdx hPtFreeSub with
    ⟨fa1, hAlloc1, _, _, hPtAlloc1⟩
  have hNeSym : (mem_frame_idx != pt_frame_idx) = true := by
    revert hDistinctFrames; bv_decide
  have hMemFreeAfter1 :
      Gen.FrameAllocator.is_frame_allocated fa1 mem_frame_idx = some (false, fa1) :=
    Proofs.FrameAllocator.alloc_specific_frame_non_interference
      mem0.toFrameAllocator fa1 pt_frame_idx mem_frame_idx root_pt_pa false
      hPtIdx hMemIdx hNeSym hAlloc1 hMemFreeSub
  rcases Proofs.FrameAllocator.alloc_specific_frame_correct
      fa1 mem_frame_idx hMemIdx hMemFreeAfter1 with
    ⟨fa2, hAlloc2, _, _, hMemAlloc2⟩
  have hPtAlloc2 :
      Gen.FrameAllocator.is_frame_allocated fa2 pt_frame_idx = some (true, fa2) :=
    Proofs.FrameAllocator.alloc_specific_frame_non_interference
      fa1 fa2 mem_frame_idx pt_frame_idx mem_pa true
      hMemIdx hPtIdx hDistinctFrames hAlloc2 hPtAlloc1
  rcases frame_pa_sv39_and_cap_safe pt_frame_idx hPtIdx with ⟨hPtGuardFalse, _, hPtAligned4K⟩
  rcases frame_pa_sv39_and_cap_safe mem_frame_idx hMemIdx with ⟨_, hMemGuardFalse, _⟩

  -- Step 2: Register SV39 address space via `Proofs.Sv39MmuGrown`
  rcases Proofs.Sv39MmuGrown.register_address_space_correct_and_isolated
      mem0.toSv39MmuGrown asid_slot root_pt_pa hAsid hPtAligned4K with
    ⟨satp, sv1, hRegSv, hSatpMode, hSatpAsid, hSatpPpn, hAsidAct, hAsidRoot, _, hAsidIso⟩

  -- Step 3: Mint 4 KiB memory capability via `Proofs.CapabilityVault`
  have hPermsSelf : ((perms &&& perms) == perms) = true := by bv_decide
  have hBaseLe : mem_pa <= mem_pa := by bv_decide
  have hOffLe : (mem_pa - mem_pa) <= PAGE_SIZE_4K := by bv_decide
  have hLenLe : (8#64) <= (PAGE_SIZE_4K - (mem_pa - mem_pa)) := by bv_decide
  rcases Proofs.CapabilityVault.mint_then_check_access_ok
      mem0.toCapabilityVault cap_slot mem_pa PAGE_SIZE_4K perms mem_pa (8#64) perms
      hCapSlot hPerms hPermsSelf hBaseLe hOffLe hLenLe with
    ⟨cv1, hMintCv, hCheckCv⟩

  -- Step 4: Spawn initial partition thread via `Proofs.MicrokernelIpc`
  rcases Proofs.MicrokernelIpc.spawn_thread_tcb_non_interference
      mem0.toMicrokernelIpc tid domain_id hTid with
    ⟨ipc1, hSpawnIpc, hThreadReadyIpc, _, _, hEpEq, hEpCapsEq, hTcbIso⟩

  -- Assemble composed `mem_boot` across all 5 orthogonal subsystem projections!
  let m1 := mem0.withFrameAllocator fa1
  let m2 := m1.withFrameAllocator fa2
  let m3 := m2.withSv39MmuGrown sv1
  let m4 := m3.withCapabilityVault cv1
  let mem_boot := m4.withMicrokernelIpc ipc1

  have hM1Fa : m1.toFrameAllocator = fa1 := by cases fa1; rfl
  have hBootFa : mem_boot.toFrameAllocator = fa2 := by cases fa2; rfl
  have hBootSv : mem_boot.toSv39MmuGrown = sv1 := by cases sv1; rfl
  have hBootCv : mem_boot.toCapabilityVault = cv1 := by cases cv1; rfl
  have hBootIpc : mem_boot.toMicrokernelIpc = ipc1 := by cases ipc1; rfl

  refine ⟨satp, mem_boot, ?_, ?_, ?_, ?_, hSatpMode, hSatpAsid, hSatpPpn, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
  · -- Full execution of `boot_partition_domain`
    dsimp only [boot_partition_domain]
    rw [alloc_specific_frame_lifts mem0 pt_frame_idx, hAlloc1]
    dsimp only [Option.map]
    change (if ((root_pt_pa == ALLOC_OOM) || ((root_pt_pa >>> (0x38#64)) != (0#64))) = true then _ else _) = _
    rw [hPtGuardFalse]
    simp only [Bool.false_eq_true, ↓reduceIte]
    change (match alloc_specific_frame m1 mem_frame_idx with | none => none | some (__res_1, mem) => _) = _
    rw [alloc_specific_frame_lifts m1 mem_frame_idx, hM1Fa, hAlloc2]
    dsimp only [Option.map]
    change (if ((mem_pa == ALLOC_OOM) || (((0xffffffffffffffff#64) - PAGE_SIZE_4K) < mem_pa)) = true then _ else _) = _
    rw [hMemGuardFalse]
    simp only [Bool.false_eq_true, ↓reduceIte]
    change (match register_address_space m2 asid_slot root_pt_pa with | none => none | some (__res_3, mem) => _) = _
    have hM2Sv : m2.toSv39MmuGrown = mem0.toSv39MmuGrown := rfl
    rw [register_address_space_lifts m2 asid_slot root_pt_pa, hM2Sv, hRegSv]
    dsimp only [Option.map]
    change (match kernel_boot_init (pureBootExtEnv scauseVal sepcVal) m3 trap_vec root_pt_pa with
      | none => none | some ((), mem) => _) = _
    rw [kernel_boot_init_pure_csr]
    change (match mint_root_cap m3 cap_slot mem_pa PAGE_SIZE_4K perms with
      | none => none | some ((), mem) => _) = _
    have hM3Cv : m3.toCapabilityVault = mem0.toCapabilityVault := rfl
    rw [mint_root_cap_lifts m3 cap_slot mem_pa PAGE_SIZE_4K perms, hM3Cv, hMintCv]
    dsimp only [Option.map]
    change (match spawn_thread m4 tid domain_id with | none => none | some ((), mem) => _) = _
    have hM4Ipc : m4.toMicrokernelIpc = mem0.toMicrokernelIpc := rfl
    rw [spawn_thread_lifts m4 tid domain_id, hM4Ipc, hSpawnIpc]
    rfl
  · rw [is_frame_allocated_lifts, hBootFa, hPtAlloc2]; rfl
  · rw [is_frame_allocated_lifts, hBootFa, hMemAlloc2]; rfl
  · intro other used hOther hNePt hNeMem hBefore
    have hBeforeSub :=
      unlift_frame_alloc mem0 mem0 used _ (by rwa [is_frame_allocated_lifts] at hBefore)
    have hAfter1 :=
      Proofs.FrameAllocator.alloc_specific_frame_non_interference
        mem0.toFrameAllocator fa1 pt_frame_idx other root_pt_pa used
        hPtIdx hOther hNePt hAlloc1 hBeforeSub
    have hAfter2 :=
      Proofs.FrameAllocator.alloc_specific_frame_non_interference
        fa1 fa2 mem_frame_idx other mem_pa used
        hMemIdx hOther hNeMem hAlloc2 hAfter1
    rw [is_frame_allocated_lifts, hBootFa, hAfter2]
    rfl
  · rw [AsidTable_get_active_lifts, hBootSv, hAsidAct]; rfl
  · rw [AsidTable_get_root_pt_pa_lifts, hBootSv, hAsidRoot]; rfl
  · intro other_asid off hOtherAsid hNeAsid hOff
    exact hAsidIso other_asid off hOtherAsid hNeAsid hOff
  · rw [check_cap_access_lifts, hBootCv, hCheckCv]; rfl
  · intro other_slot off hOtherSlot hNeSlot hOff
    exact Proofs.CapabilityVault.mint_root_cap_slot_isolation
      mem0.toCapabilityVault cv1 cap_slot other_slot mem_pa PAGE_SIZE_4K perms off
      hCapSlot hOtherSlot hNeSlot hOff hMintCv
  · rw [read_thread_state_lifts, hBootIpc, hThreadReadyIpc]; rfl
  · intro other_tid off hOtherTid hNeTid hOff
    exact hTcbIso other_tid off hOtherTid hNeTid hOff
  · exact hEpEq
  · exact hEpCapsEq

/-- Theorem 3A — Cross-Module Page-Fault Trap Containment (`RiscvTrapKernel` → `MicrokernelBoot`):
    Reusing `Proofs.RiscvTrapKernel.trap_page_fault_kills_task_and_isolates_counter`:
    On any RISC-V page fault (`12, 13, 15`), `dispatch_verified_syscall_ipc` terminates
    early with `STATUS_DENIED`, increments `kernel_counters[2]` by `1`, and never touches
    `frame_bitmap`, `cap_table`, `AsidTable_mem`, `tcb_table`, `endpoints`, or `ep_caps`. -/
theorem dispatch_syscall_page_fault_fails_closed
    (mem0 : MemState)
    (cause epc caller_tid cap_slot req_addr req_perms send_cslot payload : Word)
    (hPF : cause = SCAUSE_INST_PAGE_FAULT ∨
           cause = SCAUSE_LOAD_PAGE_FAULT ∨
           cause = SCAUSE_STORE_PAGE_FAULT) :
    ∃ mem_pf : MemState,
      dispatch_verified_syscall_ipc (pureBootExtEnv cause epc) mem0
        caller_tid cap_slot req_addr req_perms send_cslot payload =
          some (STATUS_DENIED, mem_pf) ∧
      mem_pf.kernel_counters (2#64) = mem0.kernel_counters (2#64) + (1#64) ∧
      (∀ k : Word, k ≠ (2#64) → mem_pf.kernel_counters k = mem0.kernel_counters k) ∧
      mem_pf.frame_bitmap = mem0.frame_bitmap ∧
      mem_pf.cap_table = mem0.cap_table ∧
      mem_pf.AsidTable_mem = mem0.AsidTable_mem ∧
      mem_pf.tcb_table = mem0.tcb_table ∧
      mem_pf.endpoints = mem0.endpoints ∧
      mem_pf.ep_caps = mem0.ep_caps := by
  rcases Proofs.RiscvTrapKernel.trap_page_fault_kills_task_and_isolates_counter
      mem0.toRiscvTrapKernel cause epc (1#64) payload hPF with
    ⟨tk1, hTrapPf, hCnt2, hCntOther⟩
  let mem_pf := mem0.withRiscvTrapKernel tk1
  refine ⟨mem_pf, ?_, hCnt2, hCntOther, rfl, rfl, rfl, rfl, rfl, rfl⟩
  dsimp only [dispatch_verified_syscall_ipc]
  rw [kernel_trap_handler_lifts, hTrapPf]
  rfl

/-- Theorem 3B — Cross-Module SEU Capability Corruption Containment (`RiscvTrapKernel` + `CapabilityVault` → `MicrokernelBoot`):
    Reusing `Proofs.RiscvTrapKernel.trap_ecall_umode_resumes_and_isolates_counter` and
    `Proofs.CapabilityVault.mint_then_single_bit_corrupt_traps`:
    After `mint_root_cap` creates an active capability in `cap_slot`, flipping ANY single bit
    `1 <<< bit_k` (`bit_k < 64`) in ANY of the 4 words (`0..3`) of `cap_slot` causes
    `dispatch_verified_syscall_ipc` under U-mode `ecall` to deterministically abort with
    `STATUS_CORRUPT_FAULT` (`0xDEAD`) before `ipc_send_sync` can execute, leaving all IPC
    endpoints, TCBs, and endpoint capabilities completely untouched. -/
theorem dispatch_syscall_seu_corrupt_cap_traps_before_ipc
    (mem0 mem_minted : MemState)
    (epc caller_tid cap_slot base size perms req_addr req_perms send_cslot payload word_off bit_k : Word)
    (hSlot : ValidSlot cap_slot = true)
    (hMint : mint_root_cap mem0 cap_slot base size perms = some ((), mem_minted))
    (hOff : word_off = 0#64 ∨ word_off = 1#64 ∨ word_off = 2#64 ∨ word_off = 3#64)
    (hBit : bit_k < (64#64)) :
    let target_idx := (cap_slot * CAP_STRIDE) + word_off
    let mem_fault := mem_minted.set_cap_table target_idx (mem_minted.cap_table target_idx ^^^ ((1#64) <<< bit_k))
    ∃ mem_trapped : MemState,
      dispatch_verified_syscall_ipc (pureBootExtEnv SCAUSE_ECALL_UMODE epc) mem_fault
        caller_tid cap_slot req_addr req_perms send_cslot payload =
          some (STATUS_CORRUPT_FAULT, mem_trapped) ∧
      mem_trapped.kernel_counters (0#64) = mem_minted.kernel_counters (0#64) + (1#64) ∧
      mem_trapped.tcb_table = mem_minted.tcb_table ∧
      mem_trapped.endpoints = mem_minted.endpoints ∧
      mem_trapped.ep_caps = mem_minted.ep_caps ∧
      mem_trapped.frame_bitmap = mem_minted.frame_bitmap ∧
      mem_trapped.AsidTable_mem = mem_minted.AsidTable_mem := by
  intro target_idx mem_fault
  have hMintSub :=
    unlift_cap_vault mem0 mem_minted () _ (by rwa [mint_root_cap_lifts] at hMint)
  have hSeuSub :=
    Proofs.CapabilityVault.mint_then_single_bit_corrupt_traps
      mem0.toCapabilityVault mem_minted.toCapabilityVault
      cap_slot base size perms req_addr (8#64) req_perms word_off bit_k
      hSlot hMintSub hOff hBit
  dsimp only at hSeuSub
  rcases Proofs.RiscvTrapKernel.trap_ecall_umode_resumes_and_isolates_counter
      mem_fault.toRiscvTrapKernel epc (1#64) payload with
    ⟨tk1, hTrapEcall, hCnt0, _⟩
  let mem_after_trap := mem_fault.withRiscvTrapKernel tk1
  have hToCvEq :
      mem_after_trap.toCapabilityVault =
        mem_minted.toCapabilityVault.set_cap_table target_idx
          (mem_minted.toCapabilityVault.cap_table target_idx ^^^ ((1#64) <<< bit_k)) := rfl
  refine ⟨mem_after_trap, ?_, hCnt0, rfl, rfl, rfl, rfl, rfl⟩
  dsimp only [dispatch_verified_syscall_ipc]
  rw [kernel_trap_handler_lifts, hTrapEcall]
  dsimp only [Option.map]
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  change (match check_cap_access mem_after_trap cap_slot req_addr (8#64) req_perms with
    | none => none | some (__res_1, mem) => _) = _
  rw [check_cap_access_lifts, hToCvEq, hSeuSub]
  rfl

/-- Theorem 4 — End-to-End Compositional Syscall + Capability Check + Badged IPC Rendezvous:
    Composes `Proofs.CapabilityVault.mint_then_check_access_ok`,
    `Proofs.RiscvTrapKernel.trap_ecall_umode_resumes_and_isolates_counter`, and
    `Proofs.MicrokernelIpc.ipc_synchronous_rendezvous_delivers_payload_and_badge`:
    Starting from `mem0`, minting sender's memory capability in `cap_slot`, spawning distinct
    receiver & sender threads, establishing a badged IPC channel via `establish_badged_ipc_channel`,
    blocking receiver via `ipc_wait_recv`, and invoking `dispatch_verified_syscall_ipc` under
    U-mode `ecall` succeeds with `IPC_OK`, delivering `payload` and unforgeable `badge` to
    `recv_tid`, waking `recv_tid` to `THREAD_READY`, incrementing `kernel_counters[0]` by `1`,
    and preserving `frame_bitmap`, `cap_table`, and `AsidTable_mem` invariant across the IPC flow! -/
theorem end_to_end_verified_syscall_ipc_rendezvous
    (mem0 : MemState)
    (epc ep recv_tid send_tid recv_dom send_dom recv_cslot send_cslot
     cap_slot cap_base cap_size cap_perms req_addr req_perms badge payload : Word)
    (hEp : ValidEp ep = true)
    (hRecvTid : ValidTid recv_tid = true)
    (hSendTid : ValidTid send_tid = true)
    (hDistinctTid : (recv_tid != send_tid) = true)
    (hRecvCSlot : ValidCapSlot recv_cslot = true)
    (hSendCSlot : ValidCapSlot send_cslot = true)
    (hDistinctCSlot : (recv_cslot != send_cslot) = true)
    (hBadge : ValidBadge32 badge = true)
    (hCapSlot : ValidSlot cap_slot = true)
    (hCapPerms : ValidPerms cap_perms = true)
    (hSubPerms : ((cap_perms &&& req_perms) == req_perms) = true)
    (hGeBase : cap_base <= req_addr)
    (hOffLe : (req_addr - cap_base) <= cap_size)
    (hLenLe : (8#64) <= (cap_size - (req_addr - cap_base))) :
    ∃ mem_cap mem_t1 mem_t2 mem_ch mem_wait mem_final,
      mint_root_cap mem0 cap_slot cap_base cap_size cap_perms = some ((), mem_cap) ∧
      spawn_thread mem_cap recv_tid recv_dom = some ((), mem_t1) ∧
      spawn_thread mem_t1 send_tid send_dom = some ((), mem_t2) ∧
      establish_badged_ipc_channel mem_t2 ep recv_tid send_tid recv_cslot send_cslot badge =
        some ((), mem_ch) ∧
      ipc_wait_recv mem_ch recv_tid recv_cslot = some (IPC_OK, mem_wait) ∧
      dispatch_verified_syscall_ipc (pureBootExtEnv SCAUSE_ECALL_UMODE epc) mem_wait
        send_tid cap_slot req_addr req_perms send_cslot payload =
          some (IPC_OK, mem_final) ∧
      read_thread_msg mem_final recv_tid = some (payload, mem_final) ∧
      read_thread_badge mem_final recv_tid = some (badge, mem_final) ∧
      read_thread_state mem_final recv_tid = some (THREAD_READY, mem_final) ∧
      mem_final.kernel_counters (0#64) = mem0.kernel_counters (0#64) + (1#64) ∧
      mem_final.frame_bitmap = mem0.frame_bitmap ∧
      mem_final.cap_table = mem_cap.cap_table ∧
      mem_final.AsidTable_mem = mem0.AsidTable_mem := by
  -- 1. CapabilityVault theorem
  rcases Proofs.CapabilityVault.mint_then_check_access_ok
      mem0.toCapabilityVault cap_slot cap_base cap_size cap_perms req_addr (8#64) req_perms
      hCapSlot hCapPerms hSubPerms hGeBase hOffLe hLenLe with
    ⟨cv1, hMintCv, hCheckCv⟩
  -- 2. MicrokernelIpc synchronous rendezvous theorem
  rcases Proofs.MicrokernelIpc.ipc_synchronous_rendezvous_delivers_payload_and_badge
      mem0.toMicrokernelIpc ep recv_tid send_tid recv_dom send_dom recv_cslot send_cslot badge payload
      hEp hRecvTid hSendTid hDistinctTid hRecvCSlot hSendCSlot hDistinctCSlot hBadge with
    ⟨ipc_ep, ipc_t1, ipc_t2, ipc_c1, ipc_c2, ipc_wait, ipc_final,
     hInitEp, hSpRecv, hSpSend, hMintRecv, hMintSend, hWaitIpc, hSendIpc,
     hReadMsg, hReadBadge, hReadSt⟩
  rcases spawn_two_commutes_with_init_endpoint
      mem0.toMicrokernelIpc ipc_ep ipc_t1 ipc_t2 ep recv_tid recv_dom send_tid send_dom
      hInitEp hSpRecv hSpSend with
    ⟨s_t1, s_t2, hSpRecv0, hSpSend0, hInitAfterSpawn⟩

  -- 3. RiscvTrapKernel U-mode `ecall` theorem
  let mem_cap := mem0.withCapabilityVault cv1
  let mem_t1 := mem_cap.withMicrokernelIpc s_t1
  let mem_t2 := mem_t1.withMicrokernelIpc s_t2
  let mem_ch := mem_t2.withMicrokernelIpc ipc_c2
  let mem_wait := mem_ch.withMicrokernelIpc ipc_wait

  rcases Proofs.RiscvTrapKernel.trap_ecall_umode_resumes_and_isolates_counter
      mem_wait.toRiscvTrapKernel epc (1#64) payload with
    ⟨tk1, hTrapEcall, hCnt0, _⟩
  let mem_trap := mem_wait.withRiscvTrapKernel tk1
  let mem_final := mem_trap.withMicrokernelIpc ipc_final

  have hToIpcFinal : mem_final.toMicrokernelIpc = ipc_final := by cases ipc_final; rfl

  refine ⟨mem_cap, mem_t1, mem_t2, mem_ch, mem_wait, mem_final,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hCnt0, rfl, rfl, rfl⟩
  · rw [mint_root_cap_lifts, hMintCv]; rfl
  · rw [spawn_thread_lifts]
    have hCapIpc : mem_cap.toMicrokernelIpc = mem0.toMicrokernelIpc := rfl
    rw [hCapIpc, hSpRecv0]; rfl
  · have hM1Ipc : mem_t1.toMicrokernelIpc = s_t1 := by cases s_t1; rfl
    rw [spawn_thread_lifts, hM1Ipc, hSpSend0]; rfl
  · dsimp only [establish_badged_ipc_channel]
    have hM2Ipc : mem_t2.toMicrokernelIpc = s_t2 := by cases s_t2; rfl
    rw [init_endpoint_lifts, hM2Ipc, hInitAfterSpawn]
    dsimp only [Option.map]
    let m_ep := mem_t2.withMicrokernelIpc ipc_t2
    have hMEpIpc : m_ep.toMicrokernelIpc = ipc_t2 := by cases ipc_t2; rfl
    change (match mint_ep_cap m_ep recv_cslot recv_tid ep RIGHT_RECV (0#64) with
      | none => none | some ((), mem) => _) = _
    rw [mint_ep_cap_lifts, hMEpIpc, hMintRecv]
    dsimp only [Option.map]
    let m_c1 := m_ep.withMicrokernelIpc ipc_c1
    have hMC1Ipc : m_c1.toMicrokernelIpc = ipc_c1 := by cases ipc_c1; rfl
    change (match mint_ep_cap m_c1 send_cslot send_tid ep RIGHT_SEND badge with
      | none => none | some ((), mem) => _) = _
    rw [mint_ep_cap_lifts, hMC1Ipc, hMintSend]
    rfl
  · have hMChIpc : mem_ch.toMicrokernelIpc = ipc_c2 := by cases ipc_c2; rfl
    rw [ipc_wait_recv_lifts, hMChIpc, hWaitIpc]; rfl
  · dsimp only [dispatch_verified_syscall_ipc]
    rw [kernel_trap_handler_lifts, hTrapEcall]
    dsimp only [Option.map]
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    change (match check_cap_access mem_trap cap_slot req_addr (8#64) req_perms with
      | none => none | some (__res_1, mem) => _) = _
    have hTrapCv : mem_trap.toCapabilityVault = cv1 := by cases cv1; rfl
    have hTrapWithCv : mem_trap.withCapabilityVault cv1 = mem_trap := rfl
    rw [check_cap_access_lifts, hTrapCv, hCheckCv]
    dsimp only [Option.map]
    rw [hTrapWithCv]
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    have hTrapIpc : mem_trap.toMicrokernelIpc = ipc_wait := by cases ipc_wait; rfl
    rw [ipc_send_sync_lifts, hTrapIpc, hSendIpc]
    rfl
  · rw [read_thread_msg_lifts, hToIpcFinal, hReadMsg]; rfl
  · rw [read_thread_badge_lifts, hToIpcFinal, hReadBadge]; rfl
  · rw [read_thread_state_lifts, hToIpcFinal, hReadSt]; rfl

end Proofs.MicrokernelBoot
