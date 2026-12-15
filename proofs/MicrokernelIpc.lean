/- Authored Radiation SEU Tag-Integrity, TCB/Endpoint Spatial Isolation, Capability
   Non-Escalation, and End-to-End Synchronous Rendezvous Theorems for
   `examples/microkernel_ipc.zs` over `Gen.MicrokernelIpc.MemState`.
   Checked in under `proofs/`; routine `must` and UB obligations are auto-discharged
   in `build/lean/Gate/MicrokernelIpcGate.lean` via `zs_discharge_or`. -/

import Std.Tactic.BVDecide
import Gen.MicrokernelIpc

namespace Proofs.MicrokernelIpc
open Gen.MicrokernelIpc

/- =========================================================================
   1. Universal 64-Bit SEU 1-Bit Corruption Detection (`compute_ipc_tag`)
   ========================================================================= -/

/-- Radiation Single-Event Upset (SEU) Detection on Word 0:
    Flipping any single bit `bit < 64` in `w0` strictly alters `compute_ipc_tag w0 w1 w2`
    (100% 1-bit fault detection across all $2^{192}$ triple-word states). -/
theorem ipc_tag_detects_1bit_flip_w0 (w0 w1 w2 bit : Word)
    (hBit : bit < (64#64)) :
    compute_ipc_tag (w0 ^^^ ((1#64) <<< bit)) w1 w2 ≠ compute_ipc_tag w0 w1 w2 := by
  dsimp only [compute_ipc_tag]
  bv_decide

/-- Radiation Single-Event Upset (SEU) Detection on Word 1:
    Flipping any single bit `bit < 64` in `w1` strictly alters `compute_ipc_tag w0 w1 w2`. -/
theorem ipc_tag_detects_1bit_flip_w1 (w0 w1 w2 bit : Word)
    (hBit : bit < (64#64)) :
    compute_ipc_tag w0 (w1 ^^^ ((1#64) <<< bit)) w2 ≠ compute_ipc_tag w0 w1 w2 := by
  dsimp only [compute_ipc_tag]
  bv_decide

/-- Radiation Single-Event Upset (SEU) Detection on Word 2:
    Flipping any single bit `bit < 64` in `w2` strictly alters `compute_ipc_tag w0 w1 w2`. -/
theorem ipc_tag_detects_1bit_flip_w2 (w0 w1 w2 bit : Word)
    (hBit : bit < (64#64)) :
    compute_ipc_tag w0 w1 (w2 ^^^ ((1#64) <<< bit)) ≠ compute_ipc_tag w0 w1 w2 := by
  dsimp only [compute_ipc_tag]
  bv_decide

/- =========================================================================
   2. TCB & Endpoint Spatial Isolation Theorems
   ========================================================================= -/

private theorem valid_tid_stride_bounds (tid : Word) (hTid : ValidTid tid = true) :
    (tid * TCB_STRIDE) < (0x20#64) ∧
    ((tid * TCB_STRIDE) + (2#64)) < (0x20#64) ∧
    ((tid * TCB_STRIDE) + (3#64)) < (0x20#64) ∧
    ¬ (MAX_THREADS <= tid) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> bv_decide

private theorem distinct_tid_cells_disjoint (tid other off : Word)
    (hTid : ValidTid tid = true)
    (hOther : ValidTid other = true)
    (hNe : (other != tid) = true)
    (hOff : off < (4#64)) :
    let bT := tid * TCB_STRIDE
    let cellO := (other * TCB_STRIDE) + off
    cellO ≠ bT ∧
    cellO ≠ (bT + (1#64)) ∧
    cellO ≠ (bT + (2#64)) ∧
    cellO ≠ (bT + (3#64)) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩ <;> bv_decide

private theorem valid_ep_stride_bounds (ep : Word) (hEp : ValidEp ep = true) :
    ((ep * EP_STRIDE) + (3#64)) < (0x10#64) ∧
    ¬ (MAX_ENDPOINTS <= ep) := by
  constructor <;> bv_decide

private theorem distinct_ep_cells_disjoint (ep other off : Word)
    (hEp : ValidEp ep = true)
    (hOther : ValidEp other = true)
    (hNe : (other != ep) = true)
    (hOff : off < (4#64)) :
    let bE := ep * EP_STRIDE
    let cellO := (other * EP_STRIDE) + off
    cellO ≠ bE ∧
    cellO ≠ (bE + (1#64)) ∧
    cellO ≠ (bE + (2#64)) ∧
    cellO ≠ (bE + (3#64)) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩ <;> bv_decide

private theorem valid_cap_stride_bounds (slot : Word) (hSlot : ValidCapSlot slot = true) :
    ((slot * CAP_STRIDE) + (3#64)) < (0x40#64) := by
  bv_decide

private theorem distinct_cap_cells_disjoint (slot other off : Word)
    (hSlot : ValidCapSlot slot = true)
    (hOther : ValidCapSlot other = true)
    (hNe : (other != slot) = true)
    (hOff : off < (4#64)) :
    let bS := slot * CAP_STRIDE
    let cellO := (other * CAP_STRIDE) + off
    cellO ≠ bS ∧
    cellO ≠ (bS + (1#64)) ∧
    cellO ≠ (bS + (2#64)) ∧
    cellO ≠ (bS + (3#64)) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩ <;> bv_decide

private theorem stride4_offsets_distinct (base : Word) :
    (base + (1#64)) ≠ base ∧
    (base + (2#64)) ≠ base ∧
    (base + (2#64)) ≠ (base + (1#64)) ∧
    (base + (3#64)) ≠ base ∧
    (base + (3#64)) ≠ (base + (1#64)) ∧
    (base + (3#64)) ≠ (base + (2#64)) ∧
    base ≠ (base + (1#64)) ∧
    base ≠ (base + (2#64)) ∧
    base ≠ (base + (3#64)) ∧
    (base + (1#64)) ≠ (base + (2#64)) ∧
    (base + (1#64)) ≠ (base + (3#64)) ∧
    (base + (2#64)) ≠ (base + (3#64)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> bv_decide

/-- TCB Spatial Non-Interference across `spawn_thread`:
    Spawning `tid` initializes `tid` to `THREAD_READY` with cleared message/badge registers,
    leaves `endpoints` and `ep_caps` strictly untouched, and preserves every TCB word of
    every distinct thread `other != tid`. -/
theorem spawn_thread_tcb_non_interference
    (mem : Gen.MicrokernelIpc.MemState) (tid domain : Word)
    (hTid : ValidTid tid = true) :
    ∃ mem' : Gen.MicrokernelIpc.MemState,
      spawn_thread mem tid domain = some ((), mem') ∧
      read_thread_state mem' tid = some (THREAD_READY, mem') ∧
      read_thread_msg mem' tid = some (0#64, mem') ∧
      read_thread_badge mem' tid = some (0#64, mem') ∧
      mem'.endpoints = mem.endpoints ∧
      mem'.ep_caps = mem.ep_caps ∧
      (∀ (other off : Word),
        ValidTid other = true →
        (other != tid) = true →
        off < (4#64) →
        mem'.tcb_table ((other * TCB_STRIDE) + off) =
          mem.tcb_table ((other * TCB_STRIDE) + off)) := by
  rcases valid_tid_stride_bounds tid hTid with ⟨hB0, hB2, hB3, _⟩
  rcases stride4_offsets_distinct (tid * TCB_STRIDE) with
    ⟨_, _, _, _, _, _, h01, h02, h03, _, _, h23⟩
  dsimp only [spawn_thread]
  simp only [hB3, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  refine ⟨_, rfl, ?_, ?_, ?_, rfl, rfl, ?_⟩
  · simp [read_thread_state, hB0, MemState.set_tcb_table, h01, h02, h03]
  · simp [read_thread_msg, hB2, MemState.set_tcb_table, h23]
  · simp [read_thread_badge, hB3, MemState.set_tcb_table]
  · intro other off hOther hNe hOff
    rcases distinct_tid_cells_disjoint tid other off hTid hOther hNe hOff with
      ⟨hD0, hD1, hD2, hD3⟩
    simp [MemState.set_tcb_table, hD0, hD1, hD2, hD3]

/-- Endpoint Spatial Non-Interference across `init_endpoint`:
    Initializing `ep` sets `waiter = NO_THREAD` with a valid SEU integrity tag, leaves
    `tcb_table` and `ep_caps` strictly untouched, and preserves every word of every
    distinct endpoint `other != ep`. -/
theorem init_endpoint_non_interference
    (mem : Gen.MicrokernelIpc.MemState) (ep : Word)
    (hEp : ValidEp ep = true) :
    ∃ mem' : Gen.MicrokernelIpc.MemState,
      init_endpoint mem ep = some ((), mem') ∧
      mem'.tcb_table = mem.tcb_table ∧
      mem'.ep_caps = mem.ep_caps ∧
      (∀ (other off : Word),
        ValidEp other = true →
        (other != ep) = true →
        off < (4#64) →
        mem'.endpoints ((other * EP_STRIDE) + off) =
          mem.endpoints ((other * EP_STRIDE) + off)) := by
  rcases valid_ep_stride_bounds ep hEp with ⟨hB3, _⟩
  dsimp only [init_endpoint]
  simp only [hB3, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  refine ⟨_, rfl, rfl, rfl, ?_⟩
  intro other off hOther hNe hOff
  rcases distinct_ep_cells_disjoint ep other off hEp hOther hNe hOff with
    ⟨hD0, hD1, hD2, hD3⟩
  simp [MemState.set_endpoints, hD0, hD1, hD2, hD3]

/- =========================================================================
   3. Capability Tag Fail-Closed, Non-Escalation & Badge Non-Forgery
   ========================================================================= -/

/-- Corrupted-Capability Fail-Closed Theorem:
    If a parent capability slot fails SEU tag verification, `derive_ep_cap` returns
    `IPC_ERR_CORRUPT` immediately without modifying any kernel table. -/
theorem derive_ep_cap_corrupt_traps_unchanged
    (mem : Gen.MicrokernelIpc.MemState)
    (parent_slot child_slot new_owner rights_mask new_badge : Word)
    (hParent : ValidCapSlot parent_slot = true)
    (hChild : ValidCapSlot child_slot = true)
    (hCorrupt :
      (mem.ep_caps ((parent_slot * CAP_STRIDE) + (3#64)) !=
        compute_ipc_tag
          (mem.ep_caps (parent_slot * CAP_STRIDE))
          (mem.ep_caps ((parent_slot * CAP_STRIDE) + (1#64)))
          (mem.ep_caps ((parent_slot * CAP_STRIDE) + (2#64)))) = true) :
    derive_ep_cap mem parent_slot child_slot new_owner rights_mask new_badge =
      some (IPC_ERR_CORRUPT, mem) := by
  have hPB := valid_cap_stride_bounds parent_slot hParent
  have hCB := valid_cap_stride_bounds child_slot hChild
  simp [derive_ep_cap, hPB, hCB, hCorrupt]

private theorem cap_attenuate_rights_sub (p_packed mask : Word) :
    let p_rights := p_packed &&& (3#64)
    let c_rights := p_rights &&& mask
    ((c_rights &&& (~~~p_rights)) == (0#64)) = true := by
  dsimp only
  bv_decide

/-- Capability Derivation Non-Escalation, Badge Non-Forgery & Slot Isolation Theorem:
    Whenever `derive_ep_cap` returns `IPC_OK`:
    1. Child rights `mem'.ep_caps (c_idx + 2) & 3` are a subset of parent rights (no escalation).
    2. If the parent capability already carried a non-zero badge (`p_badge != 0`), the derived
       capability's badge is locked to `p_badge` (a holder of a badged capability can NEVER
       forge or re-badge a child capability!).
    3. `tcb_table`, `endpoints`, and all capability slots `other != child_slot` are untouched. -/
theorem derive_ep_cap_preserves_parent_badge_and_isolates_slots
    (mem mem' : Gen.MicrokernelIpc.MemState)
    (parent_slot child_slot new_owner rights_mask new_badge : Word)
    (hParent : ValidCapSlot parent_slot = true)
    (hChild : ValidCapSlot child_slot = true)
    (hParentPackedValid :
      ((mem.ep_caps ((parent_slot * CAP_STRIDE) + (2#64)) >>> (0x30#64)) == (0#64)) = true)
    (hOk : derive_ep_cap mem parent_slot child_slot new_owner rights_mask new_badge =
      some (IPC_OK, mem')) :
    let p_packed := mem.ep_caps ((parent_slot * CAP_STRIDE) + (2#64))
    let c_packed := mem'.ep_caps ((child_slot * CAP_STRIDE) + (2#64))
    (((c_packed &&& (3#64)) &&& (~~~(p_packed &&& (3#64)))) == (0#64)) = true ∧
    (((p_packed >>> (0x10#64)) != (0#64)) = true →
      (c_packed >>> (0x10#64)) = (p_packed >>> (0x10#64))) ∧
    mem'.tcb_table = mem.tcb_table ∧
    mem'.endpoints = mem.endpoints ∧
    (∀ (other off : Word),
      ValidCapSlot other = true →
      (other != child_slot) = true →
      off < (4#64) →
      mem'.ep_caps ((other * CAP_STRIDE) + off) =
        mem.ep_caps ((other * CAP_STRIDE) + off)) := by
  dsimp only
  have hPB := valid_cap_stride_bounds parent_slot hParent
  have hCB := valid_cap_stride_bounds child_slot hChild
  have hSub := cap_attenuate_rights_sub (mem.ep_caps ((parent_slot * CAP_STRIDE) + (2#64))) rights_mask
  rcases stride4_offsets_distinct (child_slot * CAP_STRIDE) with
    ⟨_, _, _, _, _, _, _, _, _, _, _, h23⟩
  have h23Beq : (((child_slot * CAP_STRIDE) + (2#64)) == ((child_slot * CAP_STRIDE) + (3#64))) = false :=
    beq_eq_false_iff_ne.mpr h23
  dsimp only [derive_ep_cap] at hOk
  simp only [hPB, hCB, hSub, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hOk
  cases hTag :
      (mem.ep_caps ((parent_slot * CAP_STRIDE) + (3#64)) !=
        compute_ipc_tag
          (mem.ep_caps (parent_slot * CAP_STRIDE))
          (mem.ep_caps ((parent_slot * CAP_STRIDE) + (1#64)))
          (mem.ep_caps ((parent_slot * CAP_STRIDE) + (2#64))))
  · simp only [hTag, Bool.false_eq_true, ↓reduceIte] at hOk
    cases hInact :
        ((mem.ep_caps ((parent_slot * CAP_STRIDE) + (2#64)) &&& CAP_ACTIVE) == (0#64))
    · simp only [hInact, Bool.false_eq_true, ↓reduceIte] at hOk
      cases hZeroR :
          (((mem.ep_caps ((parent_slot * CAP_STRIDE) + (2#64)) &&& (3#64)) &&& rights_mask) == (0#64))
      · simp only [hZeroR, Bool.false_eq_true, ↓reduceIte] at hOk
        cases hPBadgeZero :
            ((mem.ep_caps ((parent_slot * CAP_STRIDE) + (2#64)) >>> (0x10#64)) == (0#64))
        · simp only [hPBadgeZero, Bool.false_eq_true, ↓reduceIte] at hOk
          injection hOk with hPair
          have hMemEq := congrArg Prod.snd hPair
          subst hMemEq
          refine ⟨?_, ?_, rfl, rfl, ?_⟩
          · simp only [MemState.set_ep_caps, h23Beq, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
            generalize mem.ep_caps ((parent_slot * CAP_STRIDE) + (2#64)) = pW
            bv_decide
          · intro _
            simp only [MemState.set_ep_caps, h23Beq, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
            generalize mem.ep_caps ((parent_slot * CAP_STRIDE) + (2#64)) = pW at hParentPackedValid ⊢
            bv_decide
          · intro other off hOther hNe hOff
            rcases distinct_cap_cells_disjoint child_slot other off hChild hOther hNe hOff with
              ⟨hD0, hD1, hD2, hD3⟩
            simp [MemState.set_ep_caps, hD0, hD1, hD2, hD3]
        · simp only [hPBadgeZero, ↓reduceIte] at hOk
          injection hOk with hPair
          have hMemEq := congrArg Prod.snd hPair
          subst hMemEq
          refine ⟨?_, ?_, rfl, rfl, ?_⟩
          · simp only [MemState.set_ep_caps, h23Beq, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
            generalize mem.ep_caps ((parent_slot * CAP_STRIDE) + (2#64)) = pW
            bv_decide
          · intro hNz
            have hFalse : False := by
              generalize mem.ep_caps ((parent_slot * CAP_STRIDE) + (2#64)) = pW at hPBadgeZero hNz
              bv_decide
            exact False.elim hFalse
          · intro other off hOther hNe hOff
            rcases distinct_cap_cells_disjoint child_slot other off hChild hOther hNe hOff with
              ⟨hD0, hD1, hD2, hD3⟩
            simp [MemState.set_ep_caps, hD0, hD1, hD2, hD3]
      · simp [hZeroR, IPC_ERR_DENIED, IPC_OK] at hOk
    · simp [hInact, IPC_ERR_DENIED, IPC_OK] at hOk
  · simp [hTag, IPC_ERR_CORRUPT, IPC_OK] at hOk

/- =========================================================================
   4. IPC Authorization Denial & End-to-End Synchronous Rendezvous
   ========================================================================= -/

/-- Unauthorized-Send Denial & Zero-Side-Effect Theorem:
    If `caller_tid` invokes `ipc_send_sync` on a valid active capability owned by a different
    thread (`owner != caller_tid`), the kernel denies the send (`IPC_ERR_DENIED`) with zero
    state mutation across all TCBs, endpoints, and capability slots. -/
theorem ipc_send_sync_wrong_owner_denied_unchanged
    (mem : Gen.MicrokernelIpc.MemState) (caller_tid cslot payload : Word)
    (hSlot : ValidCapSlot cslot = true)
    (hTagOk :
      (mem.ep_caps ((cslot * CAP_STRIDE) + (3#64)) !=
        compute_ipc_tag
          (mem.ep_caps (cslot * CAP_STRIDE))
          (mem.ep_caps ((cslot * CAP_STRIDE) + (1#64)))
          (mem.ep_caps ((cslot * CAP_STRIDE) + (2#64)))) = false)
    (hActive :
      ((mem.ep_caps ((cslot * CAP_STRIDE) + (2#64)) &&& CAP_ACTIVE) == (0#64)) = false)
    (hNotOwner :
      (mem.ep_caps (cslot * CAP_STRIDE) != caller_tid) = true) :
    ipc_send_sync mem caller_tid cslot payload = some (IPC_ERR_DENIED, mem) := by
  have hCB := valid_cap_stride_bounds cslot hSlot
  simp [ipc_send_sync, hCB, hTagOk, hActive, hNotOwner]

/-- End-to-End Synchronous IPC Rendezvous Functional Correctness & Badge Delivery Theorem:
    Starting from any `mem0`, initializing endpoint `ep`, spawning distinct receiver and sender
    threads (`recv_tid != send_tid`), minting a `RIGHT_RECV` capability in `recv_slot` and a
    badged `RIGHT_SEND` capability (`badge`) in `send_slot` (`recv_slot != send_slot`),
    and executing `ipc_wait_recv` followed by `ipc_send_sync(..., payload)` transitions the
    microkernel deterministically to `mem_final` with `IPC_OK`, delivering `payload` and
    `badge` into `recv_tid`'s TCB and waking `recv_tid` back to `THREAD_READY`. -/
theorem ipc_synchronous_rendezvous_delivers_payload_and_badge
    (mem0 : Gen.MicrokernelIpc.MemState)
    (ep recv_tid send_tid recv_dom send_dom recv_slot send_slot badge payload : Word)
    (hEp : ValidEp ep = true)
    (hRecvTid : ValidTid recv_tid = true)
    (hSendTid : ValidTid send_tid = true)
    (hDistinctTid : (recv_tid != send_tid) = true)
    (hRecvSlot : ValidCapSlot recv_slot = true)
    (hSendSlot : ValidCapSlot send_slot = true)
    (hDistinctSlot : (recv_slot != send_slot) = true)
    (hBadge : ValidBadge32 badge = true) :
    ∃ mem1 mem2 mem3 mem4 mem5 mem6 mem_final,
      init_endpoint mem0 ep = some ((), mem1) ∧
      spawn_thread mem1 recv_tid recv_dom = some ((), mem2) ∧
      spawn_thread mem2 send_tid send_dom = some ((), mem3) ∧
      mint_ep_cap mem3 recv_slot recv_tid ep RIGHT_RECV (0#64) = some ((), mem4) ∧
      mint_ep_cap mem4 send_slot send_tid ep RIGHT_SEND badge = some ((), mem5) ∧
      ipc_wait_recv mem5 recv_tid recv_slot = some (IPC_OK, mem6) ∧
      ipc_send_sync mem6 send_tid send_slot payload = some (IPC_OK, mem_final) ∧
      read_thread_msg mem_final recv_tid = some (payload, mem_final) ∧
      read_thread_badge mem_final recv_tid = some (badge, mem_final) ∧
      read_thread_state mem_final recv_tid = some (THREAD_READY, mem_final) := by
  rcases valid_ep_stride_bounds ep hEp with ⟨hEpB, hEpNotGe⟩
  rcases valid_tid_stride_bounds recv_tid hRecvTid with ⟨hRB0, hRB2, hRB3, hRecvNotGe⟩
  rcases valid_tid_stride_bounds send_tid hSendTid with ⟨_, _, hSB3, _⟩
  have hRSB := valid_cap_stride_bounds recv_slot hRecvSlot
  have hSSB := valid_cap_stride_bounds send_slot hSendSlot
  rcases stride4_offsets_distinct (ep * EP_STRIDE) with
    ⟨hEp10, hEp20, hEp21, hEp30, hEp31, hEp32, hEp01, hEp02, hEp03, hEp12, hEp13, hEp23⟩
  rcases stride4_offsets_distinct (recv_tid * TCB_STRIDE) with
    ⟨hR10, hR20, hR21, hR30, hR31, hR32, hR01, hR02, hR03, hR12, hR13, hR23⟩
  rcases stride4_offsets_distinct (recv_slot * CAP_STRIDE) with
    ⟨_, _, _, _, _, _, hRC01, hRC02, hRC03, hRC12, hRC13, hRC23⟩
  rcases stride4_offsets_distinct (send_slot * CAP_STRIDE) with
    ⟨_, _, _, _, _, _, hSC01, hSC02, hSC03, hSC12, hSC13, hSC23⟩
  rcases distinct_tid_cells_disjoint send_tid recv_tid (0#64) hSendTid hRecvTid hDistinctTid (by decide) with
    ⟨hTDisj0, hTDisj1, hTDisj2, hTDisj3⟩
  have hTDisj0' : (recv_tid * TCB_STRIDE) ≠ (send_tid * TCB_STRIDE) := by simpa using hTDisj0
  have hTDisj1' : (recv_tid * TCB_STRIDE) ≠ ((send_tid * TCB_STRIDE) + (1#64)) := by simpa using hTDisj1
  have hTDisj2' : (recv_tid * TCB_STRIDE) ≠ ((send_tid * TCB_STRIDE) + (2#64)) := by simpa using hTDisj2
  have hTDisj3' : (recv_tid * TCB_STRIDE) ≠ ((send_tid * TCB_STRIDE) + (3#64)) := by simpa using hTDisj3
  rcases distinct_cap_cells_disjoint send_slot recv_slot (0#64) hSendSlot hRecvSlot hDistinctSlot (by decide) with
    ⟨hC00, hC01, hC02, hC03⟩
  rcases distinct_cap_cells_disjoint send_slot recv_slot (1#64) hSendSlot hRecvSlot hDistinctSlot (by decide) with
    ⟨hC10, hC11, hC12, hC13⟩
  rcases distinct_cap_cells_disjoint send_slot recv_slot (2#64) hSendSlot hRecvSlot hDistinctSlot (by decide) with
    ⟨hC20, hC21, hC22, hC23⟩
  rcases distinct_cap_cells_disjoint send_slot recv_slot (3#64) hSendSlot hRecvSlot hDistinctSlot (by decide) with
    ⟨hC30, hC31, hC32, hC33⟩
  have hR0Eq : ((recv_slot * CAP_STRIDE) + (0#64)) = (recv_slot * CAP_STRIDE) := by bv_decide
  rw [hR0Eq] at hC00 hC01 hC02 hC03
  have hRecvNotNo : recv_tid ≠ NO_THREAD := by
    revert hRecvTid; bv_decide
  have hRecvNotSendEq : recv_tid ≠ send_tid := by
    revert hDistinctTid; bv_decide
  have hSendBadgeUnpack :
      (((badge <<< 16 ||| CAP_ACTIVE ||| RIGHT_SEND) >>> 16)) = badge := by
    revert hBadge; bv_decide
  have hRecvPackedActive :
      ((CAP_ACTIVE ||| RIGHT_RECV) &&& CAP_ACTIVE) ≠ (0#64) := by
    decide
  have hRecvPackedRight :
      ((CAP_ACTIVE ||| RIGHT_RECV) &&& RIGHT_RECV) ≠ (0#64) := by
    decide
  have hSendPackedActive :
      ((badge <<< 16 ||| CAP_ACTIVE ||| RIGHT_SEND) &&& CAP_ACTIVE) ≠ (0#64) := by
    bv_decide
  have hSendPackedRight :
      ((badge <<< 16 ||| CAP_ACTIVE ||| RIGHT_SEND) &&& RIGHT_SEND) ≠ (0#64) := by
    bv_decide
  dsimp only [init_endpoint, spawn_thread, mint_ep_cap]
  simp only [hEpB, hRB3, hSB3, hRSB, hSSB,
    decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  refine ⟨_, _, _, _, _, ?m6, ?mFinal, rfl, rfl, rfl, rfl, rfl, ?hWait, ?hSend, ?hMsg, ?hBadge, ?hSt⟩
  case hWait =>
    set_option linter.unusedSimpArgs false in
    simp [ipc_wait_recv, write_word_at, hRSB, hEpB, hRB0,
      hC00, hC01, hC02, hC03, hC10, hC11, hC12, hC13,
      hC20, hC21, hC22, hC23, hC30, hC31, hC32, hC33,
      hRC01, hRC02, hRC03, hRC12, hRC13, hRC23,
      hEp10, hEp20, hEp21, hEp30, hEp31, hEp32,
      hEp01, hEp02, hEp03, hEp12, hEp13, hEp23,
      hTDisj0', hTDisj1', hTDisj2', hTDisj3', hR01, hR02, hR03,
      hRecvPackedActive, hRecvPackedRight, hEpNotGe]
    rfl
  case hSend =>
    set_option linter.unusedSimpArgs false in
    simp [ipc_send_sync, write_word_at, hSSB, hEpB, hRB3,
      hSC01, hSC02, hSC03, hSC12, hSC13, hSC23,
      hEp10, hEp20, hEp21, hEp30, hEp31, hEp32,
      hEp01, hEp02, hEp03, hEp12, hEp13, hEp23,
      hSendPackedActive, hSendPackedRight, hEpNotGe,
      hRecvNotNo, hRecvNotGe, hRecvNotSendEq, hSendBadgeUnpack]
    rfl
  case hMsg =>
    simp [read_thread_msg, hRB2, hR20, hR23]
  case hBadge =>
    simp [read_thread_badge, hRB3, hR30]
  case hSt =>
    simp [read_thread_state, hRB0]

end Proofs.MicrokernelIpc
