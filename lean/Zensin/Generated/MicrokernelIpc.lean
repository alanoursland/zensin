/- Auto-generated Lean 4 formal model, stateful semantics, and proof obligations for `MicrokernelIpc`.
   Every `must(...)`, contract boundary, and UB-safety check in `.zs` becomes
   an explicit Lean 4 theorem obligation below. -/

namespace MicrokernelIpc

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

abbrev MAX_THREADS : Word := (8#64)
abbrev TCB_STRIDE : Word := (4#64)
abbrev NO_THREAD : Word := (0xff#64)
abbrev THREAD_UNUSED : Word := (0#64)
abbrev THREAD_READY : Word := (1#64)
abbrev THREAD_BLOCKED_RECV : Word := (2#64)
abbrev MAX_ENDPOINTS : Word := (4#64)
abbrev EP_STRIDE : Word := (4#64)
abbrev MAX_EP_CAPS : Word := (0x10#64)
abbrev CAP_STRIDE : Word := (4#64)
abbrev RIGHT_SEND : Word := (1#64)
abbrev RIGHT_RECV : Word := (2#64)
abbrev CAP_ACTIVE : Word := (8#64)
abbrev IPC_TAG_MAGIC : Word := (0x517cc1b727220a95#64)
abbrev IPC_OK : Word := (1#64)
abbrev IPC_ERR_DENIED : Word := (0#64)
abbrev IPC_ERR_WOULD_BLOCK : Word := (2#64)
abbrev IPC_ERR_BUSY : Word := (3#64)
abbrev IPC_ERR_CORRUPT : Word := (0xdead#64)

/-- Contiguous module memory state record. -/
structure MemState where
  tcb_table : Word → Word
  endpoints : Word → Word
  ep_caps : Word → Word

@[simp] def MemState.set_tcb_table (m : MemState) (idx : Word) (val : Word) : MemState :=
  { m with tcb_table := fun i => if i == idx then val else m.tcb_table i }

@[simp] def MemState.ref_tcb_table (idx : Word) : MemRef MemState Word :=
  { get := fun m => m.tcb_table idx, set := fun m v => m.set_tcb_table idx v }

@[simp] def MemState.set_endpoints (m : MemState) (idx : Word) (val : Word) : MemState :=
  { m with endpoints := fun i => if i == idx then val else m.endpoints i }

@[simp] def MemState.ref_endpoints (idx : Word) : MemRef MemState Word :=
  { get := fun m => m.endpoints idx, set := fun m v => m.set_endpoints idx v }

@[simp] def MemState.set_ep_caps (m : MemState) (idx : Word) (val : Word) : MemState :=
  { m with ep_caps := fun i => if i == idx then val else m.ep_caps i }

@[simp] def MemState.ref_ep_caps (idx : Word) : MemRef MemState Word :=
  { get := fun m => m.ep_caps idx, set := fun m v => m.set_ep_caps idx v }

abbrev ValidTid (tid : Word) : Bool :=
  (tid < MAX_THREADS)

abbrev ValidEp (ep : Word) : Bool :=
  (ep < MAX_ENDPOINTS)

abbrev ValidCapSlot (slot : Word) : Bool :=
  (slot < MAX_EP_CAPS)

abbrev ValidRights (rights : Word) : Bool :=
  ((rights != (0#64)) && (rights <= (3#64)))

abbrev ValidBadge32 (badge : Word) : Bool :=
  ((badge >>> (0x20#64)) == (0#64))

abbrev NonZeroDomain (dom : Word) : Bool :=
  (dom != (0#64))

abbrev compute_ipc_tag (w0 : Word) (w1 : Word) (w2 : Word) : Word :=
  let m0 := ((w0 ^^^ (w0 >>> (0x13#64))) ^^^ (w0 <<< (11#64)))
  let m1 := ((w1 <<< (0x11#64)) ^^^ (w1 >>> (9#64)))
  let m2 := (((w2 <<< (0x17#64)) ^^^ (w2 >>> (5#64))) ^^^ w2)
  (((IPC_TAG_MAGIC ^^^ m0) ^^^ m1) ^^^ m2)

def write_word_at (mem : MemState) (slot_ptr : (MemRef MemState Word)) (val : Word) : Option (Unit × MemState) :=
  let mem : MemState := (slot_ptr).set mem val
  some ((), mem)

def init_endpoint (mem : MemState) (ep : Word) : Option (Unit × MemState) :=
  let base : Word := (ep * EP_STRIDE)
  if !(((base + (3#64)) < (0x10#64)) = true) then none else
  let tag : Word := (compute_ipc_tag NO_THREAD (0#64) (0#64))
  let mem : MemState := mem.set_endpoints base NO_THREAD
  let mem : MemState := mem.set_endpoints (base + (1#64)) (0#64)
  let mem : MemState := mem.set_endpoints (base + (2#64)) (0#64)
  let mem : MemState := mem.set_endpoints (base + (3#64)) tag
  some ((), mem)

def spawn_thread (mem : MemState) (tid : Word) (domain : Word) : Option (Unit × MemState) :=
  let base : Word := (tid * TCB_STRIDE)
  if !(((base + (3#64)) < (0x20#64)) = true) then none else
  let mem : MemState := mem.set_tcb_table base THREAD_READY
  let mem : MemState := mem.set_tcb_table (base + (1#64)) domain
  let mem : MemState := mem.set_tcb_table (base + (2#64)) (0#64)
  let mem : MemState := mem.set_tcb_table (base + (3#64)) (0#64)
  some ((), mem)

def read_thread_state (mem : MemState) (tid : Word) : Option (Word × MemState) :=
  let base : Word := (tid * TCB_STRIDE)
  if !((base < (0x20#64)) = true) then none else
  some ((mem.tcb_table base), mem)

def read_thread_msg (mem : MemState) (tid : Word) : Option (Word × MemState) :=
  let base : Word := (tid * TCB_STRIDE)
  if !(((base + (2#64)) < (0x20#64)) = true) then none else
  some ((mem.tcb_table (base + (2#64))), mem)

def read_thread_badge (mem : MemState) (tid : Word) : Option (Word × MemState) :=
  let base : Word := (tid * TCB_STRIDE)
  if !(((base + (3#64)) < (0x20#64)) = true) then none else
  some ((mem.tcb_table (base + (3#64))), mem)

def mint_ep_cap (mem : MemState) (cslot : Word) (owner : Word) (ep : Word) (rights : Word) (badge : Word) : Option (Unit × MemState) :=
  let idx : Word := (cslot * CAP_STRIDE)
  if !(((idx + (3#64)) < (0x40#64)) = true) then none else
  let packed : Word := (((badge <<< (0x10#64)) ||| CAP_ACTIVE) ||| rights)
  let tag : Word := (compute_ipc_tag owner ep packed)
  let mem : MemState := mem.set_ep_caps idx owner
  let mem : MemState := mem.set_ep_caps (idx + (1#64)) ep
  let mem : MemState := mem.set_ep_caps (idx + (2#64)) packed
  let mem : MemState := mem.set_ep_caps (idx + (3#64)) tag
  some ((), mem)

def derive_ep_cap (mem : MemState) (parent_slot : Word) (child_slot : Word) (new_owner : Word) (rights_mask : Word) (new_badge : Word) : Option (Word × MemState) :=
  let p_idx : Word := (parent_slot * CAP_STRIDE)
  let c_idx : Word := (child_slot * CAP_STRIDE)
  if !(((p_idx + (3#64)) < (0x40#64)) = true) then none else
  if !(((c_idx + (3#64)) < (0x40#64)) = true) then none else
  let p_owner : Word := (mem.ep_caps p_idx)
  let p_ep : Word := (mem.ep_caps (p_idx + (1#64)))
  let p_packed : Word := (mem.ep_caps (p_idx + (2#64)))
  let p_tag : Word := (mem.ep_caps (p_idx + (3#64)))
  if (p_tag != (compute_ipc_tag p_owner p_ep p_packed)) = true then
    some (IPC_ERR_CORRUPT, mem)
  else
    if ((p_packed &&& CAP_ACTIVE) == (0#64)) = true then
      some (IPC_ERR_DENIED, mem)
    else
      let p_rights : Word := (p_packed &&& (3#64))
      let c_rights : Word := (p_rights &&& rights_mask)
      if (c_rights == (0#64)) = true then
        some (IPC_ERR_DENIED, mem)
      else
        if !(((c_rights &&& (~~~p_rights)) == (0#64)) = true) then none else
        let p_badge : Word := (p_packed >>> (0x10#64))
        let final_badge : Word := (0#64)
        match (
          if (p_badge == (0#64)) = true then
            let final_badge : Word := new_badge
            some (ExecStep.next (mem, final_badge))
          else
            let final_badge : Word := p_badge
            some (ExecStep.next (mem, final_badge))
        ) with
        | none => none
        | some (ExecStep.done __ret) => some __ret
        | some (ExecStep.next (mem, final_badge)) =>
          let c_packed : Word := (((final_badge <<< (0x10#64)) ||| CAP_ACTIVE) ||| c_rights)
          let c_tag : Word := (compute_ipc_tag new_owner p_ep c_packed)
          let mem : MemState := mem.set_ep_caps c_idx new_owner
          let mem : MemState := mem.set_ep_caps (c_idx + (1#64)) p_ep
          let mem : MemState := mem.set_ep_caps (c_idx + (2#64)) c_packed
          let mem : MemState := mem.set_ep_caps (c_idx + (3#64)) c_tag
          some (IPC_OK, mem)

def ipc_wait_recv (mem : MemState) (caller_tid : Word) (cslot : Word) : Option (Word × MemState) :=
  let c_idx : Word := (cslot * CAP_STRIDE)
  if !(((c_idx + (3#64)) < (0x40#64)) = true) then none else
  let owner : Word := (mem.ep_caps c_idx)
  let ep : Word := (mem.ep_caps (c_idx + (1#64)))
  let packed : Word := (mem.ep_caps (c_idx + (2#64)))
  let c_tag : Word := (mem.ep_caps (c_idx + (3#64)))
  if (c_tag != (compute_ipc_tag owner ep packed)) = true then
    some (IPC_ERR_CORRUPT, mem)
  else
    if ((packed &&& CAP_ACTIVE) == (0#64)) = true then
      some (IPC_ERR_DENIED, mem)
    else
      if (owner != caller_tid) = true then
        some (IPC_ERR_DENIED, mem)
      else
        if ((packed &&& RIGHT_RECV) == (0#64)) = true then
          some (IPC_ERR_DENIED, mem)
        else
          if (MAX_ENDPOINTS <= ep) = true then
            some (IPC_ERR_CORRUPT, mem)
          else
            let ep_base : Word := (ep * EP_STRIDE)
            if !(((ep_base + (3#64)) < (0x10#64)) = true) then none else
            let waiter : Word := (mem.endpoints ep_base)
            let count : Word := (mem.endpoints (ep_base + (1#64)))
            let resv : Word := (mem.endpoints (ep_base + (2#64)))
            let ep_tag : Word := (mem.endpoints (ep_base + (3#64)))
            if (ep_tag != (compute_ipc_tag waiter count resv)) = true then
              some (IPC_ERR_CORRUPT, mem)
            else
              if (waiter != NO_THREAD) = true then
                some (IPC_ERR_BUSY, mem)
              else
                let tcb_base : Word := (caller_tid * TCB_STRIDE)
                if !((tcb_base < (0x20#64)) = true) then none else
                if ((mem.tcb_table tcb_base) != THREAD_READY) = true then
                  some (IPC_ERR_DENIED, mem)
                else
                  match write_word_at mem (MemState.ref_tcb_table tcb_base) THREAD_BLOCKED_RECV with
                  | none => none
                  | some ((), mem) =>
                    let new_ep_tag : Word := (compute_ipc_tag caller_tid count resv)
                    let mem : MemState := mem.set_endpoints ep_base caller_tid
                    let mem : MemState := mem.set_endpoints (ep_base + (3#64)) new_ep_tag
                    some (IPC_OK, mem)

def ipc_send_sync (mem : MemState) (caller_tid : Word) (cslot : Word) (payload : Word) : Option (Word × MemState) :=
  let c_idx : Word := (cslot * CAP_STRIDE)
  if !(((c_idx + (3#64)) < (0x40#64)) = true) then none else
  let owner : Word := (mem.ep_caps c_idx)
  let ep : Word := (mem.ep_caps (c_idx + (1#64)))
  let packed : Word := (mem.ep_caps (c_idx + (2#64)))
  let c_tag : Word := (mem.ep_caps (c_idx + (3#64)))
  if (c_tag != (compute_ipc_tag owner ep packed)) = true then
    some (IPC_ERR_CORRUPT, mem)
  else
    if ((packed &&& CAP_ACTIVE) == (0#64)) = true then
      some (IPC_ERR_DENIED, mem)
    else
      if (owner != caller_tid) = true then
        some (IPC_ERR_DENIED, mem)
      else
        if ((packed &&& RIGHT_SEND) == (0#64)) = true then
          some (IPC_ERR_DENIED, mem)
        else
          if (MAX_ENDPOINTS <= ep) = true then
            some (IPC_ERR_CORRUPT, mem)
          else
            let ep_base : Word := (ep * EP_STRIDE)
            if !(((ep_base + (3#64)) < (0x10#64)) = true) then none else
            let recv_tid : Word := (mem.endpoints ep_base)
            let count : Word := (mem.endpoints (ep_base + (1#64)))
            let resv : Word := (mem.endpoints (ep_base + (2#64)))
            let ep_tag : Word := (mem.endpoints (ep_base + (3#64)))
            if (ep_tag != (compute_ipc_tag recv_tid count resv)) = true then
              some (IPC_ERR_CORRUPT, mem)
            else
              if (recv_tid == NO_THREAD) = true then
                some (IPC_ERR_WOULD_BLOCK, mem)
              else
                if (MAX_THREADS <= recv_tid) = true then
                  some (IPC_ERR_CORRUPT, mem)
                else
                  if (recv_tid == caller_tid) = true then
                    some (IPC_ERR_DENIED, mem)
                  else
                    let recv_base : Word := (recv_tid * TCB_STRIDE)
                    if !(((recv_base + (3#64)) < (0x20#64)) = true) then none else
                    if ((mem.tcb_table recv_base) != THREAD_BLOCKED_RECV) = true then
                      some (IPC_ERR_DENIED, mem)
                    else
                      let sender_badge : Word := (packed >>> (0x10#64))
                      match write_word_at mem (MemState.ref_tcb_table (recv_base + (2#64))) payload with
                      | none => none
                      | some ((), mem) =>
                        match write_word_at mem (MemState.ref_tcb_table (recv_base + (3#64))) sender_badge with
                        | none => none
                        | some ((), mem) =>
                          match write_word_at mem (MemState.ref_tcb_table recv_base) THREAD_READY with
                          | none => none
                          | some ((), mem) =>
                            let next_count : Word := (count + (1#64))
                            let new_ep_tag : Word := (compute_ipc_tag NO_THREAD next_count resv)
                            let mem : MemState := mem.set_endpoints ep_base NO_THREAD
                            let mem : MemState := mem.set_endpoints (ep_base + (1#64)) next_count
                            let mem : MemState := mem.set_endpoints (ep_base + (3#64)) new_ep_tag
                            some (IPC_OK, mem)

def schedule_next_ready (mem : MemState) (current_tid : Word) (fuel : Nat := 1024) : Option (Word × MemState) :=
  let step : Word := (1#64)
  let rec __loop_0 (__fuel_1_in : Nat) (mem : MemState) (step : Word) : Option (ExecStep (Word × MemState) (MemState × Word)) :=
    match __fuel_1_in with
    | 0 => none
    | __fuel_1 + 1 =>
        if (step <= MAX_THREADS) = true then
          match (
          let cand : Word := ((current_tid + step) % MAX_THREADS)
          if !((cand < MAX_THREADS) = true) then none else
          let tcb_base : Word := (cand * TCB_STRIDE)
          if !((tcb_base < (0x20#64)) = true) then none else
          if ((mem.tcb_table tcb_base) == THREAD_READY) = true then
            some (ExecStep.done (cand, mem))
          else
            let step : Word := (step + (1#64))
            some (ExecStep.next (mem, step))
          ) with
          | none => none
          | some (ExecStep.done __ret) => some (ExecStep.done __ret)
          | some (ExecStep.next (mem, step)) => __loop_0 __fuel_1 mem step
        else
          some (ExecStep.next (mem, step))
  match __loop_0 fuel mem step with
  | none => none
  | some (ExecStep.done __ret) => some __ret
  | some (ExecStep.next (mem, step)) =>
    some (NO_THREAD, mem)

/- =========================================================================
   Extracted Proof Obligations (`must`, Preconditions, Postconditions, UB-Free)
   ========================================================================= -/

/-- [UB_SHIFT] at 63:23: Shift amount < 64 in 'w0 >> 19' -/
abbrev compute_ipc_tag_ob_0_Prop : Prop :=
  (((0x13#64) < (0x40#64)) = true)

/-- [UB_SHIFT] at 63:36: Shift amount < 64 in 'w0 << 11' -/
abbrev compute_ipc_tag_ob_1_Prop : Prop :=
  (((11#64) < (0x40#64)) = true)

/-- [UB_SHIFT] at 64:18: Shift amount < 64 in 'w1 << 17' -/
abbrev compute_ipc_tag_ob_2_Prop : Prop :=
  ∀ (w0 : Word) (m0 : Word),
    ((m0 == ((w0 ^^^ (w0 >>> (0x13#64))) ^^^ (w0 <<< (11#64)))) = true) → (((0x11#64) < (0x40#64)) = true)

/-- [UB_SHIFT] at 64:31: Shift amount < 64 in 'w1 >> 9' -/
abbrev compute_ipc_tag_ob_3_Prop : Prop :=
  ∀ (w0 : Word) (m0 : Word),
    ((m0 == ((w0 ^^^ (w0 >>> (0x13#64))) ^^^ (w0 <<< (11#64)))) = true) → (((9#64) < (0x40#64)) = true)

/-- [UB_SHIFT] at 65:18: Shift amount < 64 in 'w2 << 23' -/
abbrev compute_ipc_tag_ob_4_Prop : Prop :=
  ∀ (w0 : Word) (w1 : Word) (m0 : Word) (m1 : Word),
    ((m0 == ((w0 ^^^ (w0 >>> (0x13#64))) ^^^ (w0 <<< (11#64)))) = true) → ((m1 == ((w1 <<< (0x11#64)) ^^^ (w1 >>> (9#64)))) = true) → (((0x17#64) < (0x40#64)) = true)

/-- [UB_SHIFT] at 65:31: Shift amount < 64 in 'w2 >> 5' -/
abbrev compute_ipc_tag_ob_5_Prop : Prop :=
  ∀ (w0 : Word) (w1 : Word) (m0 : Word) (m1 : Word),
    ((m0 == ((w0 ^^^ (w0 >>> (0x13#64))) ^^^ (w0 <<< (11#64)))) = true) → ((m1 == ((w1 <<< (0x11#64)) ^^^ (w1 >>> (9#64)))) = true) → (((5#64) < (0x40#64)) = true)

/-- [INTERNAL_MUST] at 75:5: Assertion 'must(base + 3 < 16)' -/
abbrev init_endpoint_ob_0_Prop : Prop :=
  ∀ (ep : Word) (base : Word),
    ((ValidEp ep) = true) → ((base == (ep * EP_STRIDE)) = true) → (((base + (3#64)) < (0x10#64)) = true)

/-- [UB_BOUNDS] at 77:14: Index in bounds 'base < 16' for 'endpoints' -/
abbrev init_endpoint_ob_1_Prop : Prop :=
  ∀ (ep : Word) (base : Word) (tag : Word),
    ((ValidEp ep) = true) → ((base == (ep * EP_STRIDE)) = true) → (((base + (3#64)) < (0x10#64)) = true) → ((tag == (compute_ipc_tag NO_THREAD (0#64) (0#64))) = true) → ((base < (0x10#64)) = true)

/-- [UB_BOUNDS] at 78:14: Index in bounds 'base + 1 < 16' for 'endpoints' -/
abbrev init_endpoint_ob_2_Prop : Prop :=
  ∀ (ep : Word) (base : Word) (tag : Word),
    ((ValidEp ep) = true) → ((base == (ep * EP_STRIDE)) = true) → (((base + (3#64)) < (0x10#64)) = true) → ((tag == (compute_ipc_tag NO_THREAD (0#64) (0#64))) = true) → (((base + (1#64)) < (0x10#64)) = true)

/-- [UB_BOUNDS] at 79:14: Index in bounds 'base + 2 < 16' for 'endpoints' -/
abbrev init_endpoint_ob_3_Prop : Prop :=
  ∀ (ep : Word) (base : Word) (tag : Word),
    ((ValidEp ep) = true) → ((base == (ep * EP_STRIDE)) = true) → (((base + (3#64)) < (0x10#64)) = true) → ((tag == (compute_ipc_tag NO_THREAD (0#64) (0#64))) = true) → (((base + (2#64)) < (0x10#64)) = true)

/-- [UB_BOUNDS] at 80:14: Index in bounds 'base + 3 < 16' for 'endpoints' -/
abbrev init_endpoint_ob_4_Prop : Prop :=
  ∀ (ep : Word) (base : Word) (tag : Word),
    ((ValidEp ep) = true) → ((base == (ep * EP_STRIDE)) = true) → (((base + (3#64)) < (0x10#64)) = true) → ((tag == (compute_ipc_tag NO_THREAD (0#64) (0#64))) = true) → (((base + (3#64)) < (0x10#64)) = true)

/-- [INTERNAL_MUST] at 85:5: Assertion 'must(base + 3 < 32)' -/
abbrev spawn_thread_ob_0_Prop : Prop :=
  ∀ (tid : Word) (domain : Word) (base : Word),
    ((ValidTid tid) = true) → ((NonZeroDomain domain) = true) → ((base == (tid * TCB_STRIDE)) = true) → (((base + (3#64)) < (0x20#64)) = true)

/-- [UB_BOUNDS] at 86:14: Index in bounds 'base < 32' for 'tcb_table' -/
abbrev spawn_thread_ob_1_Prop : Prop :=
  ∀ (tid : Word) (domain : Word) (base : Word),
    ((ValidTid tid) = true) → ((NonZeroDomain domain) = true) → ((base == (tid * TCB_STRIDE)) = true) → (((base + (3#64)) < (0x20#64)) = true) → ((base < (0x20#64)) = true)

/-- [UB_BOUNDS] at 87:14: Index in bounds 'base + 1 < 32' for 'tcb_table' -/
abbrev spawn_thread_ob_2_Prop : Prop :=
  ∀ (tid : Word) (domain : Word) (base : Word),
    ((ValidTid tid) = true) → ((NonZeroDomain domain) = true) → ((base == (tid * TCB_STRIDE)) = true) → (((base + (3#64)) < (0x20#64)) = true) → (((base + (1#64)) < (0x20#64)) = true)

/-- [UB_BOUNDS] at 88:14: Index in bounds 'base + 2 < 32' for 'tcb_table' -/
abbrev spawn_thread_ob_3_Prop : Prop :=
  ∀ (tid : Word) (domain : Word) (base : Word),
    ((ValidTid tid) = true) → ((NonZeroDomain domain) = true) → ((base == (tid * TCB_STRIDE)) = true) → (((base + (3#64)) < (0x20#64)) = true) → (((base + (2#64)) < (0x20#64)) = true)

/-- [UB_BOUNDS] at 89:14: Index in bounds 'base + 3 < 32' for 'tcb_table' -/
abbrev spawn_thread_ob_4_Prop : Prop :=
  ∀ (tid : Word) (domain : Word) (base : Word),
    ((ValidTid tid) = true) → ((NonZeroDomain domain) = true) → ((base == (tid * TCB_STRIDE)) = true) → (((base + (3#64)) < (0x20#64)) = true) → (((base + (3#64)) < (0x20#64)) = true)

/-- [INTERNAL_MUST] at 94:5: Assertion 'must(base < 32)' -/
abbrev read_thread_state_ob_0_Prop : Prop :=
  ∀ (tid : Word) (base : Word),
    ((ValidTid tid) = true) → ((base == (tid * TCB_STRIDE)) = true) → ((base < (0x20#64)) = true)

/-- [UB_BOUNDS] at 95:21: Index in bounds 'base < 32' for 'tcb_table' -/
abbrev read_thread_state_ob_1_Prop : Prop :=
  ∀ (tid : Word) (base : Word),
    ((ValidTid tid) = true) → ((base == (tid * TCB_STRIDE)) = true) → ((base < (0x20#64)) = true) → ((base < (0x20#64)) = true)

/-- [INTERNAL_MUST] at 100:5: Assertion 'must(base + 2 < 32)' -/
abbrev read_thread_msg_ob_0_Prop : Prop :=
  ∀ (tid : Word) (base : Word),
    ((ValidTid tid) = true) → ((base == (tid * TCB_STRIDE)) = true) → (((base + (2#64)) < (0x20#64)) = true)

/-- [UB_BOUNDS] at 101:21: Index in bounds 'base + 2 < 32' for 'tcb_table' -/
abbrev read_thread_msg_ob_1_Prop : Prop :=
  ∀ (tid : Word) (base : Word),
    ((ValidTid tid) = true) → ((base == (tid * TCB_STRIDE)) = true) → (((base + (2#64)) < (0x20#64)) = true) → (((base + (2#64)) < (0x20#64)) = true)

/-- [INTERNAL_MUST] at 106:5: Assertion 'must(base + 3 < 32)' -/
abbrev read_thread_badge_ob_0_Prop : Prop :=
  ∀ (tid : Word) (base : Word),
    ((ValidTid tid) = true) → ((base == (tid * TCB_STRIDE)) = true) → (((base + (3#64)) < (0x20#64)) = true)

/-- [UB_BOUNDS] at 107:21: Index in bounds 'base + 3 < 32' for 'tcb_table' -/
abbrev read_thread_badge_ob_1_Prop : Prop :=
  ∀ (tid : Word) (base : Word),
    ((ValidTid tid) = true) → ((base == (tid * TCB_STRIDE)) = true) → (((base + (3#64)) < (0x20#64)) = true) → (((base + (3#64)) < (0x20#64)) = true)

/-- [INTERNAL_MUST] at 118:5: Assertion 'must(idx + 3 < 64)' -/
abbrev mint_ep_cap_ob_0_Prop : Prop :=
  ∀ (cslot : Word) (owner : Word) (ep : Word) (rights : Word) (badge : Word) (idx : Word),
    ((ValidCapSlot cslot) = true) → ((ValidTid owner) = true) → ((ValidEp ep) = true) → ((ValidRights rights) = true) → ((ValidBadge32 badge) = true) → ((idx == (cslot * CAP_STRIDE)) = true) → (((idx + (3#64)) < (0x40#64)) = true)

/-- [UB_SHIFT] at 119:25: Shift amount < 64 in 'badge << 16' -/
abbrev mint_ep_cap_ob_1_Prop : Prop :=
  ∀ (cslot : Word) (owner : Word) (ep : Word) (rights : Word) (badge : Word) (idx : Word),
    ((ValidCapSlot cslot) = true) → ((ValidTid owner) = true) → ((ValidEp ep) = true) → ((ValidRights rights) = true) → ((ValidBadge32 badge) = true) → ((idx == (cslot * CAP_STRIDE)) = true) → (((idx + (3#64)) < (0x40#64)) = true) → (((0x10#64) < (0x40#64)) = true)

/-- [UB_BOUNDS] at 122:12: Index in bounds 'idx < 64' for 'ep_caps' -/
abbrev mint_ep_cap_ob_2_Prop : Prop :=
  ∀ (cslot : Word) (owner : Word) (ep : Word) (rights : Word) (badge : Word) (idx : Word) (packed : Word) (tag : Word),
    ((ValidCapSlot cslot) = true) → ((ValidTid owner) = true) → ((ValidEp ep) = true) → ((ValidRights rights) = true) → ((ValidBadge32 badge) = true) → ((idx == (cslot * CAP_STRIDE)) = true) → (((idx + (3#64)) < (0x40#64)) = true) → ((packed == (((badge <<< (0x10#64)) ||| CAP_ACTIVE) ||| rights)) = true) → ((tag == (compute_ipc_tag owner ep packed)) = true) → ((idx < (0x40#64)) = true)

/-- [UB_BOUNDS] at 123:12: Index in bounds 'idx + 1 < 64' for 'ep_caps' -/
abbrev mint_ep_cap_ob_3_Prop : Prop :=
  ∀ (cslot : Word) (owner : Word) (ep : Word) (rights : Word) (badge : Word) (idx : Word) (packed : Word) (tag : Word),
    ((ValidCapSlot cslot) = true) → ((ValidTid owner) = true) → ((ValidEp ep) = true) → ((ValidRights rights) = true) → ((ValidBadge32 badge) = true) → ((idx == (cslot * CAP_STRIDE)) = true) → (((idx + (3#64)) < (0x40#64)) = true) → ((packed == (((badge <<< (0x10#64)) ||| CAP_ACTIVE) ||| rights)) = true) → ((tag == (compute_ipc_tag owner ep packed)) = true) → (((idx + (1#64)) < (0x40#64)) = true)

/-- [UB_BOUNDS] at 124:12: Index in bounds 'idx + 2 < 64' for 'ep_caps' -/
abbrev mint_ep_cap_ob_4_Prop : Prop :=
  ∀ (cslot : Word) (owner : Word) (ep : Word) (rights : Word) (badge : Word) (idx : Word) (packed : Word) (tag : Word),
    ((ValidCapSlot cslot) = true) → ((ValidTid owner) = true) → ((ValidEp ep) = true) → ((ValidRights rights) = true) → ((ValidBadge32 badge) = true) → ((idx == (cslot * CAP_STRIDE)) = true) → (((idx + (3#64)) < (0x40#64)) = true) → ((packed == (((badge <<< (0x10#64)) ||| CAP_ACTIVE) ||| rights)) = true) → ((tag == (compute_ipc_tag owner ep packed)) = true) → (((idx + (2#64)) < (0x40#64)) = true)

/-- [UB_BOUNDS] at 125:12: Index in bounds 'idx + 3 < 64' for 'ep_caps' -/
abbrev mint_ep_cap_ob_5_Prop : Prop :=
  ∀ (cslot : Word) (owner : Word) (ep : Word) (rights : Word) (badge : Word) (idx : Word) (packed : Word) (tag : Word),
    ((ValidCapSlot cslot) = true) → ((ValidTid owner) = true) → ((ValidEp ep) = true) → ((ValidRights rights) = true) → ((ValidBadge32 badge) = true) → ((idx == (cslot * CAP_STRIDE)) = true) → (((idx + (3#64)) < (0x40#64)) = true) → ((packed == (((badge <<< (0x10#64)) ||| CAP_ACTIVE) ||| rights)) = true) → ((tag == (compute_ipc_tag owner ep packed)) = true) → (((idx + (3#64)) < (0x40#64)) = true)

/-- [INTERNAL_MUST] at 138:5: Assertion 'must(p_idx + 3 < 64)' -/
abbrev derive_ep_cap_ob_0_Prop : Prop :=
  ∀ (parent_slot : Word) (child_slot : Word) (new_owner : Word) (rights_mask : Word) (new_badge : Word) (p_idx : Word) (c_idx : Word),
    ((ValidCapSlot parent_slot) = true) → ((ValidCapSlot child_slot) = true) → ((ValidTid new_owner) = true) → ((ValidRights rights_mask) = true) → ((ValidBadge32 new_badge) = true) → ((parent_slot != child_slot) = true) → ((p_idx == (parent_slot * CAP_STRIDE)) = true) → ((c_idx == (child_slot * CAP_STRIDE)) = true) → (((p_idx + (3#64)) < (0x40#64)) = true)

/-- [INTERNAL_MUST] at 139:5: Assertion 'must(c_idx + 3 < 64)' -/
abbrev derive_ep_cap_ob_1_Prop : Prop :=
  ∀ (parent_slot : Word) (child_slot : Word) (new_owner : Word) (rights_mask : Word) (new_badge : Word) (p_idx : Word) (c_idx : Word),
    ((ValidCapSlot parent_slot) = true) → ((ValidCapSlot child_slot) = true) → ((ValidTid new_owner) = true) → ((ValidRights rights_mask) = true) → ((ValidBadge32 new_badge) = true) → ((parent_slot != child_slot) = true) → ((p_idx == (parent_slot * CAP_STRIDE)) = true) → ((c_idx == (child_slot * CAP_STRIDE)) = true) → (((p_idx + (3#64)) < (0x40#64)) = true) → (((c_idx + (3#64)) < (0x40#64)) = true)

/-- [UB_BOUNDS] at 141:26: Index in bounds 'p_idx < 64' for 'ep_caps' -/
abbrev derive_ep_cap_ob_2_Prop : Prop :=
  ∀ (parent_slot : Word) (child_slot : Word) (new_owner : Word) (rights_mask : Word) (new_badge : Word) (p_idx : Word) (c_idx : Word),
    ((ValidCapSlot parent_slot) = true) → ((ValidCapSlot child_slot) = true) → ((ValidTid new_owner) = true) → ((ValidRights rights_mask) = true) → ((ValidBadge32 new_badge) = true) → ((parent_slot != child_slot) = true) → ((p_idx == (parent_slot * CAP_STRIDE)) = true) → ((c_idx == (child_slot * CAP_STRIDE)) = true) → (((p_idx + (3#64)) < (0x40#64)) = true) → (((c_idx + (3#64)) < (0x40#64)) = true) → ((p_idx < (0x40#64)) = true)

/-- [UB_BOUNDS] at 142:23: Index in bounds 'p_idx + 1 < 64' for 'ep_caps' -/
abbrev derive_ep_cap_ob_3_Prop : Prop :=
  ∀ (mem : MemState) (parent_slot : Word) (child_slot : Word) (new_owner : Word) (rights_mask : Word) (new_badge : Word) (p_idx : Word) (c_idx : Word) (p_owner : Word),
    ((ValidCapSlot parent_slot) = true) → ((ValidCapSlot child_slot) = true) → ((ValidTid new_owner) = true) → ((ValidRights rights_mask) = true) → ((ValidBadge32 new_badge) = true) → ((parent_slot != child_slot) = true) → ((p_idx == (parent_slot * CAP_STRIDE)) = true) → ((c_idx == (child_slot * CAP_STRIDE)) = true) → (((p_idx + (3#64)) < (0x40#64)) = true) → (((c_idx + (3#64)) < (0x40#64)) = true) → ((p_owner == (mem.ep_caps p_idx)) = true) → (((p_idx + (1#64)) < (0x40#64)) = true)

/-- [UB_BOUNDS] at 143:27: Index in bounds 'p_idx + 2 < 64' for 'ep_caps' -/
abbrev derive_ep_cap_ob_4_Prop : Prop :=
  ∀ (mem : MemState) (parent_slot : Word) (child_slot : Word) (new_owner : Word) (rights_mask : Word) (new_badge : Word) (p_idx : Word) (c_idx : Word) (p_owner : Word) (p_ep : Word),
    ((ValidCapSlot parent_slot) = true) → ((ValidCapSlot child_slot) = true) → ((ValidTid new_owner) = true) → ((ValidRights rights_mask) = true) → ((ValidBadge32 new_badge) = true) → ((parent_slot != child_slot) = true) → ((p_idx == (parent_slot * CAP_STRIDE)) = true) → ((c_idx == (child_slot * CAP_STRIDE)) = true) → (((p_idx + (3#64)) < (0x40#64)) = true) → (((c_idx + (3#64)) < (0x40#64)) = true) → ((p_owner == (mem.ep_caps p_idx)) = true) → ((p_ep == (mem.ep_caps (p_idx + (1#64)))) = true) → (((p_idx + (2#64)) < (0x40#64)) = true)

/-- [UB_BOUNDS] at 144:24: Index in bounds 'p_idx + 3 < 64' for 'ep_caps' -/
abbrev derive_ep_cap_ob_5_Prop : Prop :=
  ∀ (mem : MemState) (parent_slot : Word) (child_slot : Word) (new_owner : Word) (rights_mask : Word) (new_badge : Word) (p_idx : Word) (c_idx : Word) (p_owner : Word) (p_ep : Word) (p_packed : Word),
    ((ValidCapSlot parent_slot) = true) → ((ValidCapSlot child_slot) = true) → ((ValidTid new_owner) = true) → ((ValidRights rights_mask) = true) → ((ValidBadge32 new_badge) = true) → ((parent_slot != child_slot) = true) → ((p_idx == (parent_slot * CAP_STRIDE)) = true) → ((c_idx == (child_slot * CAP_STRIDE)) = true) → (((p_idx + (3#64)) < (0x40#64)) = true) → (((c_idx + (3#64)) < (0x40#64)) = true) → ((p_owner == (mem.ep_caps p_idx)) = true) → ((p_ep == (mem.ep_caps (p_idx + (1#64)))) = true) → ((p_packed == (mem.ep_caps (p_idx + (2#64)))) = true) → (((p_idx + (3#64)) < (0x40#64)) = true)

/-- [INTERNAL_MUST] at 159:5: Assertion 'must(c_rights & ~p_rights == 0)' -/
abbrev derive_ep_cap_ob_6_Prop : Prop :=
  ∀ (mem : MemState) (parent_slot : Word) (child_slot : Word) (new_owner : Word) (rights_mask : Word) (new_badge : Word) (p_idx : Word) (c_idx : Word) (p_owner : Word) (p_ep : Word) (p_packed : Word) (p_tag : Word) (p_rights : Word) (c_rights : Word),
    ((ValidCapSlot parent_slot) = true) → ((ValidCapSlot child_slot) = true) → ((ValidTid new_owner) = true) → ((ValidRights rights_mask) = true) → ((ValidBadge32 new_badge) = true) → ((parent_slot != child_slot) = true) → ((p_idx == (parent_slot * CAP_STRIDE)) = true) → ((c_idx == (child_slot * CAP_STRIDE)) = true) → (((p_idx + (3#64)) < (0x40#64)) = true) → (((c_idx + (3#64)) < (0x40#64)) = true) → ((p_owner == (mem.ep_caps p_idx)) = true) → ((p_ep == (mem.ep_caps (p_idx + (1#64)))) = true) → ((p_packed == (mem.ep_caps (p_idx + (2#64)))) = true) → ((p_tag == (mem.ep_caps (p_idx + (3#64)))) = true) → ((!(p_tag != (compute_ipc_tag p_owner p_ep p_packed))) = true) → ((!((p_packed &&& CAP_ACTIVE) == (0#64))) = true) → ((p_rights == (p_packed &&& (3#64))) = true) → ((c_rights == (p_rights &&& rights_mask)) = true) → ((!(c_rights == (0#64))) = true) → (((c_rights &&& (~~~p_rights)) == (0#64)) = true)

/-- [UB_SHIFT] at 164:28: Shift amount < 64 in 'p_packed >> 16' -/
abbrev derive_ep_cap_ob_7_Prop : Prop :=
  ∀ (mem : MemState) (parent_slot : Word) (child_slot : Word) (new_owner : Word) (rights_mask : Word) (new_badge : Word) (p_idx : Word) (c_idx : Word) (p_owner : Word) (p_ep : Word) (p_packed : Word) (p_tag : Word) (p_rights : Word) (c_rights : Word),
    ((ValidCapSlot parent_slot) = true) → ((ValidCapSlot child_slot) = true) → ((ValidTid new_owner) = true) → ((ValidRights rights_mask) = true) → ((ValidBadge32 new_badge) = true) → ((parent_slot != child_slot) = true) → ((p_idx == (parent_slot * CAP_STRIDE)) = true) → ((c_idx == (child_slot * CAP_STRIDE)) = true) → (((p_idx + (3#64)) < (0x40#64)) = true) → (((c_idx + (3#64)) < (0x40#64)) = true) → ((p_owner == (mem.ep_caps p_idx)) = true) → ((p_ep == (mem.ep_caps (p_idx + (1#64)))) = true) → ((p_packed == (mem.ep_caps (p_idx + (2#64)))) = true) → ((p_tag == (mem.ep_caps (p_idx + (3#64)))) = true) → ((!(p_tag != (compute_ipc_tag p_owner p_ep p_packed))) = true) → ((!((p_packed &&& CAP_ACTIVE) == (0#64))) = true) → ((p_rights == (p_packed &&& (3#64))) = true) → ((c_rights == (p_rights &&& rights_mask)) = true) → ((!(c_rights == (0#64))) = true) → (((c_rights &&& (~~~p_rights)) == (0#64)) = true) → (((0x10#64) < (0x40#64)) = true)

/-- [UB_SHIFT] at 172:33: Shift amount < 64 in 'final_badge << 16' -/
abbrev derive_ep_cap_ob_8_Prop : Prop :=
  ∀ (mem : MemState) (parent_slot : Word) (child_slot : Word) (new_owner : Word) (rights_mask : Word) (new_badge : Word) (p_idx : Word) (c_idx : Word) (p_owner : Word) (p_ep : Word) (p_packed : Word) (p_tag : Word) (p_rights : Word) (c_rights : Word) (p_badge : Word) (final_badge : Word),
    ((ValidCapSlot parent_slot) = true) → ((ValidCapSlot child_slot) = true) → ((ValidTid new_owner) = true) → ((ValidRights rights_mask) = true) → ((ValidBadge32 new_badge) = true) → ((parent_slot != child_slot) = true) → ((p_idx == (parent_slot * CAP_STRIDE)) = true) → ((c_idx == (child_slot * CAP_STRIDE)) = true) → (((p_idx + (3#64)) < (0x40#64)) = true) → (((c_idx + (3#64)) < (0x40#64)) = true) → ((p_owner == (mem.ep_caps p_idx)) = true) → ((p_ep == (mem.ep_caps (p_idx + (1#64)))) = true) → ((p_packed == (mem.ep_caps (p_idx + (2#64)))) = true) → ((p_tag == (mem.ep_caps (p_idx + (3#64)))) = true) → ((!(p_tag != (compute_ipc_tag p_owner p_ep p_packed))) = true) → ((!((p_packed &&& CAP_ACTIVE) == (0#64))) = true) → ((p_rights == (p_packed &&& (3#64))) = true) → ((c_rights == (p_rights &&& rights_mask)) = true) → ((!(c_rights == (0#64))) = true) → (((c_rights &&& (~~~p_rights)) == (0#64)) = true) → ((p_badge == (p_packed >>> (0x10#64))) = true) → ((((p_badge == (0#64)) && (final_badge == new_badge)) || ((!(p_badge == (0#64))) && (final_badge == p_badge))) = true) → (((0x10#64) < (0x40#64)) = true)

/-- [UB_BOUNDS] at 175:12: Index in bounds 'c_idx < 64' for 'ep_caps' -/
abbrev derive_ep_cap_ob_9_Prop : Prop :=
  ∀ (mem : MemState) (parent_slot : Word) (child_slot : Word) (new_owner : Word) (rights_mask : Word) (new_badge : Word) (p_idx : Word) (c_idx : Word) (p_owner : Word) (p_ep : Word) (p_packed : Word) (p_tag : Word) (p_rights : Word) (c_rights : Word) (p_badge : Word) (final_badge : Word) (c_packed : Word) (c_tag : Word),
    ((ValidCapSlot parent_slot) = true) → ((ValidCapSlot child_slot) = true) → ((ValidTid new_owner) = true) → ((ValidRights rights_mask) = true) → ((ValidBadge32 new_badge) = true) → ((parent_slot != child_slot) = true) → ((p_idx == (parent_slot * CAP_STRIDE)) = true) → ((c_idx == (child_slot * CAP_STRIDE)) = true) → (((p_idx + (3#64)) < (0x40#64)) = true) → (((c_idx + (3#64)) < (0x40#64)) = true) → ((p_owner == (mem.ep_caps p_idx)) = true) → ((p_ep == (mem.ep_caps (p_idx + (1#64)))) = true) → ((p_packed == (mem.ep_caps (p_idx + (2#64)))) = true) → ((p_tag == (mem.ep_caps (p_idx + (3#64)))) = true) → ((!(p_tag != (compute_ipc_tag p_owner p_ep p_packed))) = true) → ((!((p_packed &&& CAP_ACTIVE) == (0#64))) = true) → ((p_rights == (p_packed &&& (3#64))) = true) → ((c_rights == (p_rights &&& rights_mask)) = true) → ((!(c_rights == (0#64))) = true) → (((c_rights &&& (~~~p_rights)) == (0#64)) = true) → ((p_badge == (p_packed >>> (0x10#64))) = true) → ((((p_badge == (0#64)) && (final_badge == new_badge)) || ((!(p_badge == (0#64))) && (final_badge == p_badge))) = true) → ((c_packed == (((final_badge <<< (0x10#64)) ||| CAP_ACTIVE) ||| c_rights)) = true) → ((c_tag == (compute_ipc_tag new_owner p_ep c_packed)) = true) → ((c_idx < (0x40#64)) = true)

/-- [UB_BOUNDS] at 176:12: Index in bounds 'c_idx + 1 < 64' for 'ep_caps' -/
abbrev derive_ep_cap_ob_10_Prop : Prop :=
  ∀ (parent_slot : Word) (child_slot : Word) (new_owner : Word) (rights_mask : Word) (new_badge : Word) (p_idx : Word) (c_idx : Word) (p_owner : Word) (p_ep : Word) (p_packed : Word) (p_tag : Word) (p_rights : Word) (c_rights : Word) (p_badge : Word) (final_badge : Word) (c_packed : Word) (c_tag : Word),
    ((ValidCapSlot parent_slot) = true) → ((ValidCapSlot child_slot) = true) → ((ValidTid new_owner) = true) → ((ValidRights rights_mask) = true) → ((ValidBadge32 new_badge) = true) → ((parent_slot != child_slot) = true) → ((p_idx == (parent_slot * CAP_STRIDE)) = true) → ((c_idx == (child_slot * CAP_STRIDE)) = true) → (((p_idx + (3#64)) < (0x40#64)) = true) → (((c_idx + (3#64)) < (0x40#64)) = true) → ((!(p_tag != (compute_ipc_tag p_owner p_ep p_packed))) = true) → ((!((p_packed &&& CAP_ACTIVE) == (0#64))) = true) → ((p_rights == (p_packed &&& (3#64))) = true) → ((c_rights == (p_rights &&& rights_mask)) = true) → ((!(c_rights == (0#64))) = true) → (((c_rights &&& (~~~p_rights)) == (0#64)) = true) → ((p_badge == (p_packed >>> (0x10#64))) = true) → ((((p_badge == (0#64)) && (final_badge == new_badge)) || ((!(p_badge == (0#64))) && (final_badge == p_badge))) = true) → ((c_packed == (((final_badge <<< (0x10#64)) ||| CAP_ACTIVE) ||| c_rights)) = true) → ((c_tag == (compute_ipc_tag new_owner p_ep c_packed)) = true) → (((c_idx + (1#64)) < (0x40#64)) = true)

/-- [UB_BOUNDS] at 177:12: Index in bounds 'c_idx + 2 < 64' for 'ep_caps' -/
abbrev derive_ep_cap_ob_11_Prop : Prop :=
  ∀ (parent_slot : Word) (child_slot : Word) (new_owner : Word) (rights_mask : Word) (new_badge : Word) (p_idx : Word) (c_idx : Word) (p_owner : Word) (p_ep : Word) (p_packed : Word) (p_tag : Word) (p_rights : Word) (c_rights : Word) (p_badge : Word) (final_badge : Word) (c_packed : Word) (c_tag : Word),
    ((ValidCapSlot parent_slot) = true) → ((ValidCapSlot child_slot) = true) → ((ValidTid new_owner) = true) → ((ValidRights rights_mask) = true) → ((ValidBadge32 new_badge) = true) → ((parent_slot != child_slot) = true) → ((p_idx == (parent_slot * CAP_STRIDE)) = true) → ((c_idx == (child_slot * CAP_STRIDE)) = true) → (((p_idx + (3#64)) < (0x40#64)) = true) → (((c_idx + (3#64)) < (0x40#64)) = true) → ((!(p_tag != (compute_ipc_tag p_owner p_ep p_packed))) = true) → ((!((p_packed &&& CAP_ACTIVE) == (0#64))) = true) → ((p_rights == (p_packed &&& (3#64))) = true) → ((c_rights == (p_rights &&& rights_mask)) = true) → ((!(c_rights == (0#64))) = true) → (((c_rights &&& (~~~p_rights)) == (0#64)) = true) → ((p_badge == (p_packed >>> (0x10#64))) = true) → ((((p_badge == (0#64)) && (final_badge == new_badge)) || ((!(p_badge == (0#64))) && (final_badge == p_badge))) = true) → ((c_packed == (((final_badge <<< (0x10#64)) ||| CAP_ACTIVE) ||| c_rights)) = true) → ((c_tag == (compute_ipc_tag new_owner p_ep c_packed)) = true) → (((c_idx + (2#64)) < (0x40#64)) = true)

/-- [UB_BOUNDS] at 178:12: Index in bounds 'c_idx + 3 < 64' for 'ep_caps' -/
abbrev derive_ep_cap_ob_12_Prop : Prop :=
  ∀ (parent_slot : Word) (child_slot : Word) (new_owner : Word) (rights_mask : Word) (new_badge : Word) (p_idx : Word) (c_idx : Word) (p_owner : Word) (p_ep : Word) (p_packed : Word) (p_tag : Word) (p_rights : Word) (c_rights : Word) (p_badge : Word) (final_badge : Word) (c_packed : Word) (c_tag : Word),
    ((ValidCapSlot parent_slot) = true) → ((ValidCapSlot child_slot) = true) → ((ValidTid new_owner) = true) → ((ValidRights rights_mask) = true) → ((ValidBadge32 new_badge) = true) → ((parent_slot != child_slot) = true) → ((p_idx == (parent_slot * CAP_STRIDE)) = true) → ((c_idx == (child_slot * CAP_STRIDE)) = true) → (((p_idx + (3#64)) < (0x40#64)) = true) → (((c_idx + (3#64)) < (0x40#64)) = true) → ((!(p_tag != (compute_ipc_tag p_owner p_ep p_packed))) = true) → ((!((p_packed &&& CAP_ACTIVE) == (0#64))) = true) → ((p_rights == (p_packed &&& (3#64))) = true) → ((c_rights == (p_rights &&& rights_mask)) = true) → ((!(c_rights == (0#64))) = true) → (((c_rights &&& (~~~p_rights)) == (0#64)) = true) → ((p_badge == (p_packed >>> (0x10#64))) = true) → ((((p_badge == (0#64)) && (final_badge == new_badge)) || ((!(p_badge == (0#64))) && (final_badge == p_badge))) = true) → ((c_packed == (((final_badge <<< (0x10#64)) ||| CAP_ACTIVE) ||| c_rights)) = true) → ((c_tag == (compute_ipc_tag new_owner p_ep c_packed)) = true) → (((c_idx + (3#64)) < (0x40#64)) = true)

/-- [INTERNAL_MUST] at 184:5: Assertion 'must(c_idx + 3 < 64)' -/
abbrev ipc_wait_recv_ob_0_Prop : Prop :=
  ∀ (caller_tid : Word) (cslot : Word) (c_idx : Word),
    ((ValidTid caller_tid) = true) → ((ValidCapSlot cslot) = true) → ((c_idx == (cslot * CAP_STRIDE)) = true) → (((c_idx + (3#64)) < (0x40#64)) = true)

/-- [UB_BOUNDS] at 186:24: Index in bounds 'c_idx < 64' for 'ep_caps' -/
abbrev ipc_wait_recv_ob_1_Prop : Prop :=
  ∀ (caller_tid : Word) (cslot : Word) (c_idx : Word),
    ((ValidTid caller_tid) = true) → ((ValidCapSlot cslot) = true) → ((c_idx == (cslot * CAP_STRIDE)) = true) → (((c_idx + (3#64)) < (0x40#64)) = true) → ((c_idx < (0x40#64)) = true)

/-- [UB_BOUNDS] at 187:21: Index in bounds 'c_idx + 1 < 64' for 'ep_caps' -/
abbrev ipc_wait_recv_ob_2_Prop : Prop :=
  ∀ (mem : MemState) (caller_tid : Word) (cslot : Word) (c_idx : Word) (owner : Word),
    ((ValidTid caller_tid) = true) → ((ValidCapSlot cslot) = true) → ((c_idx == (cslot * CAP_STRIDE)) = true) → (((c_idx + (3#64)) < (0x40#64)) = true) → ((owner == (mem.ep_caps c_idx)) = true) → (((c_idx + (1#64)) < (0x40#64)) = true)

/-- [UB_BOUNDS] at 188:25: Index in bounds 'c_idx + 2 < 64' for 'ep_caps' -/
abbrev ipc_wait_recv_ob_3_Prop : Prop :=
  ∀ (mem : MemState) (caller_tid : Word) (cslot : Word) (c_idx : Word) (owner : Word) (ep : Word),
    ((ValidTid caller_tid) = true) → ((ValidCapSlot cslot) = true) → ((c_idx == (cslot * CAP_STRIDE)) = true) → (((c_idx + (3#64)) < (0x40#64)) = true) → ((owner == (mem.ep_caps c_idx)) = true) → ((ep == (mem.ep_caps (c_idx + (1#64)))) = true) → (((c_idx + (2#64)) < (0x40#64)) = true)

/-- [UB_BOUNDS] at 189:24: Index in bounds 'c_idx + 3 < 64' for 'ep_caps' -/
abbrev ipc_wait_recv_ob_4_Prop : Prop :=
  ∀ (mem : MemState) (caller_tid : Word) (cslot : Word) (c_idx : Word) (owner : Word) (ep : Word) (packed : Word),
    ((ValidTid caller_tid) = true) → ((ValidCapSlot cslot) = true) → ((c_idx == (cslot * CAP_STRIDE)) = true) → (((c_idx + (3#64)) < (0x40#64)) = true) → ((owner == (mem.ep_caps c_idx)) = true) → ((ep == (mem.ep_caps (c_idx + (1#64)))) = true) → ((packed == (mem.ep_caps (c_idx + (2#64)))) = true) → (((c_idx + (3#64)) < (0x40#64)) = true)

/-- [INTERNAL_MUST] at 209:5: Assertion 'must(ep_base + 3 < 16)' -/
abbrev ipc_wait_recv_ob_5_Prop : Prop :=
  ∀ (mem : MemState) (caller_tid : Word) (cslot : Word) (c_idx : Word) (owner : Word) (ep : Word) (packed : Word) (c_tag : Word) (ep_base : Word),
    ((ValidTid caller_tid) = true) → ((ValidCapSlot cslot) = true) → ((c_idx == (cslot * CAP_STRIDE)) = true) → (((c_idx + (3#64)) < (0x40#64)) = true) → ((owner == (mem.ep_caps c_idx)) = true) → ((ep == (mem.ep_caps (c_idx + (1#64)))) = true) → ((packed == (mem.ep_caps (c_idx + (2#64)))) = true) → ((c_tag == (mem.ep_caps (c_idx + (3#64)))) = true) → ((!(c_tag != (compute_ipc_tag owner ep packed))) = true) → ((!((packed &&& CAP_ACTIVE) == (0#64))) = true) → ((!(owner != caller_tid)) = true) → ((!((packed &&& RIGHT_RECV) == (0#64))) = true) → ((!(MAX_ENDPOINTS <= ep)) = true) → ((ep_base == (ep * EP_STRIDE)) = true) → (((ep_base + (3#64)) < (0x10#64)) = true)

/-- [UB_BOUNDS] at 210:27: Index in bounds 'ep_base < 16' for 'endpoints' -/
abbrev ipc_wait_recv_ob_6_Prop : Prop :=
  ∀ (mem : MemState) (caller_tid : Word) (cslot : Word) (c_idx : Word) (owner : Word) (ep : Word) (packed : Word) (c_tag : Word) (ep_base : Word),
    ((ValidTid caller_tid) = true) → ((ValidCapSlot cslot) = true) → ((c_idx == (cslot * CAP_STRIDE)) = true) → (((c_idx + (3#64)) < (0x40#64)) = true) → ((owner == (mem.ep_caps c_idx)) = true) → ((ep == (mem.ep_caps (c_idx + (1#64)))) = true) → ((packed == (mem.ep_caps (c_idx + (2#64)))) = true) → ((c_tag == (mem.ep_caps (c_idx + (3#64)))) = true) → ((!(c_tag != (compute_ipc_tag owner ep packed))) = true) → ((!((packed &&& CAP_ACTIVE) == (0#64))) = true) → ((!(owner != caller_tid)) = true) → ((!((packed &&& RIGHT_RECV) == (0#64))) = true) → ((!(MAX_ENDPOINTS <= ep)) = true) → ((ep_base == (ep * EP_STRIDE)) = true) → (((ep_base + (3#64)) < (0x10#64)) = true) → ((ep_base < (0x10#64)) = true)

/-- [UB_BOUNDS] at 211:26: Index in bounds 'ep_base + 1 < 16' for 'endpoints' -/
abbrev ipc_wait_recv_ob_7_Prop : Prop :=
  ∀ (mem : MemState) (caller_tid : Word) (cslot : Word) (c_idx : Word) (owner : Word) (ep : Word) (packed : Word) (c_tag : Word) (ep_base : Word) (waiter : Word),
    ((ValidTid caller_tid) = true) → ((ValidCapSlot cslot) = true) → ((c_idx == (cslot * CAP_STRIDE)) = true) → (((c_idx + (3#64)) < (0x40#64)) = true) → ((owner == (mem.ep_caps c_idx)) = true) → ((ep == (mem.ep_caps (c_idx + (1#64)))) = true) → ((packed == (mem.ep_caps (c_idx + (2#64)))) = true) → ((c_tag == (mem.ep_caps (c_idx + (3#64)))) = true) → ((!(c_tag != (compute_ipc_tag owner ep packed))) = true) → ((!((packed &&& CAP_ACTIVE) == (0#64))) = true) → ((!(owner != caller_tid)) = true) → ((!((packed &&& RIGHT_RECV) == (0#64))) = true) → ((!(MAX_ENDPOINTS <= ep)) = true) → ((ep_base == (ep * EP_STRIDE)) = true) → (((ep_base + (3#64)) < (0x10#64)) = true) → ((waiter == (mem.endpoints ep_base)) = true) → (((ep_base + (1#64)) < (0x10#64)) = true)

/-- [UB_BOUNDS] at 212:25: Index in bounds 'ep_base + 2 < 16' for 'endpoints' -/
abbrev ipc_wait_recv_ob_8_Prop : Prop :=
  ∀ (mem : MemState) (caller_tid : Word) (cslot : Word) (c_idx : Word) (owner : Word) (ep : Word) (packed : Word) (c_tag : Word) (ep_base : Word) (waiter : Word) (count : Word),
    ((ValidTid caller_tid) = true) → ((ValidCapSlot cslot) = true) → ((c_idx == (cslot * CAP_STRIDE)) = true) → (((c_idx + (3#64)) < (0x40#64)) = true) → ((owner == (mem.ep_caps c_idx)) = true) → ((ep == (mem.ep_caps (c_idx + (1#64)))) = true) → ((packed == (mem.ep_caps (c_idx + (2#64)))) = true) → ((c_tag == (mem.ep_caps (c_idx + (3#64)))) = true) → ((!(c_tag != (compute_ipc_tag owner ep packed))) = true) → ((!((packed &&& CAP_ACTIVE) == (0#64))) = true) → ((!(owner != caller_tid)) = true) → ((!((packed &&& RIGHT_RECV) == (0#64))) = true) → ((!(MAX_ENDPOINTS <= ep)) = true) → ((ep_base == (ep * EP_STRIDE)) = true) → (((ep_base + (3#64)) < (0x10#64)) = true) → ((waiter == (mem.endpoints ep_base)) = true) → ((count == (mem.endpoints (ep_base + (1#64)))) = true) → (((ep_base + (2#64)) < (0x10#64)) = true)

/-- [UB_BOUNDS] at 213:27: Index in bounds 'ep_base + 3 < 16' for 'endpoints' -/
abbrev ipc_wait_recv_ob_9_Prop : Prop :=
  ∀ (mem : MemState) (caller_tid : Word) (cslot : Word) (c_idx : Word) (owner : Word) (ep : Word) (packed : Word) (c_tag : Word) (ep_base : Word) (waiter : Word) (count : Word) (resv : Word),
    ((ValidTid caller_tid) = true) → ((ValidCapSlot cslot) = true) → ((c_idx == (cslot * CAP_STRIDE)) = true) → (((c_idx + (3#64)) < (0x40#64)) = true) → ((owner == (mem.ep_caps c_idx)) = true) → ((ep == (mem.ep_caps (c_idx + (1#64)))) = true) → ((packed == (mem.ep_caps (c_idx + (2#64)))) = true) → ((c_tag == (mem.ep_caps (c_idx + (3#64)))) = true) → ((!(c_tag != (compute_ipc_tag owner ep packed))) = true) → ((!((packed &&& CAP_ACTIVE) == (0#64))) = true) → ((!(owner != caller_tid)) = true) → ((!((packed &&& RIGHT_RECV) == (0#64))) = true) → ((!(MAX_ENDPOINTS <= ep)) = true) → ((ep_base == (ep * EP_STRIDE)) = true) → (((ep_base + (3#64)) < (0x10#64)) = true) → ((waiter == (mem.endpoints ep_base)) = true) → ((count == (mem.endpoints (ep_base + (1#64)))) = true) → ((resv == (mem.endpoints (ep_base + (2#64)))) = true) → (((ep_base + (3#64)) < (0x10#64)) = true)

/-- [INTERNAL_MUST] at 223:5: Assertion 'must(tcb_base < 32)' -/
abbrev ipc_wait_recv_ob_10_Prop : Prop :=
  ∀ (mem : MemState) (caller_tid : Word) (cslot : Word) (c_idx : Word) (owner : Word) (ep : Word) (packed : Word) (c_tag : Word) (ep_base : Word) (waiter : Word) (count : Word) (resv : Word) (ep_tag : Word) (tcb_base : Word),
    ((ValidTid caller_tid) = true) → ((ValidCapSlot cslot) = true) → ((c_idx == (cslot * CAP_STRIDE)) = true) → (((c_idx + (3#64)) < (0x40#64)) = true) → ((owner == (mem.ep_caps c_idx)) = true) → ((ep == (mem.ep_caps (c_idx + (1#64)))) = true) → ((packed == (mem.ep_caps (c_idx + (2#64)))) = true) → ((c_tag == (mem.ep_caps (c_idx + (3#64)))) = true) → ((!(c_tag != (compute_ipc_tag owner ep packed))) = true) → ((!((packed &&& CAP_ACTIVE) == (0#64))) = true) → ((!(owner != caller_tid)) = true) → ((!((packed &&& RIGHT_RECV) == (0#64))) = true) → ((!(MAX_ENDPOINTS <= ep)) = true) → ((ep_base == (ep * EP_STRIDE)) = true) → (((ep_base + (3#64)) < (0x10#64)) = true) → ((waiter == (mem.endpoints ep_base)) = true) → ((count == (mem.endpoints (ep_base + (1#64)))) = true) → ((resv == (mem.endpoints (ep_base + (2#64)))) = true) → ((ep_tag == (mem.endpoints (ep_base + (3#64)))) = true) → ((!(ep_tag != (compute_ipc_tag waiter count resv))) = true) → ((!(waiter != NO_THREAD)) = true) → ((tcb_base == (caller_tid * TCB_STRIDE)) = true) → ((tcb_base < (0x20#64)) = true)

/-- [UB_BOUNDS] at 224:17: Index in bounds 'tcb_base < 32' for 'tcb_table' -/
abbrev ipc_wait_recv_ob_11_Prop : Prop :=
  ∀ (mem : MemState) (caller_tid : Word) (cslot : Word) (c_idx : Word) (owner : Word) (ep : Word) (packed : Word) (c_tag : Word) (ep_base : Word) (waiter : Word) (count : Word) (resv : Word) (ep_tag : Word) (tcb_base : Word),
    ((ValidTid caller_tid) = true) → ((ValidCapSlot cslot) = true) → ((c_idx == (cslot * CAP_STRIDE)) = true) → (((c_idx + (3#64)) < (0x40#64)) = true) → ((owner == (mem.ep_caps c_idx)) = true) → ((ep == (mem.ep_caps (c_idx + (1#64)))) = true) → ((packed == (mem.ep_caps (c_idx + (2#64)))) = true) → ((c_tag == (mem.ep_caps (c_idx + (3#64)))) = true) → ((!(c_tag != (compute_ipc_tag owner ep packed))) = true) → ((!((packed &&& CAP_ACTIVE) == (0#64))) = true) → ((!(owner != caller_tid)) = true) → ((!((packed &&& RIGHT_RECV) == (0#64))) = true) → ((!(MAX_ENDPOINTS <= ep)) = true) → ((ep_base == (ep * EP_STRIDE)) = true) → (((ep_base + (3#64)) < (0x10#64)) = true) → ((waiter == (mem.endpoints ep_base)) = true) → ((count == (mem.endpoints (ep_base + (1#64)))) = true) → ((resv == (mem.endpoints (ep_base + (2#64)))) = true) → ((ep_tag == (mem.endpoints (ep_base + (3#64)))) = true) → ((!(ep_tag != (compute_ipc_tag waiter count resv))) = true) → ((!(waiter != NO_THREAD)) = true) → ((tcb_base == (caller_tid * TCB_STRIDE)) = true) → ((tcb_base < (0x20#64)) = true) → ((tcb_base < (0x20#64)) = true)

/-- [UB_BOUNDS] at 228:29: Index in bounds 'tcb_base < 32' for 'tcb_table' -/
abbrev ipc_wait_recv_ob_12_Prop : Prop :=
  ∀ (mem : MemState) (caller_tid : Word) (cslot : Word) (c_idx : Word) (owner : Word) (ep : Word) (packed : Word) (c_tag : Word) (ep_base : Word) (waiter : Word) (count : Word) (resv : Word) (ep_tag : Word) (tcb_base : Word),
    ((ValidTid caller_tid) = true) → ((ValidCapSlot cslot) = true) → ((c_idx == (cslot * CAP_STRIDE)) = true) → (((c_idx + (3#64)) < (0x40#64)) = true) → ((owner == (mem.ep_caps c_idx)) = true) → ((ep == (mem.ep_caps (c_idx + (1#64)))) = true) → ((packed == (mem.ep_caps (c_idx + (2#64)))) = true) → ((c_tag == (mem.ep_caps (c_idx + (3#64)))) = true) → ((!(c_tag != (compute_ipc_tag owner ep packed))) = true) → ((!((packed &&& CAP_ACTIVE) == (0#64))) = true) → ((!(owner != caller_tid)) = true) → ((!((packed &&& RIGHT_RECV) == (0#64))) = true) → ((!(MAX_ENDPOINTS <= ep)) = true) → ((ep_base == (ep * EP_STRIDE)) = true) → (((ep_base + (3#64)) < (0x10#64)) = true) → ((waiter == (mem.endpoints ep_base)) = true) → ((count == (mem.endpoints (ep_base + (1#64)))) = true) → ((resv == (mem.endpoints (ep_base + (2#64)))) = true) → ((ep_tag == (mem.endpoints (ep_base + (3#64)))) = true) → ((!(ep_tag != (compute_ipc_tag waiter count resv))) = true) → ((!(waiter != NO_THREAD)) = true) → ((tcb_base == (caller_tid * TCB_STRIDE)) = true) → ((tcb_base < (0x20#64)) = true) → ((!((mem.tcb_table tcb_base) != THREAD_READY)) = true) → ((tcb_base < (0x20#64)) = true)

/-- [UB_BOUNDS] at 230:14: Index in bounds 'ep_base < 16' for 'endpoints' -/
abbrev ipc_wait_recv_ob_13_Prop : Prop :=
  ∀ (caller_tid : Word) (cslot : Word) (c_idx : Word) (owner : Word) (ep : Word) (packed : Word) (c_tag : Word) (ep_base : Word) (waiter : Word) (count : Word) (resv : Word) (ep_tag : Word) (tcb_base : Word) (new_ep_tag : Word),
    ((ValidTid caller_tid) = true) → ((ValidCapSlot cslot) = true) → ((c_idx == (cslot * CAP_STRIDE)) = true) → (((c_idx + (3#64)) < (0x40#64)) = true) → ((!(c_tag != (compute_ipc_tag owner ep packed))) = true) → ((!((packed &&& CAP_ACTIVE) == (0#64))) = true) → ((!(owner != caller_tid)) = true) → ((!((packed &&& RIGHT_RECV) == (0#64))) = true) → ((!(MAX_ENDPOINTS <= ep)) = true) → ((ep_base == (ep * EP_STRIDE)) = true) → (((ep_base + (3#64)) < (0x10#64)) = true) → ((!(ep_tag != (compute_ipc_tag waiter count resv))) = true) → ((!(waiter != NO_THREAD)) = true) → ((tcb_base == (caller_tid * TCB_STRIDE)) = true) → ((tcb_base < (0x20#64)) = true) → ((new_ep_tag == (compute_ipc_tag caller_tid count resv)) = true) → ((ep_base < (0x10#64)) = true)

/-- [UB_BOUNDS] at 231:14: Index in bounds 'ep_base + 3 < 16' for 'endpoints' -/
abbrev ipc_wait_recv_ob_14_Prop : Prop :=
  ∀ (caller_tid : Word) (cslot : Word) (c_idx : Word) (owner : Word) (ep : Word) (packed : Word) (c_tag : Word) (ep_base : Word) (waiter : Word) (count : Word) (resv : Word) (ep_tag : Word) (tcb_base : Word) (new_ep_tag : Word),
    ((ValidTid caller_tid) = true) → ((ValidCapSlot cslot) = true) → ((c_idx == (cslot * CAP_STRIDE)) = true) → (((c_idx + (3#64)) < (0x40#64)) = true) → ((!(c_tag != (compute_ipc_tag owner ep packed))) = true) → ((!((packed &&& CAP_ACTIVE) == (0#64))) = true) → ((!(owner != caller_tid)) = true) → ((!((packed &&& RIGHT_RECV) == (0#64))) = true) → ((!(MAX_ENDPOINTS <= ep)) = true) → ((ep_base == (ep * EP_STRIDE)) = true) → (((ep_base + (3#64)) < (0x10#64)) = true) → ((!(ep_tag != (compute_ipc_tag waiter count resv))) = true) → ((!(waiter != NO_THREAD)) = true) → ((tcb_base == (caller_tid * TCB_STRIDE)) = true) → ((tcb_base < (0x20#64)) = true) → ((new_ep_tag == (compute_ipc_tag caller_tid count resv)) = true) → (((ep_base + (3#64)) < (0x10#64)) = true)

/-- [INTERNAL_MUST] at 237:5: Assertion 'must(c_idx + 3 < 64)' -/
abbrev ipc_send_sync_ob_0_Prop : Prop :=
  ∀ (caller_tid : Word) (cslot : Word) (c_idx : Word),
    ((ValidTid caller_tid) = true) → ((ValidCapSlot cslot) = true) → ((c_idx == (cslot * CAP_STRIDE)) = true) → (((c_idx + (3#64)) < (0x40#64)) = true)

/-- [UB_BOUNDS] at 239:24: Index in bounds 'c_idx < 64' for 'ep_caps' -/
abbrev ipc_send_sync_ob_1_Prop : Prop :=
  ∀ (caller_tid : Word) (cslot : Word) (c_idx : Word),
    ((ValidTid caller_tid) = true) → ((ValidCapSlot cslot) = true) → ((c_idx == (cslot * CAP_STRIDE)) = true) → (((c_idx + (3#64)) < (0x40#64)) = true) → ((c_idx < (0x40#64)) = true)

/-- [UB_BOUNDS] at 240:21: Index in bounds 'c_idx + 1 < 64' for 'ep_caps' -/
abbrev ipc_send_sync_ob_2_Prop : Prop :=
  ∀ (mem : MemState) (caller_tid : Word) (cslot : Word) (c_idx : Word) (owner : Word),
    ((ValidTid caller_tid) = true) → ((ValidCapSlot cslot) = true) → ((c_idx == (cslot * CAP_STRIDE)) = true) → (((c_idx + (3#64)) < (0x40#64)) = true) → ((owner == (mem.ep_caps c_idx)) = true) → (((c_idx + (1#64)) < (0x40#64)) = true)

/-- [UB_BOUNDS] at 241:25: Index in bounds 'c_idx + 2 < 64' for 'ep_caps' -/
abbrev ipc_send_sync_ob_3_Prop : Prop :=
  ∀ (mem : MemState) (caller_tid : Word) (cslot : Word) (c_idx : Word) (owner : Word) (ep : Word),
    ((ValidTid caller_tid) = true) → ((ValidCapSlot cslot) = true) → ((c_idx == (cslot * CAP_STRIDE)) = true) → (((c_idx + (3#64)) < (0x40#64)) = true) → ((owner == (mem.ep_caps c_idx)) = true) → ((ep == (mem.ep_caps (c_idx + (1#64)))) = true) → (((c_idx + (2#64)) < (0x40#64)) = true)

/-- [UB_BOUNDS] at 242:24: Index in bounds 'c_idx + 3 < 64' for 'ep_caps' -/
abbrev ipc_send_sync_ob_4_Prop : Prop :=
  ∀ (mem : MemState) (caller_tid : Word) (cslot : Word) (c_idx : Word) (owner : Word) (ep : Word) (packed : Word),
    ((ValidTid caller_tid) = true) → ((ValidCapSlot cslot) = true) → ((c_idx == (cslot * CAP_STRIDE)) = true) → (((c_idx + (3#64)) < (0x40#64)) = true) → ((owner == (mem.ep_caps c_idx)) = true) → ((ep == (mem.ep_caps (c_idx + (1#64)))) = true) → ((packed == (mem.ep_caps (c_idx + (2#64)))) = true) → (((c_idx + (3#64)) < (0x40#64)) = true)

/-- [INTERNAL_MUST] at 261:5: Assertion 'must(ep_base + 3 < 16)' -/
abbrev ipc_send_sync_ob_5_Prop : Prop :=
  ∀ (mem : MemState) (caller_tid : Word) (cslot : Word) (c_idx : Word) (owner : Word) (ep : Word) (packed : Word) (c_tag : Word) (ep_base : Word),
    ((ValidTid caller_tid) = true) → ((ValidCapSlot cslot) = true) → ((c_idx == (cslot * CAP_STRIDE)) = true) → (((c_idx + (3#64)) < (0x40#64)) = true) → ((owner == (mem.ep_caps c_idx)) = true) → ((ep == (mem.ep_caps (c_idx + (1#64)))) = true) → ((packed == (mem.ep_caps (c_idx + (2#64)))) = true) → ((c_tag == (mem.ep_caps (c_idx + (3#64)))) = true) → ((!(c_tag != (compute_ipc_tag owner ep packed))) = true) → ((!((packed &&& CAP_ACTIVE) == (0#64))) = true) → ((!(owner != caller_tid)) = true) → ((!((packed &&& RIGHT_SEND) == (0#64))) = true) → ((!(MAX_ENDPOINTS <= ep)) = true) → ((ep_base == (ep * EP_STRIDE)) = true) → (((ep_base + (3#64)) < (0x10#64)) = true)

/-- [UB_BOUNDS] at 262:29: Index in bounds 'ep_base < 16' for 'endpoints' -/
abbrev ipc_send_sync_ob_6_Prop : Prop :=
  ∀ (mem : MemState) (caller_tid : Word) (cslot : Word) (c_idx : Word) (owner : Word) (ep : Word) (packed : Word) (c_tag : Word) (ep_base : Word),
    ((ValidTid caller_tid) = true) → ((ValidCapSlot cslot) = true) → ((c_idx == (cslot * CAP_STRIDE)) = true) → (((c_idx + (3#64)) < (0x40#64)) = true) → ((owner == (mem.ep_caps c_idx)) = true) → ((ep == (mem.ep_caps (c_idx + (1#64)))) = true) → ((packed == (mem.ep_caps (c_idx + (2#64)))) = true) → ((c_tag == (mem.ep_caps (c_idx + (3#64)))) = true) → ((!(c_tag != (compute_ipc_tag owner ep packed))) = true) → ((!((packed &&& CAP_ACTIVE) == (0#64))) = true) → ((!(owner != caller_tid)) = true) → ((!((packed &&& RIGHT_SEND) == (0#64))) = true) → ((!(MAX_ENDPOINTS <= ep)) = true) → ((ep_base == (ep * EP_STRIDE)) = true) → (((ep_base + (3#64)) < (0x10#64)) = true) → ((ep_base < (0x10#64)) = true)

/-- [UB_BOUNDS] at 263:26: Index in bounds 'ep_base + 1 < 16' for 'endpoints' -/
abbrev ipc_send_sync_ob_7_Prop : Prop :=
  ∀ (mem : MemState) (caller_tid : Word) (cslot : Word) (c_idx : Word) (owner : Word) (ep : Word) (packed : Word) (c_tag : Word) (ep_base : Word) (recv_tid : Word),
    ((ValidTid caller_tid) = true) → ((ValidCapSlot cslot) = true) → ((c_idx == (cslot * CAP_STRIDE)) = true) → (((c_idx + (3#64)) < (0x40#64)) = true) → ((owner == (mem.ep_caps c_idx)) = true) → ((ep == (mem.ep_caps (c_idx + (1#64)))) = true) → ((packed == (mem.ep_caps (c_idx + (2#64)))) = true) → ((c_tag == (mem.ep_caps (c_idx + (3#64)))) = true) → ((!(c_tag != (compute_ipc_tag owner ep packed))) = true) → ((!((packed &&& CAP_ACTIVE) == (0#64))) = true) → ((!(owner != caller_tid)) = true) → ((!((packed &&& RIGHT_SEND) == (0#64))) = true) → ((!(MAX_ENDPOINTS <= ep)) = true) → ((ep_base == (ep * EP_STRIDE)) = true) → (((ep_base + (3#64)) < (0x10#64)) = true) → ((recv_tid == (mem.endpoints ep_base)) = true) → (((ep_base + (1#64)) < (0x10#64)) = true)

/-- [UB_BOUNDS] at 264:25: Index in bounds 'ep_base + 2 < 16' for 'endpoints' -/
abbrev ipc_send_sync_ob_8_Prop : Prop :=
  ∀ (mem : MemState) (caller_tid : Word) (cslot : Word) (c_idx : Word) (owner : Word) (ep : Word) (packed : Word) (c_tag : Word) (ep_base : Word) (recv_tid : Word) (count : Word),
    ((ValidTid caller_tid) = true) → ((ValidCapSlot cslot) = true) → ((c_idx == (cslot * CAP_STRIDE)) = true) → (((c_idx + (3#64)) < (0x40#64)) = true) → ((owner == (mem.ep_caps c_idx)) = true) → ((ep == (mem.ep_caps (c_idx + (1#64)))) = true) → ((packed == (mem.ep_caps (c_idx + (2#64)))) = true) → ((c_tag == (mem.ep_caps (c_idx + (3#64)))) = true) → ((!(c_tag != (compute_ipc_tag owner ep packed))) = true) → ((!((packed &&& CAP_ACTIVE) == (0#64))) = true) → ((!(owner != caller_tid)) = true) → ((!((packed &&& RIGHT_SEND) == (0#64))) = true) → ((!(MAX_ENDPOINTS <= ep)) = true) → ((ep_base == (ep * EP_STRIDE)) = true) → (((ep_base + (3#64)) < (0x10#64)) = true) → ((recv_tid == (mem.endpoints ep_base)) = true) → ((count == (mem.endpoints (ep_base + (1#64)))) = true) → (((ep_base + (2#64)) < (0x10#64)) = true)

/-- [UB_BOUNDS] at 265:27: Index in bounds 'ep_base + 3 < 16' for 'endpoints' -/
abbrev ipc_send_sync_ob_9_Prop : Prop :=
  ∀ (mem : MemState) (caller_tid : Word) (cslot : Word) (c_idx : Word) (owner : Word) (ep : Word) (packed : Word) (c_tag : Word) (ep_base : Word) (recv_tid : Word) (count : Word) (resv : Word),
    ((ValidTid caller_tid) = true) → ((ValidCapSlot cslot) = true) → ((c_idx == (cslot * CAP_STRIDE)) = true) → (((c_idx + (3#64)) < (0x40#64)) = true) → ((owner == (mem.ep_caps c_idx)) = true) → ((ep == (mem.ep_caps (c_idx + (1#64)))) = true) → ((packed == (mem.ep_caps (c_idx + (2#64)))) = true) → ((c_tag == (mem.ep_caps (c_idx + (3#64)))) = true) → ((!(c_tag != (compute_ipc_tag owner ep packed))) = true) → ((!((packed &&& CAP_ACTIVE) == (0#64))) = true) → ((!(owner != caller_tid)) = true) → ((!((packed &&& RIGHT_SEND) == (0#64))) = true) → ((!(MAX_ENDPOINTS <= ep)) = true) → ((ep_base == (ep * EP_STRIDE)) = true) → (((ep_base + (3#64)) < (0x10#64)) = true) → ((recv_tid == (mem.endpoints ep_base)) = true) → ((count == (mem.endpoints (ep_base + (1#64)))) = true) → ((resv == (mem.endpoints (ep_base + (2#64)))) = true) → (((ep_base + (3#64)) < (0x10#64)) = true)

/-- [INTERNAL_MUST] at 281:5: Assertion 'must(recv_base + 3 < 32)' -/
abbrev ipc_send_sync_ob_10_Prop : Prop :=
  ∀ (mem : MemState) (caller_tid : Word) (cslot : Word) (c_idx : Word) (owner : Word) (ep : Word) (packed : Word) (c_tag : Word) (ep_base : Word) (recv_tid : Word) (count : Word) (resv : Word) (ep_tag : Word) (recv_base : Word),
    ((ValidTid caller_tid) = true) → ((ValidCapSlot cslot) = true) → ((c_idx == (cslot * CAP_STRIDE)) = true) → (((c_idx + (3#64)) < (0x40#64)) = true) → ((owner == (mem.ep_caps c_idx)) = true) → ((ep == (mem.ep_caps (c_idx + (1#64)))) = true) → ((packed == (mem.ep_caps (c_idx + (2#64)))) = true) → ((c_tag == (mem.ep_caps (c_idx + (3#64)))) = true) → ((!(c_tag != (compute_ipc_tag owner ep packed))) = true) → ((!((packed &&& CAP_ACTIVE) == (0#64))) = true) → ((!(owner != caller_tid)) = true) → ((!((packed &&& RIGHT_SEND) == (0#64))) = true) → ((!(MAX_ENDPOINTS <= ep)) = true) → ((ep_base == (ep * EP_STRIDE)) = true) → (((ep_base + (3#64)) < (0x10#64)) = true) → ((recv_tid == (mem.endpoints ep_base)) = true) → ((count == (mem.endpoints (ep_base + (1#64)))) = true) → ((resv == (mem.endpoints (ep_base + (2#64)))) = true) → ((ep_tag == (mem.endpoints (ep_base + (3#64)))) = true) → ((!(ep_tag != (compute_ipc_tag recv_tid count resv))) = true) → ((!(recv_tid == NO_THREAD)) = true) → ((!(MAX_THREADS <= recv_tid)) = true) → ((!(recv_tid == caller_tid)) = true) → ((recv_base == (recv_tid * TCB_STRIDE)) = true) → (((recv_base + (3#64)) < (0x20#64)) = true)

/-- [UB_BOUNDS] at 282:17: Index in bounds 'recv_base < 32' for 'tcb_table' -/
abbrev ipc_send_sync_ob_11_Prop : Prop :=
  ∀ (mem : MemState) (caller_tid : Word) (cslot : Word) (c_idx : Word) (owner : Word) (ep : Word) (packed : Word) (c_tag : Word) (ep_base : Word) (recv_tid : Word) (count : Word) (resv : Word) (ep_tag : Word) (recv_base : Word),
    ((ValidTid caller_tid) = true) → ((ValidCapSlot cslot) = true) → ((c_idx == (cslot * CAP_STRIDE)) = true) → (((c_idx + (3#64)) < (0x40#64)) = true) → ((owner == (mem.ep_caps c_idx)) = true) → ((ep == (mem.ep_caps (c_idx + (1#64)))) = true) → ((packed == (mem.ep_caps (c_idx + (2#64)))) = true) → ((c_tag == (mem.ep_caps (c_idx + (3#64)))) = true) → ((!(c_tag != (compute_ipc_tag owner ep packed))) = true) → ((!((packed &&& CAP_ACTIVE) == (0#64))) = true) → ((!(owner != caller_tid)) = true) → ((!((packed &&& RIGHT_SEND) == (0#64))) = true) → ((!(MAX_ENDPOINTS <= ep)) = true) → ((ep_base == (ep * EP_STRIDE)) = true) → (((ep_base + (3#64)) < (0x10#64)) = true) → ((recv_tid == (mem.endpoints ep_base)) = true) → ((count == (mem.endpoints (ep_base + (1#64)))) = true) → ((resv == (mem.endpoints (ep_base + (2#64)))) = true) → ((ep_tag == (mem.endpoints (ep_base + (3#64)))) = true) → ((!(ep_tag != (compute_ipc_tag recv_tid count resv))) = true) → ((!(recv_tid == NO_THREAD)) = true) → ((!(MAX_THREADS <= recv_tid)) = true) → ((!(recv_tid == caller_tid)) = true) → ((recv_base == (recv_tid * TCB_STRIDE)) = true) → (((recv_base + (3#64)) < (0x20#64)) = true) → ((recv_base < (0x20#64)) = true)

/-- [UB_SHIFT] at 287:31: Shift amount < 64 in 'packed >> 16' -/
abbrev ipc_send_sync_ob_12_Prop : Prop :=
  ∀ (mem : MemState) (caller_tid : Word) (cslot : Word) (c_idx : Word) (owner : Word) (ep : Word) (packed : Word) (c_tag : Word) (ep_base : Word) (recv_tid : Word) (count : Word) (resv : Word) (ep_tag : Word) (recv_base : Word),
    ((ValidTid caller_tid) = true) → ((ValidCapSlot cslot) = true) → ((c_idx == (cslot * CAP_STRIDE)) = true) → (((c_idx + (3#64)) < (0x40#64)) = true) → ((owner == (mem.ep_caps c_idx)) = true) → ((ep == (mem.ep_caps (c_idx + (1#64)))) = true) → ((packed == (mem.ep_caps (c_idx + (2#64)))) = true) → ((c_tag == (mem.ep_caps (c_idx + (3#64)))) = true) → ((!(c_tag != (compute_ipc_tag owner ep packed))) = true) → ((!((packed &&& CAP_ACTIVE) == (0#64))) = true) → ((!(owner != caller_tid)) = true) → ((!((packed &&& RIGHT_SEND) == (0#64))) = true) → ((!(MAX_ENDPOINTS <= ep)) = true) → ((ep_base == (ep * EP_STRIDE)) = true) → (((ep_base + (3#64)) < (0x10#64)) = true) → ((recv_tid == (mem.endpoints ep_base)) = true) → ((count == (mem.endpoints (ep_base + (1#64)))) = true) → ((resv == (mem.endpoints (ep_base + (2#64)))) = true) → ((ep_tag == (mem.endpoints (ep_base + (3#64)))) = true) → ((!(ep_tag != (compute_ipc_tag recv_tid count resv))) = true) → ((!(recv_tid == NO_THREAD)) = true) → ((!(MAX_THREADS <= recv_tid)) = true) → ((!(recv_tid == caller_tid)) = true) → ((recv_base == (recv_tid * TCB_STRIDE)) = true) → (((recv_base + (3#64)) < (0x20#64)) = true) → ((!((mem.tcb_table recv_base) != THREAD_BLOCKED_RECV)) = true) → (((0x10#64) < (0x40#64)) = true)

/-- [UB_BOUNDS] at 288:29: Index in bounds 'recv_base + 2 < 32' for 'tcb_table' -/
abbrev ipc_send_sync_ob_13_Prop : Prop :=
  ∀ (mem : MemState) (caller_tid : Word) (cslot : Word) (c_idx : Word) (owner : Word) (ep : Word) (packed : Word) (c_tag : Word) (ep_base : Word) (recv_tid : Word) (count : Word) (resv : Word) (ep_tag : Word) (recv_base : Word) (sender_badge : Word),
    ((ValidTid caller_tid) = true) → ((ValidCapSlot cslot) = true) → ((c_idx == (cslot * CAP_STRIDE)) = true) → (((c_idx + (3#64)) < (0x40#64)) = true) → ((owner == (mem.ep_caps c_idx)) = true) → ((ep == (mem.ep_caps (c_idx + (1#64)))) = true) → ((packed == (mem.ep_caps (c_idx + (2#64)))) = true) → ((c_tag == (mem.ep_caps (c_idx + (3#64)))) = true) → ((!(c_tag != (compute_ipc_tag owner ep packed))) = true) → ((!((packed &&& CAP_ACTIVE) == (0#64))) = true) → ((!(owner != caller_tid)) = true) → ((!((packed &&& RIGHT_SEND) == (0#64))) = true) → ((!(MAX_ENDPOINTS <= ep)) = true) → ((ep_base == (ep * EP_STRIDE)) = true) → (((ep_base + (3#64)) < (0x10#64)) = true) → ((recv_tid == (mem.endpoints ep_base)) = true) → ((count == (mem.endpoints (ep_base + (1#64)))) = true) → ((resv == (mem.endpoints (ep_base + (2#64)))) = true) → ((ep_tag == (mem.endpoints (ep_base + (3#64)))) = true) → ((!(ep_tag != (compute_ipc_tag recv_tid count resv))) = true) → ((!(recv_tid == NO_THREAD)) = true) → ((!(MAX_THREADS <= recv_tid)) = true) → ((!(recv_tid == caller_tid)) = true) → ((recv_base == (recv_tid * TCB_STRIDE)) = true) → (((recv_base + (3#64)) < (0x20#64)) = true) → ((!((mem.tcb_table recv_base) != THREAD_BLOCKED_RECV)) = true) → ((sender_badge == (packed >>> (0x10#64))) = true) → (((recv_base + (2#64)) < (0x20#64)) = true)

/-- [UB_BOUNDS] at 289:29: Index in bounds 'recv_base + 3 < 32' for 'tcb_table' -/
abbrev ipc_send_sync_ob_14_Prop : Prop :=
  ∀ (caller_tid : Word) (cslot : Word) (c_idx : Word) (owner : Word) (ep : Word) (packed : Word) (c_tag : Word) (ep_base : Word) (recv_tid : Word) (count : Word) (resv : Word) (ep_tag : Word) (recv_base : Word) (sender_badge : Word),
    ((ValidTid caller_tid) = true) → ((ValidCapSlot cslot) = true) → ((c_idx == (cslot * CAP_STRIDE)) = true) → (((c_idx + (3#64)) < (0x40#64)) = true) → ((!(c_tag != (compute_ipc_tag owner ep packed))) = true) → ((!((packed &&& CAP_ACTIVE) == (0#64))) = true) → ((!(owner != caller_tid)) = true) → ((!((packed &&& RIGHT_SEND) == (0#64))) = true) → ((!(MAX_ENDPOINTS <= ep)) = true) → ((ep_base == (ep * EP_STRIDE)) = true) → (((ep_base + (3#64)) < (0x10#64)) = true) → ((!(ep_tag != (compute_ipc_tag recv_tid count resv))) = true) → ((!(recv_tid == NO_THREAD)) = true) → ((!(MAX_THREADS <= recv_tid)) = true) → ((!(recv_tid == caller_tid)) = true) → ((recv_base == (recv_tid * TCB_STRIDE)) = true) → (((recv_base + (3#64)) < (0x20#64)) = true) → ((sender_badge == (packed >>> (0x10#64))) = true) → (((recv_base + (3#64)) < (0x20#64)) = true)

/-- [UB_BOUNDS] at 290:29: Index in bounds 'recv_base < 32' for 'tcb_table' -/
abbrev ipc_send_sync_ob_15_Prop : Prop :=
  ∀ (caller_tid : Word) (cslot : Word) (c_idx : Word) (owner : Word) (ep : Word) (packed : Word) (c_tag : Word) (ep_base : Word) (recv_tid : Word) (count : Word) (resv : Word) (ep_tag : Word) (recv_base : Word) (sender_badge : Word),
    ((ValidTid caller_tid) = true) → ((ValidCapSlot cslot) = true) → ((c_idx == (cslot * CAP_STRIDE)) = true) → (((c_idx + (3#64)) < (0x40#64)) = true) → ((!(c_tag != (compute_ipc_tag owner ep packed))) = true) → ((!((packed &&& CAP_ACTIVE) == (0#64))) = true) → ((!(owner != caller_tid)) = true) → ((!((packed &&& RIGHT_SEND) == (0#64))) = true) → ((!(MAX_ENDPOINTS <= ep)) = true) → ((ep_base == (ep * EP_STRIDE)) = true) → (((ep_base + (3#64)) < (0x10#64)) = true) → ((!(ep_tag != (compute_ipc_tag recv_tid count resv))) = true) → ((!(recv_tid == NO_THREAD)) = true) → ((!(MAX_THREADS <= recv_tid)) = true) → ((!(recv_tid == caller_tid)) = true) → ((recv_base == (recv_tid * TCB_STRIDE)) = true) → (((recv_base + (3#64)) < (0x20#64)) = true) → ((sender_badge == (packed >>> (0x10#64))) = true) → ((recv_base < (0x20#64)) = true)

/-- [UB_BOUNDS] at 294:14: Index in bounds 'ep_base < 16' for 'endpoints' -/
abbrev ipc_send_sync_ob_16_Prop : Prop :=
  ∀ (caller_tid : Word) (cslot : Word) (c_idx : Word) (owner : Word) (ep : Word) (packed : Word) (c_tag : Word) (ep_base : Word) (recv_tid : Word) (count : Word) (resv : Word) (ep_tag : Word) (recv_base : Word) (sender_badge : Word) (next_count : Word) (new_ep_tag : Word),
    ((ValidTid caller_tid) = true) → ((ValidCapSlot cslot) = true) → ((c_idx == (cslot * CAP_STRIDE)) = true) → (((c_idx + (3#64)) < (0x40#64)) = true) → ((!(c_tag != (compute_ipc_tag owner ep packed))) = true) → ((!((packed &&& CAP_ACTIVE) == (0#64))) = true) → ((!(owner != caller_tid)) = true) → ((!((packed &&& RIGHT_SEND) == (0#64))) = true) → ((!(MAX_ENDPOINTS <= ep)) = true) → ((ep_base == (ep * EP_STRIDE)) = true) → (((ep_base + (3#64)) < (0x10#64)) = true) → ((!(ep_tag != (compute_ipc_tag recv_tid count resv))) = true) → ((!(recv_tid == NO_THREAD)) = true) → ((!(MAX_THREADS <= recv_tid)) = true) → ((!(recv_tid == caller_tid)) = true) → ((recv_base == (recv_tid * TCB_STRIDE)) = true) → (((recv_base + (3#64)) < (0x20#64)) = true) → ((sender_badge == (packed >>> (0x10#64))) = true) → ((next_count == (count + (1#64))) = true) → ((new_ep_tag == (compute_ipc_tag NO_THREAD next_count resv)) = true) → ((ep_base < (0x10#64)) = true)

/-- [UB_BOUNDS] at 295:14: Index in bounds 'ep_base + 1 < 16' for 'endpoints' -/
abbrev ipc_send_sync_ob_17_Prop : Prop :=
  ∀ (caller_tid : Word) (cslot : Word) (c_idx : Word) (owner : Word) (ep : Word) (packed : Word) (c_tag : Word) (ep_base : Word) (recv_tid : Word) (count : Word) (resv : Word) (ep_tag : Word) (recv_base : Word) (sender_badge : Word) (next_count : Word) (new_ep_tag : Word),
    ((ValidTid caller_tid) = true) → ((ValidCapSlot cslot) = true) → ((c_idx == (cslot * CAP_STRIDE)) = true) → (((c_idx + (3#64)) < (0x40#64)) = true) → ((!(c_tag != (compute_ipc_tag owner ep packed))) = true) → ((!((packed &&& CAP_ACTIVE) == (0#64))) = true) → ((!(owner != caller_tid)) = true) → ((!((packed &&& RIGHT_SEND) == (0#64))) = true) → ((!(MAX_ENDPOINTS <= ep)) = true) → ((ep_base == (ep * EP_STRIDE)) = true) → (((ep_base + (3#64)) < (0x10#64)) = true) → ((!(ep_tag != (compute_ipc_tag recv_tid count resv))) = true) → ((!(recv_tid == NO_THREAD)) = true) → ((!(MAX_THREADS <= recv_tid)) = true) → ((!(recv_tid == caller_tid)) = true) → ((recv_base == (recv_tid * TCB_STRIDE)) = true) → (((recv_base + (3#64)) < (0x20#64)) = true) → ((sender_badge == (packed >>> (0x10#64))) = true) → ((next_count == (count + (1#64))) = true) → ((new_ep_tag == (compute_ipc_tag NO_THREAD next_count resv)) = true) → (((ep_base + (1#64)) < (0x10#64)) = true)

/-- [UB_BOUNDS] at 296:14: Index in bounds 'ep_base + 3 < 16' for 'endpoints' -/
abbrev ipc_send_sync_ob_18_Prop : Prop :=
  ∀ (caller_tid : Word) (cslot : Word) (c_idx : Word) (owner : Word) (ep : Word) (packed : Word) (c_tag : Word) (ep_base : Word) (recv_tid : Word) (count : Word) (resv : Word) (ep_tag : Word) (recv_base : Word) (sender_badge : Word) (next_count : Word) (new_ep_tag : Word),
    ((ValidTid caller_tid) = true) → ((ValidCapSlot cslot) = true) → ((c_idx == (cslot * CAP_STRIDE)) = true) → (((c_idx + (3#64)) < (0x40#64)) = true) → ((!(c_tag != (compute_ipc_tag owner ep packed))) = true) → ((!((packed &&& CAP_ACTIVE) == (0#64))) = true) → ((!(owner != caller_tid)) = true) → ((!((packed &&& RIGHT_SEND) == (0#64))) = true) → ((!(MAX_ENDPOINTS <= ep)) = true) → ((ep_base == (ep * EP_STRIDE)) = true) → (((ep_base + (3#64)) < (0x10#64)) = true) → ((!(ep_tag != (compute_ipc_tag recv_tid count resv))) = true) → ((!(recv_tid == NO_THREAD)) = true) → ((!(MAX_THREADS <= recv_tid)) = true) → ((!(recv_tid == caller_tid)) = true) → ((recv_base == (recv_tid * TCB_STRIDE)) = true) → (((recv_base + (3#64)) < (0x20#64)) = true) → ((sender_badge == (packed >>> (0x10#64))) = true) → ((next_count == (count + (1#64))) = true) → ((new_ep_tag == (compute_ipc_tag NO_THREAD next_count resv)) = true) → (((ep_base + (3#64)) < (0x10#64)) = true)

/-- [LOOP_INV_INIT] at 303:47: Loop invariant holds on entry: 'step >= 1' -/
abbrev schedule_next_ready_ob_0_Prop : Prop :=
  ∀ (current_tid : Word) (step : Word),
    ((ValidTid current_tid) = true) → ((step == (1#64)) = true) → (((1#64) <= step) = true)

/-- [LOOP_INV_INIT] at 303:58: Loop invariant holds on entry: 'step <= MAX_THREADS + 1' -/
abbrev schedule_next_ready_ob_1_Prop : Prop :=
  ∀ (current_tid : Word) (step : Word),
    ((ValidTid current_tid) = true) → ((step == (1#64)) = true) → ((step <= (MAX_THREADS + (1#64))) = true)

/-- [UB_DIV] at 304:41: Divisor nonzero in '(current_tid + step) % MAX_THREADS' -/
abbrev schedule_next_ready_ob_2_Prop : Prop :=
  ∀ (current_tid : Word) (step : Word),
    ((ValidTid current_tid) = true) → (((1#64) <= step) = true) → ((step <= (MAX_THREADS + (1#64))) = true) → ((step <= MAX_THREADS) = true) → ((MAX_THREADS != (0#64)) = true)

/-- [INTERNAL_MUST] at 305:9: Assertion 'must(cand < MAX_THREADS)' -/
abbrev schedule_next_ready_ob_3_Prop : Prop :=
  ∀ (current_tid : Word) (step : Word) (cand : Word),
    ((ValidTid current_tid) = true) → (((1#64) <= step) = true) → ((step <= (MAX_THREADS + (1#64))) = true) → ((step <= MAX_THREADS) = true) → ((cand == ((current_tid + step) % MAX_THREADS)) = true) → ((cand < MAX_THREADS) = true)

/-- [INTERNAL_MUST] at 307:9: Assertion 'must(tcb_base < 32)' -/
abbrev schedule_next_ready_ob_4_Prop : Prop :=
  ∀ (current_tid : Word) (step : Word) (cand : Word) (tcb_base : Word),
    ((ValidTid current_tid) = true) → (((1#64) <= step) = true) → ((step <= (MAX_THREADS + (1#64))) = true) → ((step <= MAX_THREADS) = true) → ((cand == ((current_tid + step) % MAX_THREADS)) = true) → ((cand < MAX_THREADS) = true) → ((tcb_base == (cand * TCB_STRIDE)) = true) → ((tcb_base < (0x20#64)) = true)

/-- [UB_BOUNDS] at 308:21: Index in bounds 'tcb_base < 32' for 'tcb_table' -/
abbrev schedule_next_ready_ob_5_Prop : Prop :=
  ∀ (current_tid : Word) (step : Word) (cand : Word) (tcb_base : Word),
    ((ValidTid current_tid) = true) → (((1#64) <= step) = true) → ((step <= (MAX_THREADS + (1#64))) = true) → ((step <= MAX_THREADS) = true) → ((cand == ((current_tid + step) % MAX_THREADS)) = true) → ((cand < MAX_THREADS) = true) → ((tcb_base == (cand * TCB_STRIDE)) = true) → ((tcb_base < (0x20#64)) = true) → ((tcb_base < (0x20#64)) = true)

/-- [RETURN_POSTCOND] at 309:13: Postcondition 'next_tid < MAX_THREADS || next_tid == NO_THREAD' at return -/
abbrev schedule_next_ready_ob_6_Prop : Prop :=
  ∀ (mem : MemState) (current_tid : Word) (step : Word) (cand : Word) (tcb_base : Word),
    ((ValidTid current_tid) = true) → (((1#64) <= step) = true) → ((step <= (MAX_THREADS + (1#64))) = true) → ((step <= MAX_THREADS) = true) → ((cand == ((current_tid + step) % MAX_THREADS)) = true) → ((cand < MAX_THREADS) = true) → ((tcb_base == (cand * TCB_STRIDE)) = true) → ((tcb_base < (0x20#64)) = true) → (((mem.tcb_table tcb_base) == THREAD_READY) = true) → (((cand < MAX_THREADS) || (cand == NO_THREAD)) = true)

/-- [RETURN_POSTCOND] at 313:5: Postcondition 'next_tid < MAX_THREADS || next_tid == NO_THREAD' at return -/
abbrev schedule_next_ready_ob_7_Prop : Prop :=
  ∀ (current_tid : Word) (step : Word),
    ((ValidTid current_tid) = true) → (((1#64) <= step) = true) → ((step <= (MAX_THREADS + (1#64))) = true) → ((!(step <= MAX_THREADS)) = true) → (((NO_THREAD < MAX_THREADS) || (NO_THREAD == NO_THREAD)) = true)

/-- Complete module proof gate: every obligation must be inhabited without `sorry`. -/
structure ProofSuite : Prop where
  compute_ipc_tag_ob_0_holds : compute_ipc_tag_ob_0_Prop
  compute_ipc_tag_ob_1_holds : compute_ipc_tag_ob_1_Prop
  compute_ipc_tag_ob_2_holds : compute_ipc_tag_ob_2_Prop
  compute_ipc_tag_ob_3_holds : compute_ipc_tag_ob_3_Prop
  compute_ipc_tag_ob_4_holds : compute_ipc_tag_ob_4_Prop
  compute_ipc_tag_ob_5_holds : compute_ipc_tag_ob_5_Prop
  init_endpoint_ob_0_holds : init_endpoint_ob_0_Prop
  init_endpoint_ob_1_holds : init_endpoint_ob_1_Prop
  init_endpoint_ob_2_holds : init_endpoint_ob_2_Prop
  init_endpoint_ob_3_holds : init_endpoint_ob_3_Prop
  init_endpoint_ob_4_holds : init_endpoint_ob_4_Prop
  spawn_thread_ob_0_holds : spawn_thread_ob_0_Prop
  spawn_thread_ob_1_holds : spawn_thread_ob_1_Prop
  spawn_thread_ob_2_holds : spawn_thread_ob_2_Prop
  spawn_thread_ob_3_holds : spawn_thread_ob_3_Prop
  spawn_thread_ob_4_holds : spawn_thread_ob_4_Prop
  read_thread_state_ob_0_holds : read_thread_state_ob_0_Prop
  read_thread_state_ob_1_holds : read_thread_state_ob_1_Prop
  read_thread_msg_ob_0_holds : read_thread_msg_ob_0_Prop
  read_thread_msg_ob_1_holds : read_thread_msg_ob_1_Prop
  read_thread_badge_ob_0_holds : read_thread_badge_ob_0_Prop
  read_thread_badge_ob_1_holds : read_thread_badge_ob_1_Prop
  mint_ep_cap_ob_0_holds : mint_ep_cap_ob_0_Prop
  mint_ep_cap_ob_1_holds : mint_ep_cap_ob_1_Prop
  mint_ep_cap_ob_2_holds : mint_ep_cap_ob_2_Prop
  mint_ep_cap_ob_3_holds : mint_ep_cap_ob_3_Prop
  mint_ep_cap_ob_4_holds : mint_ep_cap_ob_4_Prop
  mint_ep_cap_ob_5_holds : mint_ep_cap_ob_5_Prop
  derive_ep_cap_ob_0_holds : derive_ep_cap_ob_0_Prop
  derive_ep_cap_ob_1_holds : derive_ep_cap_ob_1_Prop
  derive_ep_cap_ob_2_holds : derive_ep_cap_ob_2_Prop
  derive_ep_cap_ob_3_holds : derive_ep_cap_ob_3_Prop
  derive_ep_cap_ob_4_holds : derive_ep_cap_ob_4_Prop
  derive_ep_cap_ob_5_holds : derive_ep_cap_ob_5_Prop
  derive_ep_cap_ob_6_holds : derive_ep_cap_ob_6_Prop
  derive_ep_cap_ob_7_holds : derive_ep_cap_ob_7_Prop
  derive_ep_cap_ob_8_holds : derive_ep_cap_ob_8_Prop
  derive_ep_cap_ob_9_holds : derive_ep_cap_ob_9_Prop
  derive_ep_cap_ob_10_holds : derive_ep_cap_ob_10_Prop
  derive_ep_cap_ob_11_holds : derive_ep_cap_ob_11_Prop
  derive_ep_cap_ob_12_holds : derive_ep_cap_ob_12_Prop
  ipc_wait_recv_ob_0_holds : ipc_wait_recv_ob_0_Prop
  ipc_wait_recv_ob_1_holds : ipc_wait_recv_ob_1_Prop
  ipc_wait_recv_ob_2_holds : ipc_wait_recv_ob_2_Prop
  ipc_wait_recv_ob_3_holds : ipc_wait_recv_ob_3_Prop
  ipc_wait_recv_ob_4_holds : ipc_wait_recv_ob_4_Prop
  ipc_wait_recv_ob_5_holds : ipc_wait_recv_ob_5_Prop
  ipc_wait_recv_ob_6_holds : ipc_wait_recv_ob_6_Prop
  ipc_wait_recv_ob_7_holds : ipc_wait_recv_ob_7_Prop
  ipc_wait_recv_ob_8_holds : ipc_wait_recv_ob_8_Prop
  ipc_wait_recv_ob_9_holds : ipc_wait_recv_ob_9_Prop
  ipc_wait_recv_ob_10_holds : ipc_wait_recv_ob_10_Prop
  ipc_wait_recv_ob_11_holds : ipc_wait_recv_ob_11_Prop
  ipc_wait_recv_ob_12_holds : ipc_wait_recv_ob_12_Prop
  ipc_wait_recv_ob_13_holds : ipc_wait_recv_ob_13_Prop
  ipc_wait_recv_ob_14_holds : ipc_wait_recv_ob_14_Prop
  ipc_send_sync_ob_0_holds : ipc_send_sync_ob_0_Prop
  ipc_send_sync_ob_1_holds : ipc_send_sync_ob_1_Prop
  ipc_send_sync_ob_2_holds : ipc_send_sync_ob_2_Prop
  ipc_send_sync_ob_3_holds : ipc_send_sync_ob_3_Prop
  ipc_send_sync_ob_4_holds : ipc_send_sync_ob_4_Prop
  ipc_send_sync_ob_5_holds : ipc_send_sync_ob_5_Prop
  ipc_send_sync_ob_6_holds : ipc_send_sync_ob_6_Prop
  ipc_send_sync_ob_7_holds : ipc_send_sync_ob_7_Prop
  ipc_send_sync_ob_8_holds : ipc_send_sync_ob_8_Prop
  ipc_send_sync_ob_9_holds : ipc_send_sync_ob_9_Prop
  ipc_send_sync_ob_10_holds : ipc_send_sync_ob_10_Prop
  ipc_send_sync_ob_11_holds : ipc_send_sync_ob_11_Prop
  ipc_send_sync_ob_12_holds : ipc_send_sync_ob_12_Prop
  ipc_send_sync_ob_13_holds : ipc_send_sync_ob_13_Prop
  ipc_send_sync_ob_14_holds : ipc_send_sync_ob_14_Prop
  ipc_send_sync_ob_15_holds : ipc_send_sync_ob_15_Prop
  ipc_send_sync_ob_16_holds : ipc_send_sync_ob_16_Prop
  ipc_send_sync_ob_17_holds : ipc_send_sync_ob_17_Prop
  ipc_send_sync_ob_18_holds : ipc_send_sync_ob_18_Prop
  schedule_next_ready_ob_0_holds : schedule_next_ready_ob_0_Prop
  schedule_next_ready_ob_1_holds : schedule_next_ready_ob_1_Prop
  schedule_next_ready_ob_2_holds : schedule_next_ready_ob_2_Prop
  schedule_next_ready_ob_3_holds : schedule_next_ready_ob_3_Prop
  schedule_next_ready_ob_4_holds : schedule_next_ready_ob_4_Prop
  schedule_next_ready_ob_5_holds : schedule_next_ready_ob_5_Prop
  schedule_next_ready_ob_6_holds : schedule_next_ready_ob_6_Prop
  schedule_next_ready_ob_7_holds : schedule_next_ready_ob_7_Prop

end MicrokernelIpc
