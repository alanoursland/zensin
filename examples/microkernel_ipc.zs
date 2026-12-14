// Flagship Crucible Subsystem: Capability-Mediated Synchronous IPC & Round-Robin Scheduler
// Models seL4-style badged synchronous rendezvous endpoints, thread control blocks (TCBs),
// authority confinement, unforgeable sender badges, and 1-bit hardware corruption containment.

const MAX_THREADS: u64 = 8
const TCB_STRIDE: u64 = 4
const NO_THREAD: u64 = 0xFF

const THREAD_UNUSED: u64 = 0
const THREAD_READY: u64 = 1
const THREAD_BLOCKED_RECV: u64 = 2

const MAX_ENDPOINTS: u64 = 4
const EP_STRIDE: u64 = 4

const MAX_EP_CAPS: u64 = 16
const CAP_STRIDE: u64 = 4
const RIGHT_SEND: u64 = 1
const RIGHT_RECV: u64 = 2
const CAP_ACTIVE: u64 = 8
const IPC_TAG_MAGIC: u64 = 0x517CC1B727220A95

const IPC_OK: u64 = 1
const IPC_ERR_DENIED: u64 = 0
const IPC_ERR_WOULD_BLOCK: u64 = 2
const IPC_ERR_BUSY: u64 = 3
const IPC_ERR_CORRUPT: u64 = 0xDEAD

// 8 threads x 4 words: [state, domain_id, msg_reg, badge_reg]
mem tcb_table[32]

// 4 endpoints x 4 words: [waiting_tid, msg_count, reserved, tag]
mem endpoints[16]

// 16 badged endpoint caps x 4 words: [owner_tid, ep_id, packed_rights_badge, tag]
mem ep_caps[64]

pred ValidTid(tid: u64) {
    tid < MAX_THREADS
}

pred ValidEp(ep: u64) {
    ep < MAX_ENDPOINTS
}

pred ValidCapSlot(slot: u64) {
    slot < MAX_EP_CAPS
}

pred ValidRights(rights: u64) {
    (rights != 0) && (rights <= 3)
}

pred ValidBadge32(badge: u64) {
    (badge >> 32) == 0
}

pred NonZeroDomain(dom: u64) {
    dom != 0
}

fn compute_ipc_tag(w0: u64, w1: u64, w2: u64) -> (tag: u64) {
    let m0 = w0 ^ (w0 >> 19) ^ (w0 << 11)
    let m1 = (w1 << 17) ^ (w1 >> 9)
    let m2 = (w2 << 23) ^ (w2 >> 5) ^ w2
    return IPC_TAG_MAGIC ^ m0 ^ m1 ^ m2
}

fn write_word_at(slot_ptr: u64#, val: u64) {
    @slot_ptr = val
}

fn init_endpoint(ep: ValidEp) {
    let base = ep * EP_STRIDE
    must((base + 3) < 16)
    let tag = compute_ipc_tag(NO_THREAD, 0, 0)
    endpoints[base] = NO_THREAD
    endpoints[base + 1] = 0
    endpoints[base + 2] = 0
    endpoints[base + 3] = tag
}

fn spawn_thread(tid: ValidTid, domain: NonZeroDomain) {
    let base = tid * TCB_STRIDE
    must((base + 3) < 32)
    tcb_table[base] = THREAD_READY
    tcb_table[base + 1] = domain
    tcb_table[base + 2] = 0
    tcb_table[base + 3] = 0
}

fn read_thread_state(tid: ValidTid) -> (st: u64) {
    let base = tid * TCB_STRIDE
    must(base < 32)
    return tcb_table[base]
}

fn read_thread_msg(tid: ValidTid) -> (msg: u64) {
    let base = tid * TCB_STRIDE
    must((base + 2) < 32)
    return tcb_table[base + 2]
}

fn read_thread_badge(tid: ValidTid) -> (badge: u64) {
    let base = tid * TCB_STRIDE
    must((base + 3) < 32)
    return tcb_table[base + 3]
}

fn mint_ep_cap(
    cslot: ValidCapSlot,
    owner: ValidTid,
    ep: ValidEp,
    rights: ValidRights,
    badge: ValidBadge32
) {
    let idx = cslot * CAP_STRIDE
    must((idx + 3) < 64)
    let packed = (badge << 16) | CAP_ACTIVE | rights
    let tag = compute_ipc_tag(owner, ep, packed)

    ep_caps[idx] = owner
    ep_caps[idx + 1] = ep
    ep_caps[idx + 2] = packed
    ep_caps[idx + 3] = tag
}

fn derive_ep_cap(
    parent_slot: ValidCapSlot,
    child_slot: ValidCapSlot,
    new_owner: ValidTid,
    rights_mask: ValidRights,
    new_badge: ValidBadge32
) -> (status: u64)
where (parent_slot != child_slot) {
    let p_idx = parent_slot * CAP_STRIDE
    let c_idx = child_slot * CAP_STRIDE
    must((p_idx + 3) < 64)
    must((c_idx + 3) < 64)

    let p_owner = ep_caps[p_idx]
    let p_ep = ep_caps[p_idx + 1]
    let p_packed = ep_caps[p_idx + 2]
    let p_tag = ep_caps[p_idx + 3]

    if p_tag != compute_ipc_tag(p_owner, p_ep, p_packed) {
        return IPC_ERR_CORRUPT
    }
    if (p_packed & CAP_ACTIVE) == 0 {
        return IPC_ERR_DENIED
    }

    let p_rights = p_packed & 3
    let c_rights = p_rights & rights_mask
    if c_rights == 0 {
        return IPC_ERR_DENIED
    }
    // Monotonic rights attenuation
    must((c_rights & (~p_rights)) == 0)

    // seL4 Unforgeable Badge Rule:
    // Only an unbadged (badge == 0) master capability can mint a fresh badge;
    // once badged, derived capabilities permanently retain the parent's badge!
    let p_badge = p_packed >> 16
    let final_badge: u64
    if p_badge == 0 {
        final_badge = new_badge
    } else {
        final_badge = p_badge
    }

    let c_packed = (final_badge << 16) | CAP_ACTIVE | c_rights
    let c_tag = compute_ipc_tag(new_owner, p_ep, c_packed)

    ep_caps[c_idx] = new_owner
    ep_caps[c_idx + 1] = p_ep
    ep_caps[c_idx + 2] = c_packed
    ep_caps[c_idx + 3] = c_tag
    return IPC_OK
}

fn ipc_wait_recv(caller_tid: ValidTid, cslot: ValidCapSlot) -> (status: u64) {
    let c_idx = cslot * CAP_STRIDE
    must((c_idx + 3) < 64)

    let owner = ep_caps[c_idx]
    let ep = ep_caps[c_idx + 1]
    let packed = ep_caps[c_idx + 2]
    let c_tag = ep_caps[c_idx + 3]

    if c_tag != compute_ipc_tag(owner, ep, packed) {
        return IPC_ERR_CORRUPT
    }
    if (packed & CAP_ACTIVE) == 0 {
        return IPC_ERR_DENIED
    }
    // Authority confinement: caller can only exercise capabilities it owns!
    if owner != caller_tid {
        return IPC_ERR_DENIED
    }
    if (packed & RIGHT_RECV) == 0 {
        return IPC_ERR_DENIED
    }
    if ep >= MAX_ENDPOINTS {
        return IPC_ERR_CORRUPT
    }

    let ep_base = ep * EP_STRIDE
    must((ep_base + 3) < 16)
    let waiter = endpoints[ep_base]
    let count = endpoints[ep_base + 1]
    let resv = endpoints[ep_base + 2]
    let ep_tag = endpoints[ep_base + 3]

    if ep_tag != compute_ipc_tag(waiter, count, resv) {
        return IPC_ERR_CORRUPT
    }
    if waiter != NO_THREAD {
        return IPC_ERR_BUSY
    }

    let tcb_base = caller_tid * TCB_STRIDE
    must(tcb_base < 32)
    if tcb_table[tcb_base] != THREAD_READY {
        return IPC_ERR_DENIED
    }

    write_word_at(#tcb_table[tcb_base], THREAD_BLOCKED_RECV)
    let new_ep_tag = compute_ipc_tag(caller_tid, count, resv)
    endpoints[ep_base] = caller_tid
    endpoints[ep_base + 3] = new_ep_tag
    return IPC_OK
}

fn ipc_send_sync(caller_tid: ValidTid, cslot: ValidCapSlot, payload: u64) -> (status: u64) {
    let c_idx = cslot * CAP_STRIDE
    must((c_idx + 3) < 64)

    let owner = ep_caps[c_idx]
    let ep = ep_caps[c_idx + 1]
    let packed = ep_caps[c_idx + 2]
    let c_tag = ep_caps[c_idx + 3]

    if c_tag != compute_ipc_tag(owner, ep, packed) {
        return IPC_ERR_CORRUPT
    }
    if (packed & CAP_ACTIVE) == 0 {
        return IPC_ERR_DENIED
    }
    if owner != caller_tid {
        return IPC_ERR_DENIED
    }
    if (packed & RIGHT_SEND) == 0 {
        return IPC_ERR_DENIED
    }
    if ep >= MAX_ENDPOINTS {
        return IPC_ERR_CORRUPT
    }

    let ep_base = ep * EP_STRIDE
    must((ep_base + 3) < 16)
    let recv_tid = endpoints[ep_base]
    let count = endpoints[ep_base + 1]
    let resv = endpoints[ep_base + 2]
    let ep_tag = endpoints[ep_base + 3]

    if ep_tag != compute_ipc_tag(recv_tid, count, resv) {
        return IPC_ERR_CORRUPT
    }
    if recv_tid == NO_THREAD {
        return IPC_ERR_WOULD_BLOCK
    }
    if recv_tid >= MAX_THREADS {
        return IPC_ERR_CORRUPT
    }
    if recv_tid == caller_tid {
        return IPC_ERR_DENIED
    }

    let recv_base = recv_tid * TCB_STRIDE
    must((recv_base + 3) < 32)
    if tcb_table[recv_base] != THREAD_BLOCKED_RECV {
        return IPC_ERR_DENIED
    }

    // Deliver payload and unforgeable capability badge directly to receiver's TCB!
    let sender_badge = packed >> 16
    write_word_at(#tcb_table[recv_base + 2], payload)
    write_word_at(#tcb_table[recv_base + 3], sender_badge)
    write_word_at(#tcb_table[recv_base], THREAD_READY)

    let next_count = count + 1
    let new_ep_tag = compute_ipc_tag(NO_THREAD, next_count, resv)
    endpoints[ep_base] = NO_THREAD
    endpoints[ep_base + 1] = next_count
    endpoints[ep_base + 3] = new_ep_tag
    return IPC_OK
}

fn schedule_next_ready(current_tid: ValidTid) -> (next_tid: u64)
where ((next_tid < MAX_THREADS) || (next_tid == NO_THREAD)) {
    let step = 1
    while step <= MAX_THREADS invariant (step >= 1, step <= (MAX_THREADS + 1)) {
        let cand = (current_tid + step) % MAX_THREADS
        must(cand < MAX_THREADS)
        let tcb_base = cand * TCB_STRIDE
        must(tcb_base < 32)
        if tcb_table[tcb_base] == THREAD_READY {
            return cand
        }
        step = step + 1
    }
    return NO_THREAD
}
