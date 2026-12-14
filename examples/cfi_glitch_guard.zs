// Fault-Aware Control-Flow Integrity (CFI) & Voltage-Glitch Branch-Skip Hardening
// Models defense against physical clock/voltage/laser fault injection that skips
// conditional branch instructions (`bne`/`beq`) during privilege authorization.
//
// Each basic block folds non-aliasing bit-sliced error witnesses directly into a
// 64-bit control-flow signature `sig`:
//   bits [0..31]  : domain mismatch witness  (`caller_dom ^ target_dom`)
//   bits [32..35] : rights excess witness    (`req_rights & ~held_rights`)
//   bits [40..55] : revocation epoch witness (`cap_epoch ^ active_epoch`)
//   bits [56..63] : basic-block step marker  (`0xA5`)
//
// Even if a multi-fault laser attack skips ALL THREE early-exit `if` branches
// (modeled explicitly in `authorize_under_triple_branch_skip_glitch`!), the final
// `sig != CFI_EXPECTED_COMMIT_SIG` gate deterministically traps 100% of unauthorized
// requests with `AUTH_GLITCH_TRAP` (`0xDEAD`)!

const CFI_SEED: u64 = 0x5A00000000000000
const CFI_STEP_DOM: u64 = 0xF000000000000000
const CFI_STEP_RIGHTS: u64 = 0x0F00000000000000
const CFI_STEP_EPOCH: u64 = 0x0A00000000000000
// CFI_SEED ^ CFI_STEP_DOM ^ CFI_STEP_RIGHTS ^ CFI_STEP_EPOCH == 0xAF00000000000000
const CFI_EXPECTED_COMMIT_SIG: u64 = 0xAF00000000000000

// High-Hamming-distance (d = 64!) complementary security status tokens
const AUTH_GRANTED_TOKEN: u64 = 0xA5C3F0965A3C0F69
const AUTH_DENIED_CLEAN: u64 = 0x5A3C0F69A5C3F096
const AUTH_GLITCH_TRAP: u64 = 0xDEAD

mem glitch_trap_counter[1]

pred ValidDom32(d: u64) {
    (d >> 32) == 0
}

pred ValidRights4(r: u64) {
    (r != 0) && (r <= 15)
}

pred ValidEpoch16(e: u64) {
    (e >> 16) == 0
}

fn authorize_privileged_op(
    caller_dom: ValidDom32,
    target_dom: ValidDom32,
    held_rights: ValidRights4,
    req_rights: ValidRights4,
    cap_epoch: ValidEpoch16,
    active_epoch: ValidEpoch16
) -> (token: u64) {
    let sig: u64 = CFI_SEED

    // Guard 1: Partition Domain Match
    let dom_err = caller_dom ^ target_dom
    sig = (sig ^ CFI_STEP_DOM) ^ dom_err
    if dom_err != 0 {
        return AUTH_DENIED_CLEAN
    }

    // Guard 2: Capability Rights Monotonicity
    let rights_err = req_rights & (~held_rights)
    sig = (sig ^ CFI_STEP_RIGHTS) ^ (rights_err << 32)
    if rights_err != 0 {
        return AUTH_DENIED_CLEAN
    }

    // Guard 3: Revocation Epoch Freshness
    let epoch_err = cap_epoch ^ active_epoch
    sig = (sig ^ CFI_STEP_EPOCH) ^ (epoch_err << 40)
    if epoch_err != 0 {
        return AUTH_DENIED_CLEAN
    }

    // Redundant CFI Commit Gate: catches any voltage-glitched branch skip above!
    if sig != CFI_EXPECTED_COMMIT_SIG {
        glitch_trap_counter[0] = glitch_trap_counter[0] + 1
        return AUTH_GLITCH_TRAP
    }

    must(caller_dom == target_dom)
    must((req_rights & (~held_rights)) == 0)
    must(cap_epoch == active_epoch)
    return AUTH_GRANTED_TOKEN
}

fn authorize_under_triple_branch_skip_glitch(
    caller_dom: ValidDom32,
    target_dom: ValidDom32,
    held_rights: ValidRights4,
    req_rights: ValidRights4,
    cap_epoch: ValidEpoch16,
    active_epoch: ValidEpoch16
) -> (token: u64) {
    // Adversarial Fault Model: Suppose physical voltage/laser glitches skipped ALL THREE
    // early-return `if` branches above! Does the CFI signature gate ALONE still guarantee
    // full mathematical authorization invariants? YES!
    let sig0 = CFI_SEED
    let dom_err = caller_dom ^ target_dom
    let sig1 = (sig0 ^ CFI_STEP_DOM) ^ dom_err

    let rights_err = req_rights & (~held_rights)
    let sig2 = (sig1 ^ CFI_STEP_RIGHTS) ^ (rights_err << 32)

    let epoch_err = cap_epoch ^ active_epoch
    let sig_final = (sig2 ^ CFI_STEP_EPOCH) ^ (epoch_err << 40)

    if sig_final != CFI_EXPECTED_COMMIT_SIG {
        glitch_trap_counter[0] = glitch_trap_counter[0] + 1
        return AUTH_GLITCH_TRAP
    }

    // Even with zero early-exit `if` guards executed, all three security laws MUST hold!
    must(caller_dom == target_dom)
    must((req_rights & (~held_rights)) == 0)
    must(cap_epoch == active_epoch)
    return AUTH_GRANTED_TOKEN
}
