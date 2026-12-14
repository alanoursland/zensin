// Microkernel Syscall / Trap Dispatcher Using `#fn` Hashes & `(@fn_ref)(...)`
// Demonstrates explicit function references (zero silent C function-pointer decay),
// local variable references (`#acc`), and auditable indirect calls.

const SYS_ADD: u64 = 0
const SYS_XOR: u64 = 1
const SYS_CLAMP_SUB: u64 = 2

mem syscall_stats[4]

fn sys_add(a: u64, b: u64) -> (res: u64) {
    return a + b
}

fn sys_xor(a: u64, b: u64) -> (res: u64) {
    return a ^ b
}

fn sys_clamp_sub(a: u64, b: u64) -> (res: u64)
where (res <= a) {
    if a >= b {
        return a - b
    } else {
        return 0
    }
}

fn bump_counter(counter_ptr: u64#) {
    @counter_ptr = @counter_ptr + 1
}

fn apply_twice(handler: (fn(u64, u64) -> u64)#, seed: u64, arg: u64, out_ref: u64#) {
    let step1 = (@handler)(seed, arg)
    let step2 = (@handler)(step1, arg)
    @out_ref = step2
}

fn dispatch_syscall(sysno: u64, arg0: u64, arg1: u64) -> (result: u64) {
    let handler: (fn(u64, u64) -> u64)#
    if sysno == SYS_ADD {
        handler = #sys_add
        bump_counter(#syscall_stats[0])
    } else if sysno == SYS_XOR {
        handler = #sys_xor
        bump_counter(#syscall_stats[1])
    } else if sysno == SYS_CLAMP_SUB {
        handler = #sys_clamp_sub
        bump_counter(#syscall_stats[2])
    } else {
        bump_counter(#syscall_stats[3])
        return 0xFFFFFFFFFFFFFFFF
    }

    let acc: u64 = 0
    let acc_ptr: u64# = #acc
    @acc_ptr = (@handler)(arg0, arg1)
    return acc
}
