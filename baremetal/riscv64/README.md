# Boot the verified RV64 kernel on QEMU virt

Run from the repository root with Python 3.9+, the Lean toolchain in
[`lean-toolchain`](../../lean-toolchain), `qemu-system-riscv64`, and either
Clang with LLD, `riscv64-unknown-elf-gcc`, or Zig 0.13.

```sh
python3 baremetal/riscv64/run.py --cc clang
```

The runner also accepts explicit executable paths via `--cc` and `--qemu`.
The [CI job](../../.github/workflows/rv64.yml) installs its dependencies on
Ubuntu, runs the [host tests](../../tests/test_rv64_boot.py), then runs the
headless boot. Missing tools, a failed proof, a 20-second guest timeout, a
nonzero exit, or mismatched UART or CPU evidence fail the job.

## What runs

[rv64_kernel.zs](../../examples/rv64_kernel.zs) imports
[microkernel_boot.zs](../../examples/microkernel_boot.zs) and
[secded_ecc.zs](../../examples/secded_ecc.zs). Zensin links the frame allocator,
tagged memory capabilities, Sv39 layouts, endpoint IPC, scheduler, trap code,
and SECDED routines into **one** Lean-emitted C11 translation unit.
The runner forces the Lean gate before compiling it through [boot.c](boot.c)
and linking [entry.S](entry.S), [partitions.S](partitions.S), and
[kernel.ld](kernel.ld). The resulting ELF has no libc or firmware dependency.

To rerun an existing image directly, use this command.

```sh
qemu-system-riscv64 -machine virt -nographic -bios none -m 128M -nic none \
  -smp 1 -no-reboot -monitor none -serial stdio -kernel build/rv64/kernel.elf \
  -d int -D build/rv64/traps.log
```

The reset shim owns frame zero at `0x80000000` and hands off to S-mode at
`0x80200000`. Use `-bios none` because the allocator uses the first MiB of
RAM. Startup initializes BSS, delegates U-mode ecalls and page faults, and
seeds each root with the supervisor mappings needed by `kernel_boot_init`.
The supervisor switches the ASID and root, flushes translations and returns
to U-mode with `sret`. On a trap, `sscratch` supplies a privileged register
frame before the stub switches to the kernel stack.

| Partition | ASID | Root frame | RX user code | Private RW stack/data | Send badge |
| --- | ---: | ---: | --- | --- | --- |
| A | 1 | 1 | `0x40000000` | `0x40001000` (frame 2) | `0xa1` |
| B | 2 | 3 | `0x40000000` | `0x40002000` (frame 4) | `0xb2` |

The same code address maps different physical pages. Neither partition has
a user mapping for the other's data. The supervisor derives caller identity
and the memory capability from the active task. The endpoint slot is passed
in `a1`, the payload in `a2`, and `a0` selects send or receive.

1. B blocks on its receive endpoint. A attempts to use B's send capability.
   The kernel denies it and checks that B is still waiting.
2. A sends `0x1357` with its own capability. The kernel delivers the
   capability badge with the payload. A blocks for a reply.
3. Between request and reply the supervisor flips bit 3 of B's stored
   codeword. This changes the data bit holding `RIGHT_SEND`. B checks the
   request and badge in U-mode and replies with the received word plus one.
   SECDED repairs the word before the tagged capability checks authorize
   the reply. The kernel checks the exact restored codeword and scrub count.
4. Each partition deliberately reads the peer's private page after completing
   its IPC work. The supervisor checks the faulting instruction, privilege,
   ASID and address, then retires the faulting task. It exits through the
   virt test device after both expected faults.

The runner checks the entire [expected transcript](run.py) and independently
checks five U-mode ecalls and two load page faults in QEMU's CPU trace.
The final UART line is `PASS rv64 ipc=2 denied=1 healed=1 faults=2`.
CI retains `build/rv64/kernel.elf`, `uart.log`, and `traps.log`.

## Verification boundary

[The composition proofs](../../proofs/Rv64Kernel.lean) connect SECDED
correction to authenticated dispatch for any one flipped bit. Two flipped
bits fail closed before delivery. The host suite enumerates all 64 single
flips and 2,016 distinct pairs. The packed field is cleared between calls.
The design assumes one hart with interrupts disabled during dispatch.

The Lean gate covers the Zensin modules and authored proofs. Assembly,
platform C, page-table setup, the linker, the cross-compiler, QEMU and the
hardware contracts are trusted. The fault probes exercise these particular
mappings and workloads. They do not establish general non-interference.
