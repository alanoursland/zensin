# Freestanding RISC-V 64 Bare-Metal Integration (`riscv_trap_kernel.zs`)

This directory shows how Zensin's **`ext fn`** hardware boundary connects proven `.zs` kernel logic (`examples/riscv_trap_kernel.zs`) directly to a minimal ~90-line RISC-V 64 assembly trap stub (`entry.S`) and QEMU `-machine virt` linker script (`kernel.ld`).

## 1. Audit the Hardware Trust Boundary in 30 Seconds

```powershell
py -m zsc audit examples/riscv_trap_kernel.zs --proofs lean/Zensin/Generated/RiscvTrapKernelProofs.lean
```

Notice how `zsc audit` prints every `ext fn` signature alongside:
- **`Requires from Zs`**: Proof obligations Zensin functions must discharge *before* touching privileged hardware (e.g., `AlignedTrapVec(vec_addr)` before writing `stvec`, `EvenInstAddr(next_epc)` before writing `sepc`, `ValidAscii7(byte)` before writing UART THR).
- **`Hardware Axiom`**: Architectural guarantees assumed of the ISA (e.g., `EvenInstAddr(epc)` on `hw_read_sepc()`).

## 2. Emit Verified Freestanding C11 (or `#![no_std]` Rust)

```powershell
# Emit freestanding C11 unlocked by the companion Lean 4 proof gate:
py -m zsc emit-c examples/riscv_trap_kernel.zs --proofs lean/Zensin/Generated/RiscvTrapKernelProofs.lean -o build/riscv_trap_kernel.c

# Or emit bare-metal #![no_std] Rust with C-FFI symbols:
py -m zsc emit-rs examples/riscv_trap_kernel.zs --ffi-c --proofs lean/Zensin/Generated/RiscvTrapKernelProofs.lean -o build/riscv_trap_kernel.rs
```

## 3. Cross-Compile & Boot on QEMU (`riscv64`)

When a RISC-V ELF cross-compiler (`riscv64-unknown-elf-gcc` or `clang --target=riscv64-unknown-elf`) and `qemu-system-riscv64` are installed:

```bash
riscv64-unknown-elf-gcc -march=rv64imac_zicsr -mabi=lp64 -mcmodel=medany \
  -ffreestanding -nostdlib -O2 -Wall -Werror \
  -T baremetal/riscv64/kernel.ld \
  baremetal/riscv64/entry.S build/riscv_trap_kernel.c \
  -o build/kernel.elf

qemu-system-riscv64 -machine virt -nographic -kernel build/kernel.elf
```

Meanwhile, `tests/test_riscv_ext_boundary.py` tests the exact same `riscv_trap_kernel.zs` boot & trap sequence natively on the host across **Python (`register_ext`)**, **GCC Freestanding C11**, and **`rustc` Bare-Metal `#![no_std]` `.o`** using a deterministic simulated RISC-V CSR + UART register file.
