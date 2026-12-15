"""Build the gated RV64 image and test it under headless QEMU virt."""

import argparse
import difflib
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
OUT = ROOT / "build" / "rv64"
UART = """ZS0
ZS0
SV39 ready asids=1,2
.DENIED wrong owner
.IPC A>B msg=1357 badge=a1
SEU B_SEND bit=3
.IPC B>A msg=1358 badge=b2
SECDED healed=1 restored
!ISOLATED B fault=40001000
!ISOLATED A fault=40002000
PASS rv64 ipc=2 denied=1 healed=1 faults=2
"""
TRAP = re.compile(
    r"cause:\s*(?:0x)?([0-9a-f]+),\s*epc:\s*(?:0x)?([0-9a-f]+),\s*tval:\s*(?:0x)?([0-9a-f]+)",
    re.IGNORECASE,
)


def check_run(exit_code, uart, trace):
    if exit_code:
        raise RuntimeError(f"QEMU exited with status {exit_code}")
    if uart.splitlines() != UART.splitlines():
        diff = difflib.unified_diff(UART.splitlines(), uart.splitlines(), "expected", "uart", lineterm="")
        raise RuntimeError("Unexpected UART transcript\n" + "\n".join(diff))
    # Check hardware traps independently of what the supervisor printed.
    events = [tuple(int(v, 16) for v in m) for m in TRAP.findall(trace)]
    expected = [(8, 0)] * 5 + [(13, 0x40001000), (13, 0x40002000)]
    if [(cause, addr) for cause, _, addr in events] != expected or any(
        not 0x40000000 <= pc < 0x40001000 for _, pc, _ in events
    ):
        raise RuntimeError(f"Unexpected QEMU trap sequence {events!r}")


def build(cc):
    # The .zs imports are linked by Zensin. Do not link their generated C a
    # second time or allow a failed build to fall through to an old image.
    subprocess.run([sys.executable, "-m", "zsc", "build", "examples/rv64_kernel.zs", "--force"],
                   cwd=ROOT, check=True)
    generated = ROOT / "build/c/rv64_kernel.c"
    if "Gate.Rv64KernelGate (Lean 4 kernel verified)" not in generated.read_text(encoding="utf-8"):
        raise RuntimeError("Missing gate provenance for rv64_kernel.c")
    compiler = Path(cc).stem
    arch = ["-march=rv64imac_zicsr", "-mabi=lp64"]
    linker = []
    env = os.environ.copy()
    if compiler == "zig":
        arch = ["cc", "-target", "riscv64-freestanding-none", "-mcpu=generic_rv64+m+a+c+zicsr"]
        env.setdefault("ZIG_GLOBAL_CACHE_DIR", str(OUT / "zig-cache"))
    elif "clang" in compiler:
        arch.insert(0, "--target=riscv64-unknown-elf")
        linker = ["-fuse-ld=lld"]
    flags = [cc, *arch, "-mcmodel=medany", "-mno-relax", "-msmall-data-limit=0",
             "-ffreestanding", "-fno-stack-protector", "-nostdlib", "-O2"]
    objects = []
    for name in ("entry.S", "partitions.S", "boot.c"):
        obj = OUT / (Path(name).stem + ".o")
        options = []
        if name.endswith(".c"):
            options = ["-std=c11", "-Wall", "-Wextra", "-Werror", "-ffunction-sections",
                       "-fdata-sections", "-I", str(generated.parent)]
            if compiler == "zig" or "clang" in compiler:
                # The C emitter always parenthesizes binary expressions.
                options.append("-Wno-parentheses-equality")
        subprocess.run([*flags, *options, "-c", HERE / name, "-o", obj], check=True, env=env)
        objects.append(obj)
    elf = OUT / "kernel.elf"
    subprocess.run([*flags, *linker, "-Wl,--gc-sections", "-T", HERE / "kernel.ld",
                    *objects, "-o", elf], check=True, env=env)
    return elf


def run(qemu, elf):
    trace = OUT / "traps.log"
    trace.write_text("", encoding="utf-8")
    command = [qemu, "-machine", "virt", "-nographic", "-bios", "none", "-m", "128M", "-nic", "none",
               "-smp", "1", "-no-reboot", "-monitor", "none", "-serial", "stdio",
               "-kernel", elf, "-d", "int", "-D", trace]
    try:
        guest = subprocess.run(command, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=20)
        output = guest.stdout
    except subprocess.TimeoutExpired as exc:
        output = exc.stdout or b""
        guest = None
    uart = output.decode("utf-8", errors="replace")
    (OUT / "uart.log").write_bytes(output)
    print(uart, end="", flush=True)
    if guest is None:
        raise RuntimeError("QEMU did not shut down within 20 seconds")
    check_run(guest.returncode, uart, trace.read_text(encoding="utf-8", errors="replace"))
    print("Verified QEMU trace with five U-mode ecalls and two isolated load faults.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cc", default=shutil.which("riscv64-unknown-elf-gcc") or shutil.which("clang")
                        or shutil.which("zig"), help="RV64 GCC, Clang with LLD, or Zig")
    parser.add_argument("--qemu", default="qemu-system-riscv64")
    args = parser.parse_args()
    if not args.cc or not shutil.which(args.cc):
        parser.error("Install a cross-compiler or supply --cc")
    if not shutil.which(args.qemu):
        parser.error("Install qemu-system-riscv64 or supply --qemu")
    OUT.mkdir(parents=True, exist_ok=True)
    run(args.qemu, build(args.cc))


if __name__ == "__main__":
    main()
