"""Build both stdio targets from a single freshly gated translation unit."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from lsp_literals import generate

HERE = Path(__file__).resolve().parent
EXT = HERE.parent
ROOT = EXT.parents[1]
OUT = ROOT / "build/lsp"
ENTRY = "editors/vscode-zensin/lsp_server.zs"
NATIVE = "zensin-lsp.exe" if os.name == "nt" else "zensin-lsp"
WASM = "zensin-lsp.wasm"


def run(*cmd, capture=False):
    result = subprocess.run(cmd, cwd=ROOT, text=True, encoding="utf-8", check=True,
                            stdout=subprocess.PIPE if capture else None)
    return result.stdout.strip() if capture else None


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def build():
    OUT.mkdir(parents=True, exist_ok=True)
    stamp = OUT / "verified.json"
    stamp.unlink(missing_ok=True)
    if (EXT / "lsp_literals.zs").read_text(encoding="utf-8") != generate():
        raise SystemExit("Stale ASCII pool. Run scripts/lsp_literals.py first.")
    inputs = [*sorted(EXT.glob("lsp_*.zs")), ROOT / "proofs/LspServer.lean",
              EXT / "stdio.c", HERE / "check_lsp.lean", HERE / "wasm_stdio.cjs"]
    hashes = {p.name: digest(p) for p in inputs}
    run(sys.executable, "-X", "utf8", "-m", "zsc", "build", ENTRY, "--targets", "c", "--force")
    emitted = ROOT / "build/c/lsp_server.c"
    if "Gate.LspServerGate (Lean 4 kernel verified)" not in emitted.read_text(encoding="utf-8"):
        raise SystemExit("The LSP proof gate did not produce verified C.")
    bounds = run("lake", "env", "lean", "--run", HERE / "check_lsp.lean", EXT, capture=True)
    if not bounds.startswith("LSP_BOUND "):
        raise SystemExit(f"Missing control bound: {bounds}")
    print(bounds, flush=True)
    prefix = Path(run("lean", "--print-prefix", capture=True))
    suffix = ".exe" if os.name == "nt" else ""
    clang = prefix / "bin" / ("clang" + suffix)
    linker = prefix / "bin" / ("ld.lld" + suffix)
    cc = os.environ.get("CC") or shutil.which("gcc") or "clang"
    flags = ["-std=c11", "-ffreestanding", "-O2", "-Wall", "-Wextra", "-Werror"]
    sources = [emitted, EXT / "stdio.c"]
    with tempfile.TemporaryDirectory(dir=OUT) as tmp:
        staging = Path(tmp)
        run(cc, *flags, *(["-Wno-parentheses-equality"] if "clang" in str(cc) else []),
            *sources, "-o", staging / NATIVE)
        objects = []
        for src in sources:
            obj = staging / (src.stem + ".o")
            run(clang, "--target=wasm32-unknown-unknown", *flags, "-Wno-parentheses-equality",
                "-isystem", prefix / "include/clang", "-c", src, "-o", obj)
            objects.append(obj)
        run(linker, "-flavor", "wasm", "--no-entry", "--export=_start", "--export-memory",
            *objects, "-o", staging / WASM)
        if any(digest(p) != hashes[p.name] for p in inputs):
            raise SystemExit("LSP sources changed during verification. Rebuild both targets.")
        hashes.update({p.name: digest(p) for p in [emitted, staging / NATIVE, staging / WASM]})
        report = {"gate": "Gate.LspServerGate", "bounds": bounds, "sha256": hashes}
        for name in (NATIVE, WASM):
            (staging / name).replace(OUT / name)
            print(OUT / name)
        stamp.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    build()
