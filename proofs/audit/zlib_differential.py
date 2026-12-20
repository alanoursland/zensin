"""Audit differential: build/zlib/zlib-inflate (built by tests/test_zlib_inflate.py) against
Python's zlib used only as a black box. Focus: the 1 MiB / 8 MiB caps and dictionaries.
Run: python3 audit/zlib_differential.py"""
import os, random, subprocess, sys, tempfile, zlib
from pathlib import Path

IMPL = Path(__file__).resolve().parent.parent.parent / "build" / "zlib" / "zlib-inflate"

def run(stream, zmode, dictionary=None):
    args = [str(IMPL)]
    path = None
    if zmode:
        args.append("--zlib")
        if dictionary is not None:
            fd, path = tempfile.mkstemp(); os.write(fd, dictionary); os.close(fd)
            args += ["--dictionary", path]
    try:
        p = subprocess.run(args, input=stream, capture_output=True)
    finally:
        if path: os.unlink(path)
    return p.returncode, p.stdout, p.stderr.decode().strip()

def raw(data, level=6):
    c = zlib.compressobj(level, zlib.DEFLATED, -15); return c.compress(data) + c.flush()

def zdict(data, d, level=6):
    c = zlib.compressobj(level, zlib.DEFLATED, 15, zdict=d); return c.compress(data) + c.flush()

def py_inflate(stream, zmode, d=None):
    try:
        o = zlib.decompressobj(15 if zmode else -15, **({"zdict": d} if d is not None else {}))
        out = o.decompress(stream)
        if not o.eof: return None
        return out, len(stream) - len(o.unused_data)
    except zlib.error:
        return None

fails = 0
def check(name, stream, zmode, d=None, expect_code=None):
    global fails
    rc, out, err = run(stream, zmode, d)
    ref = py_inflate(stream, zmode, d)
    if expect_code is not None:
        ok = rc == expect_code and (rc != 0 or (ref and out == ref[0] and err == f"consumed {ref[1]}"))
    elif ref is None:
        ok = rc != 0
    else:
        ok = rc == 0 and out == ref[0] and err == f"consumed {ref[1]}"
    print(f"{'ok  ' if ok else 'FAIL'} {name}: rc={rc} out={len(out)} ref={'reject' if ref is None else len(ref[0])} {err[:40]}")
    fails += not ok

M8 = 1 << 23
check("raw output exactly 8 MiB", raw(bytes(M8)), False, expect_code=0)
check("raw output 8 MiB + 1 -> capacity", raw(bytes(M8 + 1)), False, expect_code=3)
check("zlib output exactly 8 MiB", zlib.compress(bytes(M8)), True, expect_code=0)
d = bytes(random.Random(1).randrange(256) for _ in range(1000))
check("zlib dict 1000 + output 8 MiB - 1000", zdict(bytes(M8 - 1000), d), True, d, expect_code=0)
check("zlib dict 1000 + output 8 MiB - 999 -> capacity", zdict(bytes(M8 - 999), d), True, d, expect_code=3)
big = bytes(random.Random(2).randrange(256) for _ in range(M8))
check("zlib no FDICT, 8 MiB dictionary given (ignored), small output", zlib.compress(b"hello"), True, big)
# input exactly 1 MiB (stored blocks + trailing junk) and 1 MiB + 1
s = raw(b"x" * 100)
check("raw input exactly 1 MiB with trailing bytes", s + bytes((1 << 20) - len(s)), False)
check("raw input 1 MiB + 1 -> capacity", s + bytes((1 << 20) + 1 - len(s)), False, expect_code=3)
inc = bytes(random.Random(3).randrange(256) for _ in range((1 << 20) - 200))
check("raw incompressible ~1 MiB stored", raw(inc, 0), False)
# invalid stream that first overflows the cap: reported as capacity (3), not as invalid (1)
s = bytearray(raw(bytes(M8 + 100)))
s[-1] ^= 0xFF
rc, _, _ = run(bytes(s), False)
print(f"info invalid-after-overflow stream: rc={rc} (python: {'reject' if py_inflate(bytes(s), False) is None else 'accept'})")
# random fuzz
rng = random.Random(4)
for k in range(300):
    data = bytes(rng.randrange(rng.choice([2, 4, 256])) for _ in range(rng.randrange(3000)))
    zmode = rng.random() < 0.5
    dd = bytes(rng.randrange(256) for _ in range(rng.randrange(1, 300))) if zmode and rng.random() < 0.3 else None
    st = bytearray(zdict(data, dd) if dd else (zlib.compress(data) if zmode else raw(data, rng.choice([0, 1, 9]))))
    for _ in range(rng.randrange(3)):
        if st: st[rng.randrange(len(st))] ^= 1 << rng.randrange(8)
    rc, out, err = run(bytes(st), zmode, dd)
    ref = py_inflate(bytes(st), zmode, dd)
    if (ref is None) != (rc != 0) or (ref and (out != ref[0] or err != f"consumed {ref[1]}")):
        print("FAIL fuzz", k, rc, ref is None, bytes(st).hex()[:80]); fails += 1
print("fuzz done; total failures:", fails)
sys.exit(1 if fails else 0)
