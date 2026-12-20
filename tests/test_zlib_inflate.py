"""The zlib decompressor written in Zensin (examples/zlib_inflate.zs), compiled to verified
C, against the specification's executable (specs/Deflate, deflate-spec).

Both programs take the same arguments and report the same way, so each case runs both and
compares acceptance, output and consumed length. Copyright (c) 2026 Alan Oursland. MIT."""
from __future__ import annotations

import os
import random
import shutil
import subprocess
import tempfile
import unittest
import zlib
from pathlib import Path

ROOT_DIR = Path(__file__).resolve().parent.parent
SPEC = ROOT_DIR / "build" / "lean" / ".lake" / "bin" / "deflate-spec"
IMPL = ROOT_DIR / "build" / "zlib" / "zlib-inflate"
LAKE = shutil.which("lake")
CC = os.environ.get("CC") or shutil.which("gcc") or shutil.which("clang")


def run(binary: Path, stream: bytes, zlib_mode: bool, dictionary: bytes | None) -> tuple:
    args = [str(binary)]
    path = None
    if zlib_mode:
        args.append("--zlib")
        if dictionary is not None:
            fd, path = tempfile.mkstemp()
            os.write(fd, dictionary)
            os.close(fd)
            args += ["--dictionary", path]
    try:
        proc = subprocess.run(args, input=stream, capture_output=True, check=False)
    finally:
        if path:
            os.unlink(path)
    if proc.returncode == 0:
        return (True, proc.stdout, proc.stderr.decode().strip())
    return (False, proc.returncode)


def raw(data: bytes, level: int, strategy: int = zlib.Z_DEFAULT_STRATEGY) -> bytes:
    c = zlib.compressobj(level, zlib.DEFLATED, -15, 9, strategy)
    return c.compress(data) + c.flush()


def with_dictionary(data: bytes, dictionary: bytes, level: int) -> bytes:
    c = zlib.compressobj(level, zlib.DEFLATED, 15, zdict=dictionary)
    return c.compress(data) + c.flush()


@unittest.skipUnless(LAKE and CC, "needs lake and a C compiler")
class ZlibInflateTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        subprocess.run([LAKE, "build", "deflate-spec"], cwd=ROOT_DIR, check=True, capture_output=True)
        build = subprocess.run([LAKE, "exe", "zensin", "build", "examples/zlib_inflate.zs"],
                               cwd=ROOT_DIR, check=False, capture_output=True, text=True)
        if "[VERIFIED]" not in build.stdout + build.stderr:
            raise AssertionError("zlib_inflate.zs did not pass its proof gate:\n" + build.stdout + build.stderr)
        IMPL.parent.mkdir(parents=True, exist_ok=True)
        subprocess.run([CC, "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror",
                        str(ROOT_DIR / "build" / "c" / "zlib_inflate.c"),
                        str(ROOT_DIR / "examples" / "zlib_host" / "stdio.c"), "-o", str(IMPL)],
                       check=True)

    def agree(self, stream: bytes, zlib_mode: bool, dictionary: bytes | None = None) -> tuple:
        spec = run(SPEC, stream, zlib_mode, dictionary)
        impl = run(IMPL, stream, zlib_mode, dictionary)
        self.assertEqual(spec[0], impl[0], stream.hex()[:120])
        if spec[0]:
            self.assertEqual(spec, impl)
        else:
            # BAD (exit 1) is proved to mean "the specification rejects" (proofs/ZlibInflate.lean,
            # *_bad_is_invalid). The converse isn't: an invalid stream whose output passes the
            # 8 MiB cap before its error is reached gets FULL (exit 3). These streams' outputs
            # stay far below the cap, so every rejection here must be BAD.
            self.assertEqual(impl[1], 1, "rejected for capacity, not as invalid")
        return impl

    def test_round_trips(self) -> None:
        rng = random.Random(1)
        dictionary = b"the quick brown fox jumps over the lazy dog " * 10
        for n in (0, 1, 7, 300, 5000, 70000):
            for data in (bytes(rng.randrange(256) for _ in range(n)),
                         (b"abcabcabd" * 9000)[:n], bytes(rng.randrange(3) for _ in range(n))):
                for level in (0, 1, 9):
                    for strategy in (zlib.Z_DEFAULT_STRATEGY, zlib.Z_FIXED, zlib.Z_HUFFMAN_ONLY):
                        out = self.agree(raw(data, level, strategy), False)
                        self.assertEqual(out[1], data)
                    self.assertEqual(self.agree(zlib.compress(data, level), True)[1], data)
                    stream = with_dictionary(data, dictionary, level)
                    self.assertEqual(self.agree(stream, True, dictionary)[1], data)

    def test_mutations(self) -> None:
        rng = random.Random(2)
        dictionary = bytes(rng.randrange(256) for _ in range(300))
        seeds = []
        for n in (0, 10, 400, 6000):
            data = bytes(rng.randrange(4) for _ in range(n))
            for level in (0, 1, 9):
                seeds.append((raw(data, level), False, None))
                seeds.append((zlib.compress(data, level), True, None))
                seeds.append((with_dictionary(data, dictionary, level), True, dictionary))
        for _ in range(400):
            seed, zlib_mode, dic = rng.choice(seeds)
            s = bytearray(seed)
            for _ in range(rng.randint(1, 3)):
                if s:
                    j = rng.randrange(len(s))
                    s[j] ^= 1 << rng.randrange(8)
            if rng.random() < 0.15:
                s = s[:rng.randrange(len(s) + 1)]
            if zlib_mode and rng.random() < 0.1:
                dic = rng.choice([None, b"", b"wrong", dictionary])
            self.agree(bytes(s), zlib_mode, dic)

    def test_trailing_bytes_and_dictionary_rules(self) -> None:
        data = b"hello, hello, hello"
        self.agree(zlib.compress(data) + b"extra", True)
        self.agree(raw(data, 6) + b"\x00\xff", False)
        dictionary = b"hello"
        stream = with_dictionary(data, dictionary, 6)
        self.agree(stream, True, None)
        self.agree(stream, True, b"hellO")
        self.agree(zlib.compress(data), True, b"ignored")


if __name__ == "__main__":
    unittest.main()
