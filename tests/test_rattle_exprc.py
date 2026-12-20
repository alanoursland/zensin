"""The expression compiler ported from Rattle (rattle_port/zsrc/rattle_exprc.zs).

Builds the module through the proof gate, links it with its host, compiles expressions to x86-64
Linux executables, runs them, and checks what they print against an evaluator written here in
Python. Not derived from Rattle.

Copyright (c) 2026 Alan Oursland. MIT License, see LICENSE at the repository root."""
import os
import platform
import random
import shutil
import subprocess
import tempfile
import unittest
from pathlib import Path

ROOT_DIR = Path(__file__).resolve().parent.parent
LAKE = shutil.which("lake") or str(Path.home() / ".elan" / "bin" / "lake")
CC = os.environ.get("CC", "cc")
CLI = ROOT_DIR / "build" / "exprc" / "rattle-exprc"
MASK = (1 << 64) - 1

UNARY = {"neg": lambda x: -x, "not": lambda x: ~x}
BINARY = {
    "add": lambda x, y: x + y,
    "sub": lambda x, y: x - y,
    "mul": lambda x, y: x * y,
    "and": lambda x, y: x & y,
    "or": lambda x, y: x | y,
    "xor": lambda x, y: x ^ y,
}


def signed(v: int) -> int:
    v &= MASK
    return v - (1 << 64) if v >> 63 else v


def evaluate(words: list[str]) -> int | None:
    """Postfix over 64-bit words, or None if the text isn't one expression."""
    stack: list[int] = []
    for w in words:
        if w in UNARY:
            if not stack:
                return None
            stack.append(UNARY[w](stack.pop()) & MASK)
        elif w in BINARY:
            if len(stack) < 2:
                return None
            y, x = stack.pop(), stack.pop()
            stack.append(BINARY[w](x, y) & MASK)
        else:
            body = w[1:] if w[:1] in "+-" else w
            if not body or not body.isdigit() or not body.isascii():
                return None
            n = int(w)
            if not -(1 << 63) <= n < (1 << 63):
                return None
            stack.append(n & MASK)
    return stack[0] if len(stack) == 1 else None


def random_expr(rng: random.Random, size: int) -> list[str]:
    if size <= 1:
        return [str(rng.choice([0, 1, -1, 7, 10, 2**31 - 1, -2**31, 2**31, 2**63 - 1, -2**63,
                                rng.randrange(-2**63, 2**63), rng.randrange(-1000, 1000)]))]
    if rng.random() < 0.25:
        return random_expr(rng, size - 1) + [rng.choice(list(UNARY))]
    left = rng.randrange(1, size)
    return random_expr(rng, left) + random_expr(rng, size - left) + [rng.choice(list(BINARY))]


@unittest.skipUnless(platform.system() == "Linux" and platform.machine() in ("x86_64", "AMD64"),
                     "the compiled programs are x86-64 Linux executables")
class RattleExprcTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        build = subprocess.run([LAKE, "exe", "zensin", "build", "rattle_port/zsrc/rattle_exprc.zs",
                                "--proofs-dir", "rattle_port/proofs"],
                               cwd=ROOT_DIR, capture_output=True, text=True)
        if "[VERIFIED]" not in build.stdout + build.stderr:
            raise AssertionError("rattle_exprc.zs did not pass its proof gate:\n" + build.stdout + build.stderr)
        CLI.parent.mkdir(parents=True, exist_ok=True)
        subprocess.run([CC, "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", "-D_POSIX_C_SOURCE=200809L",
                        str(ROOT_DIR / "build" / "c" / "rattle_exprc.c"),
                        str(ROOT_DIR / "rattle_port" / "zsrc" / "rattle_exprc_cli.c"), "-o", str(CLI)],
                       check=True)
        cls.tmp = tempfile.TemporaryDirectory()

    @classmethod
    def tearDownClass(cls) -> None:
        cls.tmp.cleanup()

    def compile_and_run(self, source: str) -> tuple[int, str, str]:
        """(compiler's exit code, what the program prints, what --interpret prints)"""
        c = subprocess.run([str(CLI)], input=source.encode(), capture_output=True)
        if c.returncode != 0:
            return c.returncode, "", ""
        program = Path(self.tmp.name) / "program"
        program.write_bytes(c.stdout)
        program.chmod(0o755)
        ran = subprocess.run([str(program)], capture_output=True, timeout=10)
        self.assertEqual(ran.returncode, 0)
        i = subprocess.run([str(CLI), "--interpret"], input=source.encode(), capture_output=True)
        return 0, ran.stdout.decode(), i.stdout.decode()

    def check(self, source: str) -> None:
        want = evaluate(source.split())
        rc, printed, interpreted = self.compile_and_run(source)
        if want is None:
            self.assertEqual(rc, 1, source)
        else:
            line = f"{signed(want)}\n"
            self.assertEqual((rc, printed, interpreted), (0, line, line), source)

    def test_readme(self) -> None:
        self.assertEqual(self.compile_and_run("1 2 add 7 mul neg")[1], "-21\n")

    def test_numbers(self) -> None:
        for w in ["0", "-0", "+0", "+5", "-5", "007", "9223372036854775807", "-9223372036854775808",
                  "9223372036854775808", "-9223372036854775809", "18446744073709551615", "+", "-",
                  "--5", "+-5", "5-", "1e3", "0x10", "x", ""]:
            with self.subTest(word=w):
                self.check(w)

    def test_syntax(self) -> None:
        for src in ["add", "1 add", "1 2", "1 neg neg not", " \t1\n2\r\nsub ", "1 2 3 add",
                    "1 2 ADD", "1 2 addd", "1 2 ad", "4 or", "3 4 or"]:
            with self.subTest(src=src):
                self.check(src)

    def test_extremes(self) -> None:
        for src in ["-9223372036854775808 neg", "-9223372036854775808 1 sub",
                    "9223372036854775807 1 add", "4294967296 4294967296 mul", "2147483648",
                    "-2147483648", "-2147483649", "0 not", "-1 1 mul"]:
            with self.subTest(src=src):
                self.check(src)

    def test_random(self) -> None:
        rng = random.Random(2026)
        for i in range(300):
            src = " ".join(random_expr(rng, rng.randrange(1, 40)))
            with self.subTest(i=i):
                self.check(src)

    def test_deep(self) -> None:
        # Long chains in both directions, so the program's stack and the compiler's tasks grow.
        self.check(" ".join(["1"] * 2000 + ["add"] * 1999))
        self.check("1 " + " ".join(["2 add"] * 2000))
        self.check("5 " + " ".join(["neg"] * 3001))


if __name__ == "__main__":
    unittest.main()
