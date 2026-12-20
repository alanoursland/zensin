"""The parallel chunks example ported from Rattle (rattle_port/zsrc/rattle_chunks.zs).

Builds the module through the proof gate, links it with its pthreads host, and runs the ported
test, which checks that every chunk gets one call with its own number and elements. It runs once
normally and once under ThreadSanitizer, which would report a data race between chunks. Not
derived from Rattle.

Copyright (c) 2026 Alan Oursland. MIT License, see LICENSE at the repository root."""
import os
import shutil
import subprocess
import unittest
from pathlib import Path

ROOT_DIR = Path(__file__).resolve().parent.parent
LAKE = shutil.which("lake") or str(Path.home() / ".elan" / "bin" / "lake")
CC = os.environ.get("CC", "cc")
OUT = ROOT_DIR / "build" / "chunks"
SOURCES = [str(ROOT_DIR / "build" / "c" / "rattle_chunks.c"),
           str(ROOT_DIR / "rattle_port" / "zsrc" / "rattle_chunks_host.c")]


class RattleChunksTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        build = subprocess.run([LAKE, "exe", "zensin", "build", "rattle_port/zsrc/rattle_chunks.zs",
                                "--proofs-dir", "rattle_port/proofs"],
                               cwd=ROOT_DIR, capture_output=True, text=True)
        if "[VERIFIED]" not in build.stdout + build.stderr:
            raise AssertionError("rattle_chunks.zs did not pass its proof gate:\n" + build.stdout + build.stderr)
        OUT.mkdir(parents=True, exist_ok=True)

    def build_and_run(self, name: str, flags: list[str]) -> subprocess.CompletedProcess:
        binary = OUT / name
        subprocess.run([CC, "-std=c11", "-pthread", "-D_POSIX_C_SOURCE=200809L", *flags, *SOURCES,
                        "-o", str(binary)], check=True)
        return subprocess.run([str(binary)], capture_output=True, text=True, timeout=300)

    def test_each_chunk(self) -> None:
        run = self.build_and_run("rattle-chunks", ["-O2", "-Wall", "-Wextra", "-Werror"])
        self.assertEqual(run.returncode, 0, run.stderr)

    def test_no_data_races(self) -> None:
        probe = subprocess.run([CC, "-fsanitize=thread", "-x", "c", "-", "-o", os.devnull],
                               input="int main(void){return 0;}", capture_output=True, text=True)
        if probe.returncode != 0:
            self.skipTest("the C compiler has no ThreadSanitizer")
        run = self.build_and_run("rattle-chunks-tsan", ["-O1", "-g", "-fsanitize=thread"])
        self.assertEqual(run.returncode, 0, run.stderr)
        self.assertNotIn("ThreadSanitizer", run.stderr)


if __name__ == "__main__":
    unittest.main()
