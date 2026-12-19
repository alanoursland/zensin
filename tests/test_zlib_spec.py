"""Tests of the zlib specification in specs/Deflate/Zlib.lean, run through `deflate-spec --zlib`.

Python's zlib module is the oracle, used as a black box, as in test_deflate_spec.py. The
specification is meant to accept exactly the zlib streams (RFC 1950) that zlib 1.3 accepts, with
or without a preset dictionary, and to decompress them the same way.
"""

from __future__ import annotations

import random
import struct
import subprocess
import tempfile
import unittest
import zlib
from pathlib import Path

from test_deflate_spec import BIN, FIXED_DIST, FIXED_LIT, LAKE, ROOT_DIR, Bits, check_oracle, put, raw_deflate


def run_spec(stream: bytes, dictionary: bytes | None = None) -> tuple[bool, bytes, str]:
    """Returns (accepted, output, detail): detail is `consumed N` or `error NAME`."""
    args = [str(BIN), "--zlib"]
    with tempfile.TemporaryDirectory() as tmp:
        if dictionary is not None:
            path = Path(tmp) / "dictionary"
            path.write_bytes(dictionary)
            args += ["--dictionary", str(path)]
        proc = subprocess.run(args, input=stream, capture_output=True, check=False)
    return proc.returncode == 0, proc.stdout, proc.stderr.decode().strip()


def run_zlib(stream: bytes, dictionary: bytes | None = None) -> tuple[bool, bytes, str]:
    d = zlib.decompressobj() if dictionary is None else zlib.decompressobj(zdict=dictionary)
    try:
        out = d.decompress(stream)
    except zlib.error as e:
        return False, b"", str(e)
    if not d.eof:
        return False, b"", "incomplete stream"
    return True, out, f"consumed {len(stream) - len(d.unused_data)}"


def header(cm: int = 8, cinfo: int = 7, fdict: int = 0, flevel: int = 2, fcheck: int | None = None) -> bytes:
    """CMF and FLG (RFC 1950 §2.2), with a correct FCHECK unless one is given."""
    cmf = cinfo << 4 | cm
    flg = flevel << 6 | fdict << 5
    if fcheck is None:
        fcheck = -(cmf * 256 + flg) % 31
    return bytes([cmf, flg | fcheck])


def adler(data: bytes) -> bytes:
    return struct.pack(">I", zlib.adler32(data))


def wrap(body: bytes, data: bytes, **kw: int) -> bytes:
    return header(**kw) + body + adler(data)


def compress_with(data: bytes, dictionary: bytes, level: int = 6) -> bytes:
    c = zlib.compressobj(level, zdict=dictionary)
    return c.compress(data) + c.flush()


@unittest.skipUnless(LAKE, "requires lake (Lean 4)")
class TestZlibSpec(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        check_oracle()
        subprocess.run([LAKE, "build", "deflate-spec"], cwd=ROOT_DIR, check=True, capture_output=True)

    def assert_decodes(self, stream: bytes, expected: bytes, dictionary: bytes | None = None) -> None:
        ok, out, detail = run_spec(stream, dictionary)
        self.assertTrue(ok, f"spec rejected: {detail}")
        self.assertEqual(out, expected)
        z_ok, z_out, z_detail = run_zlib(stream, dictionary)
        self.assertTrue(z_ok, f"zlib rejected: {z_detail}")
        self.assertEqual(z_out, expected)
        self.assertEqual(detail, z_detail)

    def assert_rejects(self, stream: bytes, error: str, dictionary: bytes | None = None) -> None:
        ok, _, detail = run_spec(stream, dictionary)
        self.assertFalse(ok)
        self.assertEqual(detail, f"error Deflate.Zlib.Error.{error}")
        z_ok, _, z_detail = run_zlib(stream, dictionary)
        self.assertFalse(z_ok, f"zlib accepted it ({z_detail})")

    # Round trips, and what the stream takes up.

    def test_round_trips(self) -> None:
        rng = random.Random(1950)
        inputs = [
            b"",
            b"a",
            bytes(range(256)) * 4,
            b"the quick brown fox jumps over the lazy dog. " * 300,
            bytes(rng.randrange(256) for _ in range(40000)),
        ]
        for i, data in enumerate(inputs):
            for level in (0, 1, 6, 9):
                with self.subTest(input=i, level=level):
                    self.assert_decodes(zlib.compress(data, level), data)

    def test_bytes_after_the_stream_are_not_consumed(self) -> None:
        stream = zlib.compress(b"payload " * 20)
        self.assert_decodes(stream + b"\x00 trailer", b"payload " * 20)
        self.assertEqual(run_spec(stream + b"xyz")[2], f"consumed {len(stream)}")

    def test_truncated_streams_are_rejected(self) -> None:
        stream = zlib.compress(b"truncate me, " * 50)
        for cut in range(len(stream)):
            with self.subTest(cut=cut):
                self.assertFalse(run_spec(stream[:cut])[0])
                self.assertFalse(run_zlib(stream[:cut])[0])
        self.assert_rejects(stream[:-1], "truncated")
        self.assert_rejects(b"\x78", "truncated")

    # §2.2: CMF and FLG.

    def test_compression_methods_other_than_8(self) -> None:
        body, data = raw_deflate(b"cm"), b"cm"
        for cm in range(16):
            if cm != 8:
                with self.subTest(cm=cm):
                    self.assert_rejects(wrap(body, data, cm=cm), "compressionMethod")

    def test_window_sizes(self) -> None:
        body, data = raw_deflate(b"window"), b"window"
        for cinfo in range(16):
            with self.subTest(cinfo=cinfo):
                if cinfo <= 7:
                    self.assert_decodes(wrap(body, data, cinfo=cinfo), data)
                else:
                    self.assert_rejects(wrap(body, data, cinfo=cinfo), "windowSize")

    def test_header_check(self) -> None:
        body, data = raw_deflate(b"check"), b"check"
        for fcheck in range(32):
            with self.subTest(fcheck=fcheck):
                cmf, flg = header()
                if (cmf * 256 + (flg & ~31 | fcheck)) % 31 == 0:
                    self.assert_decodes(wrap(body, data, fcheck=fcheck), data)
                else:
                    self.assert_rejects(wrap(body, data, fcheck=fcheck), "headerCheck")

    def test_flevel_is_ignored(self) -> None:
        body, data = raw_deflate(b"level"), b"level"
        for flevel in range(4):
            with self.subTest(flevel=flevel):
                self.assert_decodes(wrap(body, data, flevel=flevel), data)

    def test_order_of_header_checks(self) -> None:
        # FCHECK first, then CM, then CINFO.
        self.assert_rejects(header(cm=9, cinfo=8, fcheck=0) + b"\x00" * 8, "headerCheck")
        self.assert_rejects(header(cm=9, cinfo=8) + b"\x00" * 8, "compressionMethod")

    def test_window_size_is_not_enforced(self) -> None:
        # DECISION (zlib): CINFO = 0 declares a 256-byte window, but a distance of 3000 is accepted.
        rng = random.Random(7)
        blob = bytes(rng.randrange(256) for _ in range(3000))
        data = blob + blob[:100]
        self.assert_decodes(wrap(raw_deflate(data), data, cinfo=0), data)

    # §2.2: ADLER32.

    def test_data_check(self) -> None:
        data = b"checksum " * 30
        stream = zlib.compress(data)
        for bit in range(32):
            bad = bytearray(stream)
            bad[len(stream) - 4 + bit // 8] ^= 1 << (bit % 8)
            with self.subTest(bit=bit):
                self.assert_rejects(bytes(bad), "dataCheck")

    def test_adler32_of_long_input(self) -> None:
        # Long enough for both sums to wrap modulo 65521 many times.
        data = bytes([255]) * 70000
        self.assert_decodes(zlib.compress(data), data)

    # §2.2 and §2.3: FDICT and DICTID.

    def test_preset_dictionary(self) -> None:
        dictionary = b"the quick brown fox jumps over the lazy dog"
        data = b"the lazy dog jumps over the quick brown fox"
        stream = compress_with(data, dictionary)
        self.assertEqual(stream[1] & 0x20, 0x20)
        self.assert_decodes(stream, data, dictionary)
        self.assert_rejects(stream, "needDictionary")
        self.assert_rejects(stream, "wrongDictionary", b"another dictionary")
        self.assert_rejects(stream, "wrongDictionary", b"")

    def test_empty_preset_dictionary(self) -> None:
        stream = header(fdict=1) + adler(b"") + raw_deflate(b"abc") + adler(b"abc")
        self.assert_decodes(stream, b"abc", b"")
        self.assert_rejects(stream, "needDictionary")

    def test_dictionary_is_ignored_without_fdict(self) -> None:
        self.assert_decodes(zlib.compress(b"no dictionary"), b"no dictionary", b"unused")

    def test_checksum_excludes_dictionary(self) -> None:
        dictionary = b"dictionary"
        stream = header(fdict=1) + adler(dictionary) + raw_deflate(b"abc") + adler(dictionary + b"abc")
        self.assert_rejects(stream, "dataCheck", dictionary)

    def test_copy_into_dictionary(self) -> None:
        # <length 3, distance 3> right after the dictionary copies its last 3 bytes.
        dictionary = b"xyzabc"
        w = Bits().value(1, 1).value(1, 2)
        put(w, FIXED_LIT, 257)  # length 3
        put(w, FIXED_DIST, 2)  # distance 3
        put(w, FIXED_LIT, 256)
        stream = header(fdict=1) + adler(dictionary) + w.bytes() + adler(b"abc")
        self.assert_decodes(stream, b"abc", dictionary)

    def test_copy_before_dictionary(self) -> None:
        dictionary = b"ab"
        w = Bits().value(1, 1).value(1, 2)
        put(w, FIXED_LIT, 257)  # length 3
        put(w, FIXED_DIST, 2)  # distance 3
        put(w, FIXED_LIT, 256)
        stream = header(fdict=1) + adler(dictionary) + w.bytes() + adler(b"aba")
        ok, _, detail = run_spec(stream, dictionary)
        self.assertFalse(ok)
        self.assertEqual(detail, "error Deflate.Zlib.Error.deflate (Deflate.Error.distanceTooFar)")
        self.assertFalse(run_zlib(stream, dictionary)[0])

    def test_dictionary_longer_than_window(self) -> None:
        rng = random.Random(32768)
        dictionary = bytes(rng.randrange(256) for _ in range(40000))
        data = dictionary[-300:] + dictionary[-32768:-32000]
        self.assert_decodes(compress_with(data, dictionary), data, dictionary)

    def test_truncated_dictionary_id(self) -> None:
        self.assert_rejects(header(fdict=1) + b"\x00\x00\x00", "truncated", b"")

    # Mutated streams.

    def test_mutated_streams_agree_with_zlib(self) -> None:
        rng = random.Random(1953)
        dictionary = b"a dictionary of words: the quick brown fox jumps over the lazy dog " * 3
        seeds: list[tuple[bytes, bytes | None]] = []
        for n in (1, 10, 300, 3000):
            for data in (bytes(rng.randrange(256) for _ in range(n)), (b"the lazy dog, the quick fox " * 200)[:n]):
                for level in (1, 9):
                    seeds.append((zlib.compress(data, level), None))
                    seeds.append((compress_with(data, dictionary, level), dictionary))
        for i in range(1000):
            seed, dic = rng.choice(seeds)
            stream = bytearray(seed)
            for _ in range(rng.randint(1, 3)):
                j = rng.randrange(len(stream))
                stream[j] ^= 1 << rng.randrange(8)
            stream = bytes(stream)
            ok, out, detail = run_spec(stream, dic)
            z_ok, z_out, z_detail = run_zlib(stream, dic)
            with self.subTest(case=i, stream=stream.hex(), dictionary=dic is not None):
                self.assertEqual(ok, z_ok, f"spec: {detail}; zlib: {z_detail}")
                if ok:
                    self.assertEqual((out, detail), (z_out, z_detail))


if __name__ == "__main__":
    unittest.main()
