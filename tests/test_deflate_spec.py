"""Tests of the DEFLATE specification in specs/Deflate, run through its `deflate-spec` executable.

Python's zlib module is the oracle, used as a black box. The specification is meant to accept
exactly the streams that zlib 1.3 accepts, and to decode them the same way. Each test of a
decision in specs/Deflate/README.md builds its stream bit by bit and checks both what the
specification does and what zlib does.
"""

from __future__ import annotations

import random
import re
import shutil
import subprocess
import unittest
import zlib
from pathlib import Path

ROOT_DIR = Path(__file__).resolve().parent.parent
BIN = ROOT_DIR / "build" / "lean" / ".lake" / "bin" / "deflate-spec"
LAKE = shutil.which("lake")

# The specification's DECISION (zlib) rules describe zlib 1.3, found by black-box tests of it.
# Other versions, and forks such as zlib-ng (which reports versions like "1.3.0.zlib-ng"),
# may accept different streams, so comparing against them would give misleading failures.
ORACLE_VERSION = re.compile(r"1\.3(\.\d+)*")


def check_oracle() -> None:
    version = zlib.ZLIB_RUNTIME_VERSION
    if not ORACLE_VERSION.fullmatch(version):
        raise RuntimeError(
            f"these tests compare against zlib 1.3.x, but Python's zlib module uses zlib {version}. "
            "The specification's DECISION (zlib) rules were found by testing zlib 1.3, so first "
            "check them against this version (see specs/Deflate/README.md), then update ORACLE_VERSION."
        )


def run_spec(stream: bytes) -> tuple[bool, bytes, str]:
    """Returns (accepted, output, detail): detail is `consumed N` or `error NAME`."""
    proc = subprocess.run([str(BIN)], input=stream, capture_output=True, check=False)
    return proc.returncode == 0, proc.stdout, proc.stderr.decode().strip()


def run_zlib(stream: bytes) -> tuple[bool, bytes, str]:
    d = zlib.decompressobj(-15)
    try:
        out = d.decompress(stream)
    except zlib.error as e:
        return False, b"", str(e)
    if not d.eof:
        return False, b"", "incomplete stream"
    return True, out, f"consumed {len(stream) - len(d.unused_data)}"


def raw_deflate(data: bytes, level: int = 6, strategy: int = zlib.Z_DEFAULT_STRATEGY) -> bytes:
    c = zlib.compressobj(level, zlib.DEFLATED, -15, 8, strategy)
    return c.compress(data) + c.flush()


class Bits:
    """Writes a stream as RFC 1951 §3.1.1 packs it."""

    def __init__(self) -> None:
        self.bits: list[int] = []

    def value(self, v: int, n: int) -> "Bits":
        """A data element of n bits, least-significant bit first."""
        self.bits += [(v >> i) & 1 for i in range(n)]
        return self

    def code(self, c: int, n: int) -> "Bits":
        """A Huffman code of n bits, most-significant bit first."""
        self.bits += [(c >> (n - 1 - i)) & 1 for i in range(n)]
        return self

    def align(self, fill: int = 0) -> "Bits":
        while len(self.bits) % 8:
            self.bits.append(fill)
        return self

    def raw(self, data: bytes) -> "Bits":
        for b in data:
            self.value(b, 8)
        return self

    def bytes(self) -> bytes:
        bits = self.bits + [0] * (-len(self.bits) % 8)
        return bytes(sum(bits[i + j] << j for j in range(8)) for i in range(0, len(bits), 8))


def canonical(lens: list[int]) -> dict[int, tuple[int, int]]:
    """RFC 1951 §3.2.2: symbol -> (code, length) for each symbol whose length isn't 0."""
    bl_count = [0] * 16
    for n in lens:
        if n:
            bl_count[n] += 1
    next_code = [0] * 16
    code = 0
    for bits in range(1, 16):
        code = (code + bl_count[bits - 1]) << 1
        next_code[bits] = code
    out = {}
    for s, n in enumerate(lens):
        if n:
            out[s] = (next_code[n], n)
            next_code[n] += 1
    return out


FIXED_LIT = canonical([8] * 144 + [9] * 112 + [7] * 24 + [8] * 8)
FIXED_DIST = canonical([5] * 32)
# A complete code-length code: 13 lengths of 4 bits and 6 of 5 bits.
CL_LENS = [4] * 13 + [5] * 6
CL_CODE = canonical(CL_LENS)
CL_ORDER = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15]


def put(w: Bits, table: dict[int, tuple[int, int]], sym: int) -> None:
    c, n = table[sym]
    w.code(c, n)


def dynamic_header(
    w: Bits, final: int, hlit: int, hdist: int, seq: list[tuple[int, int]], cl_lens: list[int] = CL_LENS
) -> None:
    """A dynamic block's header. seq is the code-length symbols, with each one's extra bits."""
    w.value(final, 1).value(2, 2)
    w.value(hlit - 257, 5).value(hdist - 1, 5).value(19 - 4, 4)
    for s in CL_ORDER:
        w.value(cl_lens[s], 3)
    cl_code = canonical(cl_lens)
    extra = {16: 2, 17: 3, 18: 7}
    for sym, x in seq:
        put(w, cl_code, sym)
        if sym in extra:
            w.value(x, extra[sym])


def plain(lens: list[int]) -> list[tuple[int, int]]:
    return [(n, 0) for n in lens]


def dynamic_stream(
    lit_lens: list[int], dist_lens: list[int], symbols: list[tuple[str, int, int]], cl_lens: list[int] = CL_LENS
) -> bytes:
    """A final dynamic block. symbols: ('lit', byte, 0), ('copy', length symbol, distance symbol)
    with zero extra bits, or ('end', 0, 0)."""
    w = Bits()
    dynamic_header(w, 1, len(lit_lens), len(dist_lens), plain(lit_lens + dist_lens), cl_lens)
    lit, dist = canonical(lit_lens), canonical(dist_lens)
    for kind, a, b in symbols:
        if kind == "lit":
            put(w, lit, a)
        elif kind == "copy":
            put(w, lit, a)
            put(w, dist, b)
        else:
            put(w, lit, 256)
    return w.bytes()


def lit_lens_for(symbols: dict[int, int]) -> list[int]:
    lens = [0] * 257
    for s, n in symbols.items():
        while len(lens) <= s:
            lens.append(0)
        lens[s] = n
    return lens


@unittest.skipUnless(LAKE, "requires lake (Lean 4)")
class TestDeflateSpec(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        check_oracle()
        subprocess.run([LAKE, "build", "deflate-spec"], cwd=ROOT_DIR, check=True, capture_output=True)

    def assert_decodes(self, stream: bytes, expected: bytes) -> None:
        ok, out, detail = run_spec(stream)
        self.assertTrue(ok, f"spec rejected: {detail}")
        self.assertEqual(out, expected)
        z_ok, z_out, z_detail = run_zlib(stream)
        self.assertTrue(z_ok, f"zlib rejected: {z_detail}")
        self.assertEqual(z_out, expected)
        self.assertEqual(detail, z_detail)

    def assert_rejects(self, stream: bytes, error: str) -> None:
        ok, _, detail = run_spec(stream)
        self.assertFalse(ok)
        self.assertEqual(detail, f"error Deflate.Error.{error}")
        z_ok, _, z_detail = run_zlib(stream)
        self.assertFalse(z_ok, f"zlib accepted it ({z_detail})")

    # Round trips through zlib's compressor.

    def test_round_trips(self) -> None:
        rng = random.Random(1951)
        inputs = [
            b"",
            b"a",
            bytes(range(256)),
            b"x" * 1000,
            (b"the quick brown fox jumps over the lazy dog. " * 400),
            bytes(rng.randrange(256) for _ in range(5000)),
            bytes(rng.randrange(4) for _ in range(20000)),
            bytes(rng.randrange(256) for _ in range(70000)),  # stored blocks of 65535 bytes and more
        ]
        strategies = [zlib.Z_DEFAULT_STRATEGY, zlib.Z_FILTERED, zlib.Z_HUFFMAN_ONLY, zlib.Z_RLE, zlib.Z_FIXED]
        for i, data in enumerate(inputs):
            for level in (0, 1, 6, 9):
                for strategy in strategies:
                    if len(data) > 20000 and (level, strategy) not in ((0, 0), (6, 0)):
                        continue
                    with self.subTest(input=i, level=level, strategy=strategy):
                        self.assert_decodes(raw_deflate(data, level, strategy), data)

    def test_bytes_after_the_stream_are_not_consumed(self) -> None:
        stream = raw_deflate(b"payload " * 20)
        ok, out, detail = run_spec(stream + b"\x01\x02\x03 trailer")
        self.assertTrue(ok)
        self.assertEqual(out, b"payload " * 20)
        self.assertEqual(detail, f"consumed {len(stream)}")

    def test_truncated_streams_are_rejected(self) -> None:
        stream = raw_deflate(b"truncate me, " * 50)
        for cut in range(len(stream)):
            with self.subTest(cut=cut):
                self.assertFalse(run_spec(stream[:cut])[0])

    # §3.2.3 and §3.2.4.

    def test_reserved_block_type(self) -> None:
        self.assert_rejects(Bits().value(1, 1).value(3, 2).bytes(), "reservedBlockType")

    def test_stored_block_length_mismatch(self) -> None:
        w = Bits().value(1, 1).value(0, 2).align().value(1, 16).value(0, 16).raw(b"a")
        self.assert_rejects(w.bytes(), "storedLengthMismatch")

    def test_stored_block_ignores_padding_bits(self) -> None:
        w = Bits().value(1, 1).value(0, 2).align(fill=1).value(2, 16).value(0xFFFF - 2, 16).raw(b"ab")
        self.assert_decodes(w.bytes(), b"ab")

    def test_overlapping_copy(self) -> None:
        # §3.2.3: after X, Y, <length = 5, distance = 2> adds X, Y, X, Y, X.
        w = Bits().value(1, 1).value(1, 2)
        put(w, FIXED_LIT, ord("X"))
        put(w, FIXED_LIT, ord("Y"))
        put(w, FIXED_LIT, 259)  # length 5
        put(w, FIXED_DIST, 1)  # distance 2
        put(w, FIXED_LIT, 256)
        self.assert_decodes(w.bytes(), b"XYXYXYX")

    def test_copy_across_blocks(self) -> None:
        w = Bits().value(0, 1).value(0, 2).align().value(3, 16).value(0xFFFF - 3, 16).raw(b"abc")
        w.value(1, 1).value(1, 2)
        put(w, FIXED_LIT, 257)  # length 3
        put(w, FIXED_DIST, 2)  # distance 3
        put(w, FIXED_LIT, 256)
        self.assert_decodes(w.bytes(), b"abcabc")

    def test_distance_before_start_of_output(self) -> None:
        w = Bits().value(1, 1).value(1, 2)
        put(w, FIXED_LIT, ord("a"))
        put(w, FIXED_LIT, 257)
        put(w, FIXED_DIST, 1)  # distance 2, but there is 1 byte of output
        self.assert_rejects(w.bytes(), "distanceTooFar")

    # §3.2.5 and §3.2.6.

    def test_extra_bits_are_least_significant_first(self) -> None:
        # Length symbol 273 covers 35-42 with 3 extra bits; the value 1 means length 36.
        w = Bits().value(1, 1).value(1, 2)
        put(w, FIXED_LIT, ord("z"))
        put(w, FIXED_LIT, 273)
        w.value(1, 3)
        put(w, FIXED_DIST, 0)
        put(w, FIXED_LIT, 256)
        self.assert_decodes(w.bytes(), b"z" * 37)

    def test_length_symbol_284_with_extra_31(self) -> None:
        # DECISION (zlib): length 258. The RFC's table gives 284 the range 227-257.
        w = Bits().value(1, 1).value(1, 2)
        put(w, FIXED_LIT, ord("q"))
        put(w, FIXED_LIT, 284)
        w.value(31, 5)
        put(w, FIXED_DIST, 0)
        put(w, FIXED_LIT, 256)
        self.assert_decodes(w.bytes(), b"q" * 259)

    def test_literal_length_symbols_286_and_287(self) -> None:
        for sym in (286, 287):
            with self.subTest(sym=sym):
                w = Bits().value(1, 1).value(1, 2)
                put(w, FIXED_LIT, ord("q"))
                put(w, FIXED_LIT, sym)
                put(w, FIXED_DIST, 0)
                put(w, FIXED_LIT, 256)
                self.assert_rejects(w.bytes(), "invalidLength")

    def test_distance_symbols_30_and_31(self) -> None:
        for sym in (30, 31):
            with self.subTest(sym=sym):
                w = Bits().value(1, 1).value(1, 2)
                put(w, FIXED_LIT, ord("q"))
                put(w, FIXED_LIT, 257)
                put(w, FIXED_DIST, sym)
                put(w, FIXED_LIT, 256)
                self.assert_rejects(w.bytes(), "invalidDistanceSymbol")

    # §3.2.7.

    LIT4 = lit_lens_for({ord("A"): 2, ord("B"): 2, 256: 2, 257: 2})  # complete

    def test_dynamic_block(self) -> None:
        stream = dynamic_stream(self.LIT4, [1, 1], [("lit", 65, 0), ("lit", 66, 0), ("copy", 257, 1), ("end", 0, 0)])
        self.assert_decodes(stream, b"ABABA")

    def test_single_distance_code_of_one_bit(self) -> None:
        stream = dynamic_stream(self.LIT4, [1], [("lit", 65, 0), ("copy", 257, 0), ("end", 0, 0)])
        self.assert_decodes(stream, b"AAAA")

    def test_no_distance_codes(self) -> None:
        # §3.2.7 and erratum 8429 describe one distance code length of 0. Any number of them,
        # all 0, means the same: no distance codes.
        lit = lit_lens_for({ord("A"): 1, 256: 1})
        for count in (1, 2, 30):
            with self.subTest(count=count):
                stream = dynamic_stream(lit, [0] * count, [("lit", 65, 0), ("lit", 65, 0), ("end", 0, 0)])
                self.assert_decodes(stream, b"AA")

    def test_length_symbol_with_no_distance_codes(self) -> None:
        lit = lit_lens_for({ord("A"): 2, 256: 2, 257: 1})
        w = Bits()
        dynamic_header(w, 1, len(lit), 1, plain(lit + [0]))
        lit_code = canonical(lit)
        put(w, lit_code, ord("A"))
        put(w, lit_code, 257)  # a distance code would follow, but there is none
        w.value(0, 16)
        put(w, lit_code, 256)
        stream = w.bytes()
        ok, _, detail = run_spec(stream)
        self.assertFalse(ok, detail)
        self.assertFalse(run_zlib(stream)[0])

    def test_thirty_distance_codes(self) -> None:
        # HDIST + 1 = 30, with a complete code: 28 codes of 5 bits and two of 4.
        lit = lit_lens_for({ord("A"): 1, 256: 1})
        stream = dynamic_stream(lit, [5] * 28 + [4, 4], [("lit", 65, 0), ("end", 0, 0)])
        self.assert_decodes(stream, b"A")

    def test_thirty_one_and_thirty_two_distance_codes(self) -> None:
        # DECISION (zlib): rejected. The RFC allows HDIST + 1 of up to 32.
        lit = lit_lens_for({ord("A"): 1, 256: 1})
        for count in (31, 32):
            with self.subTest(count=count):
                dist = [5] * 32 if count == 32 else [5] * 30 + [4]  # complete codes
                stream = dynamic_stream(lit, dist, [("lit", 65, 0), ("end", 0, 0)])
                self.assert_rejects(stream, "tooManyDistanceCodes")

    def test_more_than_286_literal_length_codes(self) -> None:
        lit = lit_lens_for({ord("A"): 1, 256: 1}) + [0] * (287 - 257)
        stream = dynamic_stream(lit, [1], [("lit", 65, 0), ("end", 0, 0)])
        self.assert_rejects(stream, "tooManyLiteralLengthCodes")

    def test_repeat_crosses_into_distance_lengths(self) -> None:
        # 'A' has length 1, and 256 has length 2. Then a 16 repeats that 2 three times: once
        # for 257, the last literal/length symbol, and twice for distance symbols 0 and 1.
        lit = lit_lens_for({ord("A"): 1, 256: 2, 257: 2})
        dist = [2, 2, 2, 2]
        seq = [(18, 65 - 11), (1, 0), (18, 138 - 11), (18, 52 - 11), (2, 0), (16, 0), (2, 0), (2, 0)]
        w = Bits()
        dynamic_header(w, 1, len(lit), len(dist), seq)
        lit_code, dist_code = canonical(lit), canonical(dist)
        put(w, lit_code, ord("A"))
        put(w, lit_code, 257)  # length 3
        put(w, dist_code, 0)  # distance 1
        put(w, lit_code, 256)
        self.assert_decodes(w.bytes(), b"AAAA")

    def test_repeat_without_previous_length(self) -> None:
        w = Bits()
        dynamic_header(w, 1, 257, 1, [(16, 0)])
        self.assert_rejects(w.bytes(), "repeatWithoutPrevious")

    def test_repeat_past_the_last_length(self) -> None:
        w = Bits()
        dynamic_header(w, 1, 257, 1, [(18, 138 - 11), (18, 138 - 11)])  # 276 zeros > 258
        self.assert_rejects(w.bytes(), "repeatOverrun")

    def test_repeat_after_a_run_of_zeros_repeats_zero(self) -> None:
        # §3.2.7: 16 copies "the previous code length", which after a 17 or an 18 is 0.
        lit = lit_lens_for({ord("A"): 1, 256: 1})
        seq = [(18, 65 - 11), (1, 0), (18, 138 - 11), (18, 46 - 11), (17, 0), (16, 0), (1, 0), (1, 0)]
        w = Bits()
        dynamic_header(w, 1, len(lit), 1, seq)
        lit_code = canonical(lit)
        put(w, lit_code, ord("A"))
        put(w, lit_code, 256)
        self.assert_decodes(w.bytes(), b"A")

    def test_no_end_of_block_code(self) -> None:
        # §3.2.7: every block ends with symbol 256. Without a code for it, a block can't end,
        # so the input runs out first, however long it is.
        lit = lit_lens_for({ord("A"): 1, ord("B"): 1})
        stream = dynamic_stream(lit, [1], [("lit", 65, 0), ("lit", 66, 0)])
        self.assert_rejects(stream, "truncated")
        self.assert_rejects(stream + bytes(range(256)) * 4, "truncated")

    def test_oversubscribed_code(self) -> None:
        lit = lit_lens_for({ord("A"): 1, ord("B"): 1, 256: 1})
        self.assert_rejects(dynamic_stream(lit, [1], [("end", 0, 0)]), "oversubscribedCode")

    # DECISION (zlib): incomplete codes. The RFC-strict reading would accept all of them.

    def test_incomplete_literal_length_code(self) -> None:
        lit = lit_lens_for({ord("A"): 1, 256: 2})  # the pattern 11 is unused
        stream = dynamic_stream(lit, [1], [("lit", 65, 0), ("end", 0, 0)])
        self.assert_rejects(stream, "incompleteCode")

    def test_single_literal_length_code_of_one_bit(self) -> None:
        stream = dynamic_stream(lit_lens_for({256: 1}), [1], [("end", 0, 0)])
        self.assert_decodes(stream, b"")

    def test_single_literal_length_code_of_two_bits(self) -> None:
        stream = dynamic_stream(lit_lens_for({256: 2}), [1], [("end", 0, 0)])
        self.assert_rejects(stream, "incompleteCode")

    def test_unused_bit_pattern_of_single_code(self) -> None:
        lit = lit_lens_for({256: 1})  # the code is 0; the pattern 1 is unused
        w = Bits()
        dynamic_header(w, 1, len(lit), 1, plain(lit + [1]))
        w.code(0x7FFF, 15)
        self.assert_rejects(w.bytes(), "invalidCode")

    def test_incomplete_distance_codes(self) -> None:
        for dist in ([2], [5], [1, 2], [2, 2], [0, 3]):
            with self.subTest(dist=dist):
                stream = dynamic_stream(self.LIT4, dist, [("lit", 65, 0), ("end", 0, 0)])
                self.assert_rejects(stream, "incompleteCode")

    def test_single_distance_code_of_one_bit_on_another_symbol(self) -> None:
        stream = dynamic_stream(self.LIT4, [0, 1], [("lit", 65, 0), ("lit", 66, 0), ("copy", 257, 1), ("end", 0, 0)])
        self.assert_decodes(stream, b"ABABA")

    def test_empty_code_length_code(self) -> None:
        # All 19 code-length lengths 0: zlib rejects it only later, but rejects it.
        w = Bits()
        dynamic_header(w, 1, 257, 1, [], cl_lens=[0] * 19)
        w.value(0, 3000)
        self.assert_rejects(w.bytes(), "incompleteCode")

    def test_incomplete_code_length_code(self) -> None:
        stream = dynamic_stream(self.LIT4, [1, 1], [("lit", 65, 0), ("end", 0, 0)], cl_lens=[5] * 19)
        self.assert_rejects(stream, "incompleteCode")

    # Mutated streams.

    def test_mutated_streams_agree_with_zlib(self) -> None:
        rng = random.Random(1952)
        seeds = []
        for n in (1, 10, 300, 3000):
            for data in (bytes(rng.randrange(256) for _ in range(n)), (b"the quick brown fox " * 200)[:n]):
                for level in (1, 9):
                    for strategy in (zlib.Z_DEFAULT_STRATEGY, zlib.Z_FIXED, zlib.Z_RLE):
                        seeds.append(raw_deflate(data, level, strategy))
        for i in range(1500):
            stream = bytearray(rng.choice(seeds))
            for _ in range(rng.randint(1, 3)):
                j = rng.randrange(len(stream))
                stream[j] ^= 1 << rng.randrange(8)
            stream = bytes(stream)
            ok, out, detail = run_spec(stream)
            z_ok, z_out, z_detail = run_zlib(stream)
            with self.subTest(case=i, stream=stream.hex()):
                self.assertEqual(ok, z_ok, f"spec: {detail}; zlib: {z_detail}")
                if ok:
                    self.assertEqual((out, detail), (z_out, z_detail))


if __name__ == "__main__":
    unittest.main()
