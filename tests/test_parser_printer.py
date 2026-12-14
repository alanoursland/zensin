"""Tests for Zs-0 1-token local disambiguation, LL(1) parser, and invertible pretty-printer."""

from pathlib import Path
import unittest
from zsc.lexer import LexError
from zsc.parser import ParseError, parse
from zsc.printer import print_program


EXAMPLES_DIR = Path(__file__).resolve().parent.parent / "examples"


class TestParserAndInvertiblePrinter(unittest.TestCase):
    def assertRoundTrip(self, source: str) -> None:
        ast1 = parse(source)
        printed1 = print_program(ast1)
        ast2 = parse(printed1)
        printed2 = print_program(ast2)
        self.assertEqual(ast1, ast2, f"AST mismatch after pretty-print:\n{printed1}")
        self.assertEqual(printed1, printed2, "Pretty-printer is not idempotent")

    def test_all_example_files_roundtrip_invertibly(self) -> None:
        zs_files = sorted(EXAMPLES_DIR.glob("*.zs"))
        self.assertGreaterEqual(len(zs_files), 5)
        for path in zs_files:
            with self.subTest(example=path.name):
                self.assertRoundTrip(path.read_text(encoding="utf-8"))

    def test_hash_and_at_prefix_vs_postfix_disambiguation(self) -> None:
        src = """
        mem slots[8]

        fn inc(p: u64##) {
            @@p = @@p + 1
        }

        fn run(cb: (fn(u64#) -> ())#) -> (res: u64) {
            let x: u64 = 0x10_20
            let p: u64# = #x
            let pp: u64## = #p
            inc(pp)
            (@cb)(#slots[0])
            return @p
        }
        """
        self.assertRoundTrip(src)

    def test_nested_block_comments_and_multiline_parens(self) -> None:
        src = """
        /* Outer comment
           /* Nested inner comment with fake tokens: fn let must @ # */
           Still outer */
        pred InWindow(
            x: u64,
            lo: u64,
            hi: u64
        ) {
            (x >= lo) && (x <= hi)
        }

        fn clamp(
            val: u64,
            lo: u64,
            hi: u64
        ) -> (out: u64)
        where (
            lo <= hi,
            out: InWindow(lo, hi)
        ) {
            if val < lo {
                return lo
            } else if val > hi {
                return hi
            } else {
                return val
            }
        }
        """
        self.assertRoundTrip(src)

    def test_chained_comparisons_rejected(self) -> None:
        with self.assertRaises(ParseError):
            parse("fn bad(a: u64, b: u64, c: u64) -> bool { return a < b < c }")

    def test_unterminated_block_comment_rejected(self) -> None:
        with self.assertRaises(LexError):
            parse("/* outer /* nested */ missing close\nfn f() {}")

    def test_u64_overflow_literal_rejected(self) -> None:
        with self.assertRaises(ParseError):
            parse("const TOO_BIG = 0x1_0000_0000_0000_0000\n")


if __name__ == "__main__":
    unittest.main()
