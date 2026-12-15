"""Self-Hosting Seed Verification:
Tests `examples/self_lexer.zs` (a Zs-0 lexical tokenizer written in Zs-0 itself!):
1. Tokenizes a rich `.zs` function snippet (keywords, `#` and `@`, `->`, `0x10_00`,
   `<=`, `&&`, `!=`, `//` comments, and `(...)` newline suppression).
2. Verifies 1-to-1 token stream match against the host Python `zsc.lexer.tokenize`!
3. Verifies bit-for-bit identical token streams across Python, GCC Freestanding C11,
   and Bare-Metal `#![no_std]` Rust!
"""

from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest
from zsc.codegen_c import emit_c
from zsc.codegen_py import load_python_module
from zsc.codegen_rust import emit_rust
from zsc.lexer import tokenize as host_tokenize
from zsc.parser import parse
from zsc.sema import analyze


SELF_LEXER_PATH = Path(__file__).resolve().parent.parent / "examples" / "self_lexer.zs"
GCC_BIN = shutil.which("gcc")
RUSTC_BIN = shutil.which("rustc")

SAMPLE_ZS_SNIPPET = """// Zs
struct Sample { tag: u64 }
mem rows[1]: Sample
fn bump(
    ptr: u64#,
    lim: u64
) -> (ok: u64)
where (lim >= 0x10_00) {
    rows[0].tag = @ptr
    let cur = @ptr
    must(cur != lim && cur <= lim)
    @ptr = cur + 1
    return #cur == ptr
}
"""


def _host_token_to_self_kind(kind: str) -> int:
    kw_map = {
        "fn": 10,
        "let": 11,
        "must": 12,
        "pred": 13,
        "const": 14,
        "mem": 15,
        "ext": 16,
        "where": 17,
        "if": 18,
        "else": 19,
        "while": 20,
        "return": 21,
        "import": 22,
        "struct": 23,
    }
    two_map = {
        "->": 30,
        "==": 31,
        "!=": 32,
        "<=": 33,
        ">=": 34,
        "<<": 35,
        ">>": 36,
        "&&": 37,
        "||": 38,
    }
    if kind == "EOF":
        return 0
    if kind == "NL":
        return 1
    if kind == "IDENT":
        return 2
    if kind == "INT":
        return 3
    if kind in kw_map:
        return kw_map[kind]
    if kind in two_map:
        return two_map[kind]
    assert len(kind) == 1
    return 100 + ord(kind)


class TestSelfHostedLexer(unittest.TestCase):
    def test_self_lexer_matches_host_zsc_lexer_and_runs_3_ways(self) -> None:
        src = SELF_LEXER_PATH.read_text(encoding="utf-8")
        checked = analyze(parse(src))
        mod = load_python_module(checked)
        mod.reset_all_mem()

        raw_bytes = SAMPLE_ZS_SNIPPET.encode("ascii")
        self.assertLessEqual(len(raw_bytes), 256)
        for idx, b in enumerate(raw_bytes):
            mod.src_buf[idx] = b

        n_toks = mod.tokenize_buffer(len(raw_bytes))
        py_kinds = [mod.read_tok_kind(i) for i in range(n_toks)]
        py_vals = [mod.read_tok_val(i) for i in range(n_toks)]

        # 1. Compare 1-to-1 against host compiler's `zsc.lexer.tokenize`!
        host_toks = host_tokenize(SAMPLE_ZS_SNIPPET)
        expected_kinds = [_host_token_to_self_kind(t.kind) for t in host_toks]
        self.assertEqual(py_kinds, expected_kinds)

        # Verify hex literal `0x10_00` decoded to exact integer 0x1000 (4096)!
        int_idx = next(i for i, token in enumerate(host_toks) if token.value == "0x10_00")
        self.assertEqual(py_vals[int_idx], 0x1000)

        if GCC_BIN is None or RUSTC_BIN is None:
            return

        c_bytes_init = ", ".join(f"{b}ULL" for b in raw_bytes)
        c_driver_body = f"""
        int main(void) {{
            uint64_t input[] = {{ {c_bytes_init} }};
            for (size_t i = 0; i < {len(raw_bytes)}; ++i) {{
                src_buf[i] = input[i];
            }}
            uint64_t n = tokenize_buffer({len(raw_bytes)}ULL);
            for (uint64_t i = 0; i < n; ++i) {{
                printf("%" PRIu64 ":%016" PRIx64 "%s",
                       read_tok_kind(i), read_tok_val(i), (i + 1 < n) ? " " : "\\n");
            }}
            return 0;
        }}
        """
        expected_stream = " ".join(f"{k}:{v:016x}" for k, v in zip(py_kinds, py_vals))

        with tempfile.TemporaryDirectory() as tmpdir:
            tmp = Path(tmpdir)

            # 2. Freestanding C11 via GCC
            c_file = tmp / "self_lex.c"
            c_exe = tmp / "self_lex_c.exe"
            c_file.write_text(
                emit_c(checked) + "\n#include <stdio.h>\n#include <inttypes.h>\n" + c_driver_body,
                encoding="utf-8",
            )
            subprocess.run(
                [GCC_BIN, "-std=c11", "-Wall", "-Wextra", "-Werror", "-pedantic", "-O2", str(c_file), "-o", str(c_exe)],
                check=True,
                capture_output=True,
            )
            c_out = subprocess.run([str(c_exe)], check=True, capture_output=True, text=True).stdout.strip()

            # 3. Bare-Metal `#![no_std]` Rust via `rustc --emit=obj`
            rs_file = tmp / "self_lex.rs"
            rs_obj = tmp / "self_lex.o"
            rs_drv = tmp / "drv.c"
            rs_exe = tmp / "self_lex_rs.exe"
            rs_file.write_text(emit_rust(checked, include_no_std_attr=True, extern_c_abi=True), encoding="utf-8")
            rs_drv.write_text(
                """
                #include <stdint.h>
                #include <stdio.h>
                #include <inttypes.h>
                extern uint64_t src_buf[256];
                extern uint64_t tokenize_buffer(uint64_t);
                extern uint64_t read_tok_kind(uint64_t);
                extern uint64_t read_tok_val(uint64_t);
                """
                + c_driver_body,
                encoding="utf-8",
            )
            subprocess.run(
                [
                    RUSTC_BIN,
                    "--edition=2021",
                    "--crate-type=lib",
                    "--emit=obj",
                    "-C",
                    "panic=abort",
                    "-D",
                    "warnings",
                    "-O",
                    str(rs_file),
                    "-o",
                    str(rs_obj),
                ],
                check=True,
                capture_output=True,
            )
            subprocess.run([GCC_BIN, "-std=c11", "-O2", str(rs_drv), str(rs_obj), "-o", str(rs_exe)], check=True)
            rs_out = subprocess.run([str(rs_exe)], check=True, capture_output=True, text=True).stdout.strip()

        self.assertEqual(expected_stream, c_out)
        self.assertEqual(expected_stream, rs_out)


if __name__ == "__main__":
    unittest.main()
