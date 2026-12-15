"""Native fixed views and byte I/O, from source syntax through the kernel gate."""

from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

from zsc.audit import find_lean_toolchain
from zsc.builder import build_project, ensure_zensin_exe, resolve_project_layout
from zsc.codegen_c import emit_c
from zsc.codegen_py import load_python_module
from zsc.codegen_rust import emit_rust
from zsc.grow import grow_source
from zsc.parser import ParseError, parse
from zsc.printer import format_source_preserving_comments, print_program
from zsc.sema import SemanticError, analyze, analyze_file
from zsc.verify_lite import verify_lite


ROOT = Path(__file__).resolve().parent.parent
IO = (ROOT / "examples/byte_io.zs").read_text(encoding="utf-8")
LAYOUT = """
pred Small(x: u64) { x < 16 }
struct Row {
    tag: Small  // guarded store
    value, hits: Word
}
mem rows[3]: Row
"""
PROGRAM = """
fn bump(p: u64#) { @p = @p + 1 }
fn update(i: u64, tag: Small) -> u64 where (i < 3) {
    rows[i].tag = tag
    rows[i].value = 42
    bump(#rows[i].hits)
    return @#rows[i].hits + rows[i].value
}
"""


class TestLayoutsAndByteIO(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.lake, cls.lean = find_lean_toolchain()
        cls.zensin, error = ensure_zensin_exe(cls.lake, resolve_project_layout(ROOT))
        assert cls.zensin, error

    def check(self, path):
        return subprocess.run(
            [self.zensin, "check", path, "--project-root", path.parent],
            capture_output=True, text=True, encoding="utf-8",
        )

    def test_projection_lenses_and_logical_row_bounds(self):
        source = LAYOUT + PROGRAM
        ast = parse(source)
        self.assertEqual(parse(print_program(ast)), ast)
        formatted = format_source_preserving_comments(source)
        self.assertIn("// guarded store", formatted)
        self.assertEqual(parse(formatted), ast)
        checked = analyze(ast)
        self.assertEqual(checked.mems["rows"].capacity, 9)
        kinds = [ob.kind for ob in checked.fn_contracts["update"].obligations]
        self.assertEqual(kinds.count("UB_BOUNDS"), 5)
        self.assertIn("FIELD_PRED", kinds)
        mod = load_python_module(checked)
        self.assertEqual(mod.update(2, 15), 43)
        self.assertEqual(mod.update(2, 7), 44)
        self.assertEqual(mod.rows, [0] * 6 + [7, 42, 2])
        raw = load_python_module(analyze(parse(LAYOUT + """
fn store(i: u64, v: u64) { rows[i].tag = v }
""")))
        with self.assertRaises(raw.ZsMustError):
            raw.store(1, 16)
        with self.assertRaises(raw.ZsTrapError):
            raw.store(0x5555555555555556, 1)  # 3*i would wrap to slot 2.
        self.assertEqual(raw.rows, [0] * 9)

    def test_legacy_table_delegates_to_native_layout(self):
        grown = grow_source("table Pairs[3] {\n    left: u64\n    right: u64\n}")
        self.assertIn("struct Pairs_Entry", grown)
        self.assertIn("Pairs_mem[row].right", grown)
        self.assertNotIn("row *", grown)
        mod = load_python_module(analyze(parse(grown)))
        mod.Pairs_ref_right(1).write(42)
        self.assertEqual(mod.Pairs_get_right(1), 42)
        self.assertEqual(mod.Pairs_mem, [0, 0, 0, 42, 0, 0])

    def test_core_ext_pre_checks_the_declared_length_slot(self):
        subprocess.run([self.lake, "build", "Zensin.CoreSemantics"], cwd=ROOT, check=True, capture_output=True)
        harness = """
import Zensin.Sema
import Zensin.CoreSemantics
open Zensin Zensin.Frontend

def checkWindow (base count : Word) : Option Bool := do
  let checked ← (parseAndAnalyze "mem buf[8]: u8\\next fn tx(p: bytes(n), flags: u64, n: u64)").toOption
  let m := lowerToModuleIR checked
  let d ← m.findExtFn "tx"
  let s ← initModuleState m
  evalExtPre m d [.ref (.memCell "buf" base), .word 0, .word count] s

#guard checkWindow 3 5 == some true
#guard checkWindow 3 6 == some false
#guard checkWindow 7 0 == some true
#guard checkWindow 8 0 == some false
#guard checkWindow 1 0xffffffffffffffff == some false
"""
        result = subprocess.run([self.lake, "env", self.lean, "--stdin"], cwd=ROOT,
                                input=harness, capture_output=True, encoding="utf-8")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_rejected_by_both_frontends(self):
        cases = [
            "struct Empty {}",
            "struct Bad { a: u64, a: Word }",
            "struct Bad { x: bool }",
            "struct Bad { x: u64# }",
            "struct Bad { x: Bad }",
            "struct Big { x: u64, y: u64 }\nmem a[0x8000000000000000]: Big",
            LAYOUT + "fn f() { rows[0] = 0 }",
            LAYOUT + "fn f() { let p = #rows[0] }",
            LAYOUT + "fn f() { let p = #rows[0].tag }",
            LAYOUT + "fn f() { let x = rows[1].missing }",
            LAYOUT + "fn f() { rows[true].value = 0 }",
            LAYOUT + "fn f() { let x: Row = 0 }",
            "mem a[1]\nfn f() { a[0].field = 0 }",
            "ext fn send(buf: bytes(n), n: bool)",
            "ext fn send(buf: mut_bytes(1), n: u64)",
            "ext fn send(buf: bytes(missing), n: u64)",
            "fn send(buf: bytes(n), n: u64) {}",
            "ext fn escape(buf: mut_bytes(n), n: u64) -> u64#",
            IO + "fn f() { let p = #packet[0] }",
            IO + "fn f() { let fp = #receive }",
            IO + "fn f() { receive(packet[0], 1) }",
            IO + "mem words[1]\nfn f() { receive(#words[0], 1) }",
            IO + "fn f() { receive(#packet[0], true) }",
        ]
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "invalid.zs"
            for source in cases:
                with self.subTest(source=source[-64:]):
                    with self.assertRaises((SemanticError, ParseError)):
                        analyze(parse(source))
                    path.write_text(source, encoding="utf-8")
                    result = self.check(path)
                    self.assertNotEqual(result.returncode, 0)
                    self.assertRegex(result.stderr, "Semantic error|Parse error")

    def test_imported_layout_and_buffer_contracts(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "base.zs").write_text(LAYOUT + "ext fn tx(p: bytes(n), n: u64, flags: u64)\n")
            extra = root / "extra.zs"
            app = root / "app.zs"
            app.write_text("import base\nimport extra\nmem more[2]: Row\nmem buf[4]: u8\n" +
                           PROGRAM + "fn f() { tx(#buf[2], 2, more[1].value) }\n")
            for kind in ("bytes(k)", "bytes(f)", "mut_bytes(k)"):
                extra.write_text(f"ext fn tx(x: {kind}, k: u64, f: u64)\n")
                if kind == "bytes(k)":
                    self.assertEqual(analyze_file(app).mems["more"].capacity, 6)
                    result = self.check(app)
                    self.assertEqual(result.returncode, 0, result.stderr)
                else:
                    with self.assertRaisesRegex(SemanticError, "Conflicting"):
                        analyze_file(app)
                    self.assertIn("Conflicting", self.check(app).stderr)

    def test_bounded_borrow_and_short_transfer_in_simulation(self):
        mod = load_python_module(analyze(parse(IO)))
        held = []

        def receive(dst, count):
            held.append(dst)
            self.assertFalse(dst.readonly)
            self.assertEqual(len(dst), count)
            if count:
                dst[0] = 255
                return 1
            return 0

        def transmit(src, count):
            self.assertTrue(src.readonly)
            self.assertEqual(bytes(src), b"\xff" * count)
            return count

        mod.register_ext("receive", receive)
        mod.register_ext("transmit", transmit)
        self.assertEqual(mod.echo(253, 3), 1)
        with self.assertRaises(ValueError):  # The simulator releases borrowed views on return.
            held[0][0] = 1
        self.assertEqual(mod.echo(255, 0), 0)
        self.assertEqual(mod.packet[252:], b"\0\xff\0\0")
        self.assertEqual(mod.put_byte(255, 255), 255)
        mod.register_ext("receive", lambda dst, n: n + 1)
        with self.assertRaises(mod.ZsMustError):
            mod.echo(0, 2)
        mod.reset_all_mem()
        self.assertEqual(mod.packet, bytearray(256))

    def test_postcondition_does_not_re_read_a_mutated_length(self):
        source = IO + """
fn stale() {
    let got = receive(#packet[0], packet[0])
    must(got <= packet[0])
}
"""
        checked = analyze(parse(source))
        ob = checked.fn_contracts["stale"].obligations[-1]
        self.assertNotIn(ob.condition, ob.path_assumptions)

    def test_imported_mixed_buffers_keep_independent_result_bound(self):
        with tempfile.TemporaryDirectory() as tmp:
            src = Path(tmp) / "src"
            src.mkdir()
            iface = src / "io_iface.zs"
            iface.write_text("""struct Header { id, size }
ext fn blit(src: bytes(n), flags: u64, dest: mut_bytes(n), n: u64) -> (done: u64) where (done <= n)
""", encoding="utf-8")
            app = src / "flow.zs"
            app.write_text("""import io_iface
mem rows[4]: Header
mem a[12]: u8
mem b[12]: u8
fn flow(n: u64) -> (x: u64) where (n <= 10, x <= n) {
    a[1] = b[1]
    let done = blit(#a[1], rows[0].id, #b[2], n)
    rows[0].size = done
    return done
}
""", encoding="utf-8")
            checked = analyze_file(app)
            post = verify_lite(checked).verdicts[-1]
            self.assertEqual((post.obligation.kind, post.status), ("RETURN_POSTCOND", "PROVEN_ALGEBRAIC"))
            mod = load_python_module(checked)

            def blit(source, flags, dest, count):
                self.assertTrue(source.readonly)
                self.assertFalse(dest.readonly)
                dest[:] = source
                return count

            mod.register_ext("blit", blit)
            mod.b[1] = 29
            self.assertEqual(mod.flow(10), 10)
            self.assertEqual((mod.b[2], mod.rows[1]), (29, 10))
            built = build_project([iface, app])
            self.assertTrue(built.all_verified, [r.error_message for r in built.results])

    def test_gate_quarantines_invalid_row_refinement_byte_and_slice(self):
        source = LAYOUT + IO + """
fn bad() {
    rows[0x5555555555555556].value = 0
    rows[0].tag = 16
    packet[0] = 256
    transmit(#packet[1], 0xffffffffffffffff)
}
"""
        verdicts = verify_lite(analyze(parse(source))).verdicts
        self.assertEqual({v.obligation.kind for v in verdicts if v.status == "FALSIFIED"},
                         {"UB_BOUNDS", "FIELD_PRED", "BYTE_RANGE", "SLICE_BOUNDS"})
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            src = root / "src"
            src.mkdir()
            app = src / "layout_demo.zs"
            app.write_text(LAYOUT + PROGRAM + IO, encoding="utf-8")
            good = build_project([app])
            self.assertTrue(good.all_verified, [r.error_message for r in good.results])
            c_path = root / "build/c/layout_demo.c"
            self.assertIn("uint64_t rows[9]", c_path.read_text(encoding="utf-8"))
            app.write_text(source, encoding="utf-8")
            bad = build_project([app])
            self.assertFalse(bad.all_verified)
            self.assertFalse(c_path.exists())
            self.assertFalse((root / "build/rs/layout_demo.rs").exists())

    @unittest.skipUnless(shutil.which("gcc") and shutil.which("rustc"), "requires gcc and rustc")
    def test_native_abi_and_layout_across_backends(self):
        source = LAYOUT + PROGRAM + IO
        checked = analyze(parse(source))
        driver = """
#include <stdint.h>
uint64_t receive(uint8_t *dst, uint64_t n) {
    if (n != 3) return 0;
    dst[0] = 255;
    return 1;
}
uint64_t transmit(const uint8_t *src, uint64_t n) {
    return n == 1 && src[0] == 255;
}
int main(void) {
    return !(update(2, 5) == 43 && rows[6] == 5 && rows[7] == 42 && rows[8] == 1 &&
             put_byte(255, 128) == 128 && echo(253, 3) == 1 &&
             packet[253] == 255 && packet[254] == 0 && packet[255] == 128);
}
"""
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            path = root / "test.zs"
            path.write_text(source, encoding="utf-8")
            lean_c = subprocess.check_output([self.zensin, "emit-c-preview", path], encoding="utf-8")
            rs = root / "test.rs"
            rs.write_text(emit_rust(checked, include_no_std_attr=True, extern_c_abi=True), encoding="utf-8")
            obj = root / "rust.o"
            subprocess.run(["rustc", "--edition=2021", "--crate-type=lib", "--emit=obj", "-Dwarnings",
                            "-Cpanic=abort", "-O", rs, "-o", obj], check=True)
            prototypes = """
#include <stdint.h>
extern uint64_t rows[9], update(uint64_t, uint64_t), echo(uint64_t, uint64_t), put_byte(uint64_t, uint64_t);
extern uint8_t packet[256];
"""
            for name, code, objects in (("lean", lean_c, []), ("bootstrap", emit_c(checked), []),
                                        ("rust", prototypes, [obj])):
                with self.subTest(backend=name):
                    c_file, exe = root / f"{name}.c", root / f"{name}.exe"
                    c_file.write_text(code + "\n" + driver, encoding="utf-8")
                    subprocess.run(["gcc", "-std=c11", "-Wall", "-Wextra", "-Werror", "-pedantic",
                                    "-O2", c_file, *objects, "-o", exe], check=True)
                    subprocess.run([exe], check=True)
