"""Exercise actual stdio binaries and reject incomplete termination certificates."""
import hashlib
import json
import os
from pathlib import Path
import random
import shutil
import subprocess
import sys
import tempfile
import threading
import unittest

ROOT = Path(__file__).resolve().parents[1]
EXT = ROOT / "editors/vscode-zensin"
OUT = ROOT / "build/lsp"
URI = "file:///test-\U0001f600.zs"
DOC = {"uri": URI}
PARAMS = {"textDocument": DOC}
NATIVE = OUT / ("zensin-lsp.exe" if os.name == "nt" else "zensin-lsp")
WASM = OUT / "zensin-lsp.wasm"
COMMANDS = [[str(NATIVE), "--stdio"], ["node", "--no-warnings", str(EXT / "scripts/wasm_stdio.cjs"), str(WASM)]]


def frame(raw):
    return f"Content-Length: {len(raw)}\r\n\r\n".encode() + raw


def msg(method, ident=None, params=None, *, ascii=False):
    obj = {"params": params or {}, "method": method, "jsonrpc": "2.0"}
    if ident is not None:
        obj["id"] = ident
    return frame(json.dumps(obj, ensure_ascii=ascii).encode())


def opened(text, uri=URI, *, ascii=False):
    return msg("textDocument/didOpen", params={"textDocument": {
        "uri": uri, "version": 1, "text": text, "languageId": "zensin"}}, ascii=ascii)


def changed(text, version=2):
    return msg("textDocument/didChange", params={
        "textDocument": {**DOC, "version": version}, "contentChanges": [{"text": text}]})


START = msg("initialize", 0) + msg("initialized")
STOP = msg("shutdown", "done") + msg("exit")


def decode(wire):
    frames = []
    while wire:
        header, delim, wire = wire.partition(b"\r\n\r\n")
        assert delim and header.startswith(b"Content-Length: ")
        n = int(header.split(b":")[1])
        assert 0 < n <= len(wire)
        response = json.loads(wire[:n])
        assert response["jsonrpc"] == "2.0"
        frames.append(response)
        wire = wire[n:]
    return frames


class TestCompiledLSP(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        subprocess.run([sys.executable, "-X", "utf8", EXT / "scripts/build_lsp.py"],
                       cwd=ROOT, check=True, timeout=600)
        report = json.loads((OUT / "verified.json").read_text(encoding="utf8"))
        for image in (NATIVE, WASM):
            assert hashlib.sha256(image.read_bytes()).hexdigest() == report["sha256"][image.name]
        assert report["gate"] == "Gate.LspServerGate"
        assert int(report["bounds"].split("=")[-1]) > 4096

    def exchange(self, stream, code=0):
        outputs = []
        for command in COMMANDS:
            with tempfile.TemporaryDirectory() as empty:
                result = subprocess.run(command, cwd=empty, input=stream, capture_output=True, timeout=20)
            self.assertEqual(result.returncode, code, (command, result.stderr[:500]))
            outputs.append(result.stdout)
        self.assertTrue(outputs[0] == outputs[1], "Native and WASI stdout differ")
        return decode(outputs[0])

    def test_live_fragmented_stdio_without_eof(self):
        for cmd in COMMANDS:
            with self.subTest(cmd=cmd), subprocess.Popen(
                    cmd, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE) as proc:
                timer = threading.Timer(10, proc.kill)
                timer.start()
                try:
                    for octet in START:
                        proc.stdin.write(bytes([octet]))
                        proc.stdin.flush()
                    header = proc.stdout.readline()
                    self.assertTrue(header.startswith(b"Content-Length:"), header)
                    length = int(header.split(b":")[1])
                    self.assertEqual(proc.stdout.readline(), b"\r\n")
                    body = json.loads(proc.stdout.read(length))
                    self.assertEqual(body["id"], 0)
                    self.assertEqual(body["result"]["serverInfo"]["name"], "zensin-lsp")
                    proc.stdin.write(STOP)
                    proc.stdin.flush()
                    self.assertEqual(proc.wait(5), 0)
                    self.assertEqual(decode(proc.stdout.read()), [{"jsonrpc": "2.0", "id": "done", "result": None}])
                finally:
                    timer.cancel()
                    if proc.poll() is None:
                        proc.kill()

    def test_lifecycle_parser_and_recovery(self):
        bad = [b"{", b'[1,]', b'{"a":true,}', b'{"id":1e}', b'{"a":"\\uDC00"}',
               b'{"x":"\\uD800"}', b'{"x":"\xff"}', b'{"x":"\xc0\x80"}', b'{"x":"\\q"}',
               b"[" * 65 + b"]" * 65, b'{"a":false "b":null}', b"01", b'{"x":1}\0']
        errors = [b"Content-Length: 99999999999999999999\r\n\r\n",
                  b"Content-Length: 1\r\nContent-Length: 2\r\n\r\n",
                  b"A" * 1600 + b"\r\n\r\n", b"Content-Length: -1\r\n\r\n"]
        wire = b"".join(errors) + b"".join(map(frame, bad))
        wire += msg("x", 5) + START.replace(b"Content-Length:", b"Content-Type: application/vscode-jsonrpc\r\ncontent-length:")
        wire += msg("initialize", 6) + msg("unknown", 'a"\\\U0001f600') + msg("$/cancelRequest")
        wire += msg("shutdown", 10) + msg("unknown", 11) + msg("exit")
        replies = self.exchange(wire)
        self.assertEqual([o.get("error", {}).get("code") for o in replies],
                         [-32700] * (len(bad) + len(errors)) + [-32002, None, -32600, -32601, None, -32600])
        self.assertEqual(replies[-3]["id"], 'a"\\\U0001f600')
        self.assertEqual(self.exchange(b""), [])
        self.assertEqual(self.exchange(msg("exit"), 1), [])
        self.assertEqual(self.exchange(b"Content-Length: 9\r\n\r\n{}", 1)[0]["error"]["code"], -32700)

    def test_open_changes_utf16_navigation_symbols_and_format(self):
        lib = "file:///lib.zs"
        source = "/*\U0001f600*/ fn   foo(x:u64)->u64{\r\nreturn   x+1\r\n}\r\n"
        pos = {**PARAMS, "position": {"line": 1, "character": 12}}
        wire = START + opened(source, lib, ascii=True) + opened("import lib\nfn main() { foo(1) }\n")
        for ident, name in enumerate(("definition", "hover", "references", "documentSymbol", "completion"), 1):
            wire += msg("textDocument/" + name, ident, pos)
        lib_params = {"textDocument": {"uri": lib}}
        wire += msg("textDocument/semanticTokens/full", 6, lib_params)
        wire += msg("textDocument/formatting", 7, lib_params)
        wire += changed("fn broken( {") + changed("fn stale() {}", 1)
        wire += changed("fn bad() -> u64 {\nlet u: u64\nreturn u\n}", 3)
        wire += changed("fn fine() {}", 4) + msg("textDocument/didSave", params=PARAMS)
        wire += msg("textDocument/didClose", params=PARAMS) + msg("textDocument/hover", 8, pos) + STOP
        replies = self.exchange(wire)
        results = {o["id"]: o.get("result") for o in replies if "id" in o}
        self.assertEqual(results[1]["uri"], lib)
        self.assertEqual(results[1]["range"]["start"], {"line": 0, "character": 12})
        self.assertIn("foo", results[2]["contents"]["value"])
        self.assertEqual({o["uri"] for o in results[3]}, {lib, URI})
        self.assertEqual(results[4][0]["name"], "main")
        self.assertIn("fn", [c["label"] for c in results[5]])
        self.assertEqual(results[6]["data"][:5], [0, 0, 6, 8, 0])
        self.assertIn("foo(x: u64) -> u64 {\r\n    return x + 1\r\n}", results[7][0]["newText"])
        diags = [o["params"]["diagnostics"] for o in replies if o.get("method") == "textDocument/publishDiagnostics"]
        self.assertEqual([len(d) for d in diags], [0, 0, 1, 1, 0, 0, 0])
        self.assertIn("assignment", diags[3][0]["message"])
        self.assertEqual(replies[-2]["error"]["code"], -32602)

    def test_caps_and_arbitrary_keystrokes(self):
        rng = random.Random(2026)
        alphabet = "a1/\\*\x00\x01\"[]{}#@?=! \r\n\t\U0001f600"
        edits = [changed("".join(rng.choices(alphabet, k=rng.randrange(500))), i) for i in range(2, 302)]
        wire = START + opened("a " * 32768) + msg("textDocument/semanticTokens/full", 1, PARAMS)
        wire += b"".join(edits) + changed("z" * 65537, 302) + opened("/*" * 32768)
        wire += msg("textDocument/semanticTokens/full", 2, PARAMS) + STOP
        replies = self.exchange(wire)
        self.assertEqual(len(replies), len(edits) + 7)
        self.assertEqual(len(replies[2]["result"]["data"]), 40960)
        self.assertIn("capacity", replies[-4]["params"]["diagnostics"][0]["message"])
        self.assertEqual(replies[-2]["result"]["data"][:5], [0, 0, 65536, 8, 0])
        self.assertEqual(replies[-1]["id"], "done")

    def test_frame_and_response_boundaries(self):
        # Valid JSON padded to the exact maximum. A second request crosses
        # the node limit before reaching the independent byte limit.
        obj = b'{"jsonrpc":"2.0","method":"initialize","id":0}'
        too_many = b'[' + b'0,' * 8190 + b'0]'
        uri = "file:///" + "x" * 1016
        params = {"textDocument": {"uri": uri}, "position": {"line": 0, "character": 0}}
        wire = frame(obj.ljust(524288)) + frame(too_many) + opened("v " * 8192, uri)
        wire += msg("textDocument/references", 1, params) + STOP
        replies = self.exchange(wire)
        self.assertEqual([o.get("error", {}).get("code") for o in replies],
                         [None, -32700, None, -32001, None])
        self.assertEqual(replies[-1]["id"], "done")

    def test_real_sources_and_utf16_formatting(self):
        from zsc.parser import parse
        sources = sorted((ROOT / "examples").glob("*.zs")) + sorted(EXT.glob("lsp_*.zs"))
        wire = START + opened("\U0001f642") + msg("textDocument/formatting", 1, PARAMS)
        for version, path in enumerate(sources, 2):
            wire += changed(path.read_text(encoding="utf8"), version)
            wire += msg("textDocument/formatting", version, PARAMS)
        replies = self.exchange(wire + STOP)
        self.assertEqual(len(replies), 4 + 2 * len(sources))
        self.assertEqual(replies[2]["result"][0]["newText"], "\U0001f642")
        for i, path in enumerate(sources):
            with self.subTest(path=path.name):
                self.assertEqual(replies[3 + 2*i]["params"]["diagnostics"], [])
                edits = replies[4 + 2*i]["result"]
                self.assertEqual(len(edits), 1)
                self.assertTrue(parse(path.read_text(encoding="utf8")) == parse(edits[0]["newText"]))

    def test_wasi_only_imports_stdio_and_exit(self):
        script = """const mod = new WebAssembly.Module(require('fs').readFileSync(process.argv[1]));
        console.log(JSON.stringify(WebAssembly.Module.imports(mod).map(i => i.module + '.' + i.name)));"""
        imports = json.loads(subprocess.check_output(["node", "-e", script, WASM]))
        self.assertCountEqual(imports, ["wasi_snapshot_preview1." + name
                                        for name in ("fd_read", "fd_write", "proc_exit")])

    def test_wasi_short_io_and_zero_progress(self):
        # Exercise the actual wasm pointer/length ABI with single-byte reads
        # and 3-byte writes. A host reporting zero output must stop the pump.
        script = """
        const fs = require("fs"), data = fs.readFileSync(0);
        const moduleBytes = new WebAssembly.Module(fs.readFileSync(process.argv[1]));
        let pos = 0;
        const host = {
          fd_read(fd, vec, count, got) {
            const n = pos < data.length ? 1 : 0;
            if (n) mem[mem.readUInt32LE(vec)] = data[pos++];
            mem.writeUInt32LE(n, got);
            return 0;
          },
          fd_write(fd, vec, count, sent) {
            const n = Math.min(mem.readUInt32LE(vec + 4), Number(process.argv[2]));
            if (n) fs.writeSync(1, mem, mem.readUInt32LE(vec), n);
            mem.writeUInt32LE(n, sent);
            return 0;
          },
          proc_exit(code) { process.exit(code); }
        };
        const instance = new WebAssembly.Instance(moduleBytes, {wasi_snapshot_preview1: host});
        const mem = Buffer.from(instance.exports.memory.buffer);
        instance.exports._start();
        """
        wire = START + opened("fn ping() {}") + STOP
        for limit, status in (("3", 0), ("0", 1)):
            proc = subprocess.run(["node", "-e", script, WASM, limit], input=wire,
                                  capture_output=True, timeout=10)
            self.assertEqual(proc.returncode, status, proc.stderr[:500])
            self.assertEqual(decode(proc.stdout), self.exchange(wire) if status == 0 else [])

    def test_gate_rejects_one_past_output(self):
        from zsc.builder import build_project
        with tempfile.TemporaryDirectory() as tmp:
            src = Path(tmp) / "src"
            src.mkdir()
            shutil.copyfile(EXT / "lsp_literals.zs", src / "lsp_literals.zs")
            wire = src / "lsp_wire.zs"
            original = (EXT / wire.name).read_text(encoding="utf8")
            wire.write_text(original.replace("output[pos] =", "output[pos + 1] ="), encoding="utf8")
            bad = build_project([wire])
            self.assertFalse(bad.all_verified)
            result = bad.results[0]
            self.assertIn("put_ob_", str(result.failed_obligations) + str(result.error_message))
            self.assertFalse((Path(tmp) / "build/c/lsp_wire.c").exists())

    def test_checker_rejects_unguarded_edges_and_recursion(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            for zs in EXT.glob("lsp_*.zs"):
                shutil.copyfile(zs, root / zs.name)
            mutations = [
                ("lsp_server", "ticks = ticks - 1\n        accept_byte",
                 "ticks = ticks + 1\n        accept_byte", b"missing decrement"),
                ("lsp_wire", "let sent = lsp_write", "let escaped = #ticks\n        let sent = lsp_write",
                 b"escapes its loop"),
                ("lsp_json", "let info = scalar(i)", "let info = json_string(node, i, stop)",
                 b"recursive, forward or unknown call"),
                ("lsp_tokens", "(ticks7 > 0)", "(ticks7 >= 0)", b"loop must first test"),
            ]
            for module, before, after, error in mutations:
                with self.subTest(module=module):
                    f = root / (module + ".zs")
                    src = f.read_text(encoding="utf8")
                    self.assertIn(before, src)
                    f.write_text(src.replace(before, after), encoding="utf8")
                    try:
                        bad = subprocess.run(["lake", "env", "lean", "--run", EXT / "scripts/check_lsp.lean", root],
                                             cwd=ROOT, capture_output=True, timeout=60)
                        self.assertNotEqual(bad.returncode, 0)
                        self.assertIn(error, bad.stderr + bad.stdout)
                    finally:
                        f.write_text(src, encoding="utf8")
