"""Structural Lean 4 Formalization Validator, Binary `.o` Zero-Runtime-Dependency
Symbol Audit (`nm`), and Multi-Seed Csmith Soak Tests.
"""

from pathlib import Path
import random
import re
import shutil
import subprocess
import tempfile
import unittest
from zsc.ast_fuzzer import RandomZsGenerator
from zsc.audit import (
    FOUNDATIONAL_LEAN_AXIOMS,
    _parse_semantic_axiom_ok,
    find_lean_toolchain,
    strip_lean_comments,
)
from zsc.codegen_c import emit_c
from zsc.codegen_lean import emit_lean_spec
from zsc.codegen_py import load_python_module
from zsc.codegen_rust import emit_rust
from zsc.parser import parse
from zsc.printer import print_program
from zsc.sema import analyze


ROOT_DIR = Path(__file__).resolve().parent.parent
LEAN_DIR = ROOT_DIR / "lean"
EXAMPLES_DIR = ROOT_DIR / "examples"

GCC_BIN = shutil.which("gcc")
RUSTC_BIN = shutil.which("rustc")
NM_BIN = shutil.which("nm")


GENERATED_MAPPING = (
    ("page_align.zs", "PageAlign"),
    ("frame_allocator.zs", "FrameAllocator"),
    ("capability_vault.zs", "CapabilityVault"),
    ("trap_dispatch.zs", "TrapDispatch"),
    ("microkernel_ipc.zs", "MicrokernelIpc"),
    ("sv39_mmu_grown.zs", "Sv39MmuGrown"),
    ("self_lexer.zs", "SelfLexer"),
    ("riscv_trap_kernel.zs", "RiscvTrapKernel"),
    ("secded_ecc.zs", "SecdedEcc"),
    ("cfi_glitch_guard.zs", "CfiGlitchGuard"),
    ("../editors/vscode-zensin/lsp_tokens.zs", "LspTokens"),
)

LEAN_BUILTINS = {
    "abbrev",
    "def",
    "theorem",
    "lemma",
    "structure",
    "where",
    "namespace",
    "end",
    "open",
    "import",
    "by",
    "intros",
    "first",
    "bv_decide",
    "simp_all",
    "simp",
    "let",
    "if",
    "then",
    "else",
    "fun",
    "match",
    "with",
    "inductive",
    "deriving",
    "some",
    "none",
    "Word",
    "BitVec",
    "Bool",
    "Nat",
    "Unit",
    "String",
    "List",
    "Option",
    "Prop",
    "Type",
    "True",
    "False",
    "true",
    "false",
    "MemState",
    "MemRef",
    "ExecStep",
    "ExtEnv",
    "ProofSuite",
    "DecidableEq",
    "Repr",
}


class TestLeanAndBinaryObjectIntegrity(unittest.TestCase):
    def test_all_lean_imports_namespaces_and_brackets_are_valid(self) -> None:
        lean_files = sorted(LEAN_DIR.rglob("*.lean"))
        self.assertGreaterEqual(len(lean_files), 21)

        for lf in lean_files:
            if lf.name == "lakefile.lean":
                continue
            with self.subTest(lean_file=str(lf.relative_to(LEAN_DIR))):
                clean = strip_lean_comments(lf.read_text(encoding="utf-8"))

                # 1. Every local `import Foo.Bar` resolves to `lean/Foo/Bar.lean` (Std/Init/Lean are toolchain imports)
                for imp_m in re.finditer(r"(?m)^\s*import\s+([A-Za-z0-9_.]+)", clean):
                    imp_name = imp_m.group(1)
                    if imp_name.split(".")[0] in ("Std", "Init", "Lean"):
                        continue
                    mod_rel = Path(*imp_name.split(".")).with_suffix(".lean")
                    self.assertTrue(
                        (LEAN_DIR / mod_rel).exists(),
                        f"Broken Lean import '{imp_name}' in {lf}",
                    )

                # 2. Balanced `( ... )` and `[ ... ]` delimiters
                stack = []
                pairs = {")": "(", "]": "["}
                for ch in clean:
                    if ch in ("(", "["):
                        stack.append(ch)
                    elif ch in (")", "]"):
                        self.assertTrue(stack and stack[-1] == pairs[ch], f"Unbalanced '{ch}' in {lf}")
                        stack.pop()
                self.assertEqual(stack, [], f"Unclosed delimiters {stack} in {lf}")

                # 3. Matching `namespace X` / `section X` ... `end X` stack
                scope_stack = []
                for sc_m in re.finditer(r"(?m)^\s*(namespace|section|end)\s+([A-Za-z0-9_.]+)", clean):
                    kw, sc_name = sc_m.group(1), sc_m.group(2)
                    if kw in ("namespace", "section"):
                        scope_stack.append(sc_name)
                    else:
                        self.assertTrue(
                            scope_stack and scope_stack[-1] == sc_name,
                            f"Mismatched 'end {sc_name}' (open scopes: {scope_stack}) in {lf}",
                        )
                        scope_stack.pop()
                self.assertEqual(scope_stack, [], f"Unclosed namespace/section scopes {scope_stack} in {lf}")

    def test_generated_lean_specs_are_fresh_and_have_zero_unbound_identifiers(self) -> None:
        for zs_name, mod_name in GENERATED_MAPPING:
            with self.subTest(module=mod_name):
                zs_text = (EXAMPLES_DIR / zs_name).read_text(encoding="utf-8")
                checked = analyze(parse(zs_text))
                expected_spec = emit_lean_spec(checked, mod_name)
                spec_path = LEAN_DIR / "Zensin" / "Generated" / f"{mod_name}.lean"
                actual_spec = spec_path.read_text(encoding="utf-8")
                self.assertEqual(
                    expected_spec,
                    actual_spec,
                    f"{spec_path} is out of sync with {zs_name}; re-run zsc emit-lean",
                )

                # Verify zero functions were dropped (every non-ext fn is emitted as pure `abbrev` or stateful `def`)
                for fc in checked.fn_contracts.values():
                    if not fc.is_ext:
                        self.assertRegex(
                            actual_spec,
                            rf"(?m)^(?:abbrev|def)\s+{re.escape(fc.name)}\b",
                            f"Function '{fc.name}' was dropped from {mod_name}.lean!",
                        )

                # Check every identifier inside every `abbrev *_Prop : Prop := ...`
                clean = strip_lean_comments(actual_spec)
                declared_top = set(
                    re.findall(r"(?m)^\s*(?:abbrev|def|structure)\s+([A-Za-z_][A-Za-z0-9_]*)", clean)
                )
                mem_fields = set(checked.mems.keys())

                prop_blocks = re.findall(
                    r"abbrev\s+[A-Za-z0-9_]+_Prop\s*:\s*Prop\s*:=\n((?:  .*\n?)+)",
                    clean,
                )
                self.assertEqual(len(prop_blocks), sum(len(c.obligations) for c in checked.fn_contracts.values()))

                for block in prop_blocks:
                    # Strip `#64` bitvec literals (`0x1000#64`, `64#64`) before scanning identifiers
                    scrubbed = re.sub(r"\b0x[0-9a-fA-F]+#64\b|\b\d+#64\b", " ", block)
                    bound_vars = set(re.findall(r"\(([A-Za-z_][A-Za-z0-9_]*)\s*:", scrubbed))
                    for tok in re.findall(r"\b[A-Za-z_][A-Za-z0-9_]*\b", scrubbed):
                        allowed = (
                            tok in LEAN_BUILTINS
                            or tok in declared_top
                            or tok in bound_vars
                            or tok in mem_fields
                        )
                        self.assertTrue(
                            allowed,
                            f"Unbound identifier '{tok}' in {mod_name}.lean obligation:\n{block}",
                        )

    @unittest.skipIf(GCC_BIN is None or RUSTC_BIN is None or NM_BIN is None, "gcc/rustc/nm missing")
    def test_compiled_object_files_have_zero_undefined_runtime_or_panic_symbols(self) -> None:
        """Inspects actual x86-64 `.o` machine-code symbol tables with `nm -u` on
        `page_align.zs`, `secded_ecc.zs`, and `microkernel_ipc.zs` to prove that
        Freestanding C11 (`gcc -ffreestanding -c -O2`) and Bare-Metal `#![no_std]` Rust
        (`rustc --emit=obj -C panic=abort -O`) emit ZERO external runtime, heap, or
        `core::panicking` symbol dependencies!
        """
        for zs_name in ("page_align.zs", "secded_ecc.zs", "microkernel_ipc.zs"):
            with self.subTest(object_audit=zs_name):
                checked = analyze(parse((EXAMPLES_DIR / zs_name).read_text(encoding="utf-8")))
                with tempfile.TemporaryDirectory() as tmpdir:
                    tmp = Path(tmpdir)
                    c_path = tmp / "k.c"
                    c_obj = tmp / "k_c.o"
                    rs_path = tmp / "k.rs"
                    rs_obj = tmp / "k_rs.o"

                    c_path.write_text(emit_c(checked), encoding="utf-8")
                    rs_path.write_text(
                        emit_rust(checked, include_no_std_attr=True, extern_c_abi=True),
                        encoding="utf-8",
                    )

                    subprocess.run(
                        [GCC_BIN, "-std=c11", "-ffreestanding", "-fno-stack-protector", "-O2", "-c", str(c_path), "-o", str(c_obj)],
                        check=True,
                        capture_output=True,
                    )
                    subprocess.run(
                        [RUSTC_BIN, "--edition=2021", "--crate-type=lib", "--emit=obj", "-C", "panic=abort", "-O", str(rs_path), "-o", str(rs_obj)],
                        check=True,
                        capture_output=True,
                    )

                    nm_c = subprocess.run([NM_BIN, "-u", str(c_obj)], check=True, capture_output=True, text=True).stdout.strip()
                    nm_rs = subprocess.run([NM_BIN, "-u", str(rs_obj)], check=True, capture_output=True, text=True).stdout.strip()

                    self.assertEqual(nm_c, "", f"Unexpected undefined C runtime symbols in {zs_name}:\n{nm_c}")
                    self.assertEqual(nm_rs, "", f"Unexpected undefined Rust runtime/panic symbols in {zs_name}:\n{nm_rs}")

    def test_real_lean_kernel_lake_build_and_axiom_audit(self) -> None:
        """Runs the actual Lean 4 kernel (`lake build`) across the entire `lean/` workspace
        and audits `#print axioms` on the compiler core (`vc_soundness`, `verified_c_compilation_sound`),
        all stateful `MemState` correctness/non-interference theorems, and all 10 `*Proofs.verified_module`
        gates — strictly rejecting `sorryAx` and any unauthorized axioms.
        """
        toolchain = find_lean_toolchain()
        self.assertIsNotNone(
            toolchain,
            "Lean 4 toolchain (lake/lean) must be installed and executable to pass the real proof gate!",
        )
        assert toolchain is not None
        lake_bin, lean_bin = toolchain

        build_res = subprocess.run(
            [str(lake_bin), "--dir", str(LEAN_DIR), "build"],
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(
            build_res.returncode,
            0,
            f"`lake build` failed (exit {build_res.returncode}):\n{build_res.stdout}\n{build_res.stderr}",
        )

        core_pure_theorems = (
            "Zensin.vc_soundness",
            "Zensin.compileExpr_correct",
            "Zensin.compileStmt_simulation",
            "Zensin.verified_c_compilation_sound",
        )
        stateful_theorems = (
            "Zensin.StatefulProofs.alloc_specific_frame_oom_when_taken",
            "Zensin.StatefulProofs.alloc_specific_frame_correct",
            "Zensin.StatefulProofs.alloc_specific_frame_non_interference",
            "Zensin.StatefulProofs.alloc_then_free_roundtrip",
            "Zensin.StatefulProofs.mint_root_cap_slot_isolation",
            "Zensin.StatefulProofs.attenuate_cap_slot_isolation",
            "Zensin.StatefulProofs.mint_then_check_access_ok",
            "Zensin.StatefulProofs.revoke_then_check_access_denied",
            "Zensin.StatefulProofs.mint_then_single_bit_corrupt_traps",
        )
        module_gates = tuple(f"{mod}Proofs.verified_module" for _, mod in GENERATED_MAPPING)
        all_targets = core_pure_theorems + stateful_theorems + module_gates

        eval_cmds = []
        for t in core_pure_theorems:
            eval_cmds.append(
                f"#eval show Lean.Meta.MetaM Unit from Zensin.AxiomAudit.cliAuditTarget ``{t} false"
            )
        for t in stateful_theorems + module_gates:
            eval_cmds.append(
                f"#eval show Lean.Meta.MetaM Unit from Zensin.AxiomAudit.cliAuditTarget ``{t} true"
            )

        harness = "import Zensin\n\n" + "\n".join(eval_cmds) + "\n"
        ax_res = subprocess.run(
            [str(lake_bin), "--dir", str(LEAN_DIR), "env", str(lean_bin), "--stdin"],
            input=harness,
            capture_output=True,
            text=True,
            check=False,
        )
        combined = ax_res.stdout + "\n" + ax_res.stderr
        self.assertEqual(
            ax_res.returncode,
            0,
            f"Lean kernel semantic axiom & LRAT certificate audit failed:\n{combined}",
        )

        for target in all_targets:
            with self.subTest(axiom_audit=target):
                axioms = _parse_semantic_axiom_ok(combined, target)
                self.assertIsNotNone(
                    axioms, f"Missing `ZENSIN_AXIOM_AUDIT_OK {target}` output:\n{combined}"
                )
                assert axioms is not None
                self.assertNotIn("sorryAx", axioms, f"`sorryAx` detected in {target}!")
                if target in core_pure_theorems:
                    for ax in axioms:
                        self.assertIn(
                            ax,
                            FOUNDATIONAL_LEAN_AXIOMS,
                            f"Compiler core theorem {target} must not depend on reflection axiom '{ax}'",
                        )

    @unittest.skipIf(GCC_BIN is None or RUSTC_BIN is None, "gcc or rustc missing")
    def test_multi_seed_csmith_soak_across_3_independent_seeds(self) -> None:
        for seed in (0x1111_AAAA, 0x2222_BBBB, 0x3333_CCCC):
            with self.subTest(seed=hex(seed)):
                prog = RandomZsGenerator(seed=seed).gen_differential_program(num_fns=10)
                checked = analyze(parse(print_program(prog)))
                rng = random.Random(seed ^ 0x5555)
                calls = [(f"rand_fn_{i}", rng.getrandbits(64), rng.getrandbits(64)) for i in range(10) for _ in range(8)]

                py_mod = load_python_module(checked)
                py_mod.reset_all_mem()
                py_res = [f"{getattr(py_mod, fn)(x, y):016x}" for fn, x, y in calls]
                py_res.append(" ".join(f"{w:016x}" for w in py_mod.scratch_mem))
                expected = "\n".join(py_res)

                body_lines = [f'    printf("%016" PRIx64 "\\n", {fn}({hex(x)}ULL, {hex(y)}ULL));' for fn, x, y in calls]
                body_lines.append('    for (int i = 0; i < 16; ++i) printf("%s%016" PRIx64, (i ? " " : ""), scratch_mem[i]);')
                body_lines.append('    printf("\\n");')
                main_c = "int main(void) {\n" + "\n".join(body_lines) + "\n    return 0;\n}\n"

                with tempfile.TemporaryDirectory() as tmpdir:
                    tmp = Path(tmpdir)
                    cf = tmp / "s.c"
                    ce = tmp / "s_c.exe"
                    cf.write_text(emit_c(checked) + "\n#include <stdio.h>\n#include <inttypes.h>\n" + main_c, encoding="utf-8")
                    subprocess.run([GCC_BIN, "-std=c11", "-O2", str(cf), "-o", str(ce)], check=True, capture_output=True)
                    c_out = subprocess.run([str(ce)], check=True, capture_output=True, text=True).stdout.strip()

                    rf = tmp / "s.rs"
                    ro = tmp / "s.o"
                    rd = tmp / "d.c"
                    rexe = tmp / "s_rs.exe"
                    rf.write_text(emit_rust(checked, include_no_std_attr=True, extern_c_abi=True), encoding="utf-8")
                    exts = ["#include <stdint.h>", "#include <stdio.h>", "#include <inttypes.h>", "extern uint64_t scratch_mem[16];"]
                    exts.extend(f"extern uint64_t rand_fn_{i}(uint64_t, uint64_t);" for i in range(10))
                    rd.write_text("\n".join(exts) + "\n" + main_c, encoding="utf-8")
                    subprocess.run([RUSTC_BIN, "--edition=2021", "--crate-type=lib", "--emit=obj", "-C", "panic=abort", "-O", str(rf), "-o", str(ro)], check=True, capture_output=True)
                    subprocess.run([GCC_BIN, "-std=c11", "-O2", str(rd), str(ro), "-o", str(rexe)], check=True, capture_output=True)
                    rs_out = subprocess.run([str(rexe)], check=True, capture_output=True, text=True).stdout.strip()

                self.assertEqual(expected, c_out)
                self.assertEqual(expected, rs_out)


if __name__ == "__main__":
    unittest.main()
