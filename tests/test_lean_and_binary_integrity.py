"""Structural Lean 4 Formalization Validator, `build/` + `proofs/` Architecture Audit,
DWARF `#line` Source-Map Verification, Binary `.o` Zero-Runtime-Dependency Symbol Audit (`nm`),
and Multi-Seed Csmith Soak Tests.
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
from zsc.builder import build_project, discover_default_sources, sha256_text
from zsc.codegen_c import emit_c
from zsc.codegen_lean import emit_lean_spec
from zsc.codegen_py import load_python_module
from zsc.codegen_rust import emit_rust
from zsc.parser import parse
from zsc.printer import print_program
from zsc.sema import analyze


ROOT_DIR = Path(__file__).resolve().parent.parent
LEAN_DIR = ROOT_DIR / "lean"
PROOFS_DIR = ROOT_DIR / "proofs"
BUILD_DIR = ROOT_DIR / "build"
EXAMPLES_DIR = ROOT_DIR / "examples"

GCC_BIN = shutil.which("gcc")
RUSTC_BIN = shutil.which("rustc")
NM_BIN = shutil.which("nm")
OBJDUMP_BIN = shutil.which("objdump")


GENERATED_MAPPING = (
    ("examples/page_align.zs", "PageAlign"),
    ("examples/frame_allocator.zs", "FrameAllocator"),
    ("examples/capability_vault.zs", "CapabilityVault"),
    ("examples/trap_dispatch.zs", "TrapDispatch"),
    ("examples/microkernel_ipc.zs", "MicrokernelIpc"),
    ("examples/sv39_mmu_grown.zs", "Sv39MmuGrown"),
    ("examples/self_lexer.zs", "SelfLexer"),
    ("examples/riscv_trap_kernel.zs", "RiscvTrapKernel"),
    ("examples/secded_ecc.zs", "SecdedEcc"),
    ("examples/cfi_glitch_guard.zs", "CfiGlitchGuard"),
    ("editors/vscode-zensin/lsp_tokens.zs", "LspTokens"),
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
    @classmethod
    def setUpClass(cls) -> None:
        # Ensure `build/` is populated (hits `manifest.json` cache in <50ms if already warm!)
        summary = build_project(discover_default_sources(ROOT_DIR))
        assert summary.all_verified, "Default repository `zsc build` failed in setUpClass"

    def test_retired_generated_dir_is_absent_and_bundled_runtime_matches_core(self) -> None:
        """Verifies `lean/Zensin/Generated/` is permanently deleted and `zsc/lean_runtime/`
        + `editors/vscode-zensin/bundled/` match canonical compiler sources byte-for-byte.
        """
        self.assertFalse(
            (LEAN_DIR / "Zensin" / "Generated").exists(),
            "lean/Zensin/Generated/ must not exist; generated specs belong in gitignored build/lean/Gen/!",
        )
        runtime_dir = ROOT_DIR / "zsc" / "lean_runtime"
        self.assertEqual(
            (runtime_dir / "Tactics.lean").read_text(encoding="utf-8").replace("\r\n", "\n"),
            (LEAN_DIR / "Zensin" / "Tactics.lean").read_text(encoding="utf-8").replace("\r\n", "\n"),
        )
        self.assertEqual(
            (runtime_dir / "AxiomAudit.lean").read_text(encoding="utf-8").replace("\r\n", "\n"),
            (LEAN_DIR / "Zensin" / "AxiomAudit.lean").read_text(encoding="utf-8").replace("\r\n", "\n"),
        )
        self.assertEqual(
            (runtime_dir / "lean-toolchain").read_text(encoding="utf-8").strip(),
            (ROOT_DIR / "lean-toolchain").read_text(encoding="utf-8").strip(),
        )

        bundled_zsc = ROOT_DIR / "editors" / "vscode-zensin" / "bundled" / "zsc"
        for py_file in sorted((ROOT_DIR / "zsc").glob("*.py")):
            self.assertEqual(
                (bundled_zsc / py_file.name).read_text(encoding="utf-8").replace("\r\n", "\n"),
                py_file.read_text(encoding="utf-8").replace("\r\n", "\n"),
                f"Bundled {py_file.name} is out of sync with zsc/{py_file.name}",
            )

    def test_all_lean_imports_namespaces_and_brackets_are_valid(self) -> None:
        lean_files = (
            sorted(LEAN_DIR.rglob("*.lean"))
            + sorted(PROOFS_DIR.rglob("*.lean"))
            + sorted((BUILD_DIR / "lean" / "Gen").glob("*.lean"))
            + sorted((BUILD_DIR / "lean" / "Gate").glob("*.lean"))
        )
        self.assertGreaterEqual(len(lean_files), 33)

        def import_exists(imp_name: str) -> bool:
            rel = Path(*imp_name.split(".")).with_suffix(".lean")
            return any(
                (base / rel).is_file()
                for base in (LEAN_DIR, PROOFS_DIR, BUILD_DIR / "lean")
            )

        for lf in lean_files:
            if lf.name == "lakefile.lean":
                continue
            with self.subTest(lean_file=str(lf.relative_to(ROOT_DIR))):
                clean = strip_lean_comments(lf.read_text(encoding="utf-8"))

                # 1. Every local `import Foo.Bar` resolves inside `{lean/, proofs/, build/lean/}`
                for imp_m in re.finditer(r"(?m)^\s*import\s+([A-Za-z0-9_.]+)", clean):
                    imp_name = imp_m.group(1)
                    if imp_name.split(".")[0] in ("Std", "Init", "Lean"):
                        continue
                    self.assertTrue(
                        import_exists(imp_name),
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
                for sc_m in re.finditer(r"(?m)^[ \t]*(namespace|section|end)[ \t]+([A-Za-z0-9_.]+)", clean):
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
        for rel_zs, mod_name in GENERATED_MAPPING:
            with self.subTest(module=mod_name):
                zs_path = ROOT_DIR / rel_zs
                zs_text = zs_path.read_text(encoding="utf-8")
                checked = analyze(parse(zs_text))
                spec_mod = f"Gen.{mod_name}"
                expected_spec = emit_lean_spec(
                    checked,
                    spec_mod,
                    source_label=rel_zs,
                    source_sha256=sha256_text(zs_text),
                )
                spec_path = BUILD_DIR / "lean" / "Gen" / f"{mod_name}.lean"
                actual_spec = spec_path.read_text(encoding="utf-8")
                self.assertEqual(
                    expected_spec.replace("\r\n", "\n"),
                    actual_spec.replace("\r\n", "\n"),
                    f"{spec_path} is out of sync with {rel_zs}; run zsc build",
                )
                self.assertIn(f"-- @zs-span {rel_zs}:", actual_spec)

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

    @unittest.skipIf(GCC_BIN is None or OBJDUMP_BIN is None, "gcc/objdump missing")
    def test_c11_line_directives_map_dwarf_debug_lines_back_to_zs(self) -> None:
        """Milestone 3 Gate: compiles `build/c/frame_allocator.c` with `gcc -g -c` and verifies
        the compiled `.o` DWARF line table maps machine instructions directly back to
        `examples/frame_allocator.zs` line numbers.
        """
        c_file = BUILD_DIR / "c" / "frame_allocator.c"
        c_text = c_file.read_text(encoding="utf-8")
        self.assertIn('@generated by zsc build — DO NOT EDIT', c_text)
        self.assertIn('#line 20 "examples/frame_allocator.zs"', c_text)

        with tempfile.TemporaryDirectory() as tmpdir:
            obj_path = Path(tmpdir) / "frame_allocator_dbg.o"
            subprocess.run(
                [GCC_BIN, "-std=c11", "-ffreestanding", "-g", "-c", str(c_file), "-o", str(obj_path)],
                check=True,
                capture_output=True,
            )
            dwarf_out = subprocess.run(
                [OBJDUMP_BIN, "--dwarf=decodedline", str(obj_path)],
                check=True,
                capture_output=True,
                text=True,
            ).stdout
        self.assertIn("frame_allocator.zs", dwarf_out)
        self.assertRegex(dwarf_out, r"frame_allocator\.zs\s+20\s+0x")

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
        """Runs the actual Lean 4 kernel (`lake build`) across `Zensin`, `Proofs`, and all 11
        `Gate.*Gate` targets and semantically audits axioms + LRAT certificates via `Zensin.AxiomAudit`.
        """
        toolchain = find_lean_toolchain()
        self.assertIsNotNone(
            toolchain,
            "Lean 4 toolchain (lake/lean) must be installed and executable to pass the real proof gate!",
        )
        assert toolchain is not None
        lake_bin, lean_bin = toolchain

        gate_mods = [f"Gate.{mod}Gate" for _, mod in GENERATED_MAPPING]
        proof_mods = ["FrameAllocator", "CapabilityVault", "SecdedEcc", "CfiGlitchGuard"]
        build_targets = ["Zensin", *[f"+{m}" for m in proof_mods], *[f"+{g}" for g in gate_mods]]

        build_res = subprocess.run(
            [str(lake_bin), "build", *build_targets],
            cwd=str(ROOT_DIR),
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            check=False,
        )
        self.assertEqual(
            build_res.returncode,
            0,
            f"`lake build` failed (exit {build_res.returncode}):\n{build_res.stdout}\n{build_res.stderr}",
        )

        core_pure_theorems = (
            "Zensin.State.readRef_writeRef_same",
            "Zensin.State.readRef_writeRef_other",
            "Zensin.vc_soundness",
            "Zensin.compileExpr_correct",
            "Zensin.compileExprList_correct",
            "Zensin.compileCallee_correct",
            "Zensin.compileStmt_simulation",
            "Zensin.verified_c_compilation_sound",
            "Zensin.anfExpr_sound",
            "Zensin.anfCallee_sound",
            "Zensin.anfExprList_sound",
            "Zensin.anf_c_left_to_right_sound",
        )
        authored_theorems = (
            "Proofs.FrameAllocator.alloc_specific_frame_oom_when_taken",
            "Proofs.FrameAllocator.alloc_specific_frame_correct",
            "Proofs.FrameAllocator.alloc_specific_frame_non_interference",
            "Proofs.FrameAllocator.alloc_then_free_roundtrip",
            "Proofs.CapabilityVault.detect_1bit_flip_in_base",
            "Proofs.CapabilityVault.detect_1bit_flip_in_size",
            "Proofs.CapabilityVault.detect_1bit_flip_in_perms",
            "Proofs.CapabilityVault.detect_1bit_flip_in_tag",
            "Proofs.CapabilityVault.mint_root_cap_slot_isolation",
            "Proofs.CapabilityVault.attenuate_cap_slot_isolation",
            "Proofs.CapabilityVault.mint_then_check_access_ok",
            "Proofs.CapabilityVault.revoke_then_check_access_denied",
            "Proofs.CapabilityVault.mint_then_single_bit_corrupt_traps",
            "Proofs.SecdedEcc.secded_roundtrip_exact",
            "Proofs.SecdedEcc.secded_heals_any_1bit_flip",
            "Proofs.SecdedEcc.secded_detects_any_2bit_flip",
            "Proofs.CfiGlitchGuard.cfi_signature_bijection_under_triple_branch_skip",
        )
        module_gates = tuple(f"{g}.verified_module" for g in gate_mods)
        all_targets = core_pure_theorems + authored_theorems + module_gates

        imports = ["import Zensin"] + [f"import {m}" for m in proof_mods] + [f"import {g}" for g in gate_mods]
        eval_cmds = [
            f"#eval show Lean.Meta.MetaM Unit from Zensin.AxiomAudit.cliAuditTarget ``{t} false"
            for t in core_pure_theorems
        ] + [
            f"#eval show Lean.Meta.MetaM Unit from Zensin.AxiomAudit.cliAuditTarget ``{t} true"
            for t in authored_theorems + module_gates
        ]

        harness = "\n".join(imports) + "\n\n" + "\n".join(eval_cmds) + "\n"
        ax_res = subprocess.run(
            [str(lake_bin), "env", str(lean_bin), "--stdin"],
            cwd=str(ROOT_DIR),
            input=harness,
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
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

    @unittest.skipIf(GCC_BIN is None, "gcc missing")
    def test_milestone_a_verified_lean_core_multi_function_module_proof_and_c11_gcc(self) -> None:
        """Milestone A End-to-End Gate:
        Exercises multi-function `Zensin.ModuleIR` (`const`, `mem`, `pred`, `ext fn`, direct calls,
        `#local` & `#mem[idx]` `MemRef` lenses, and `Zensin.anfStmt` left-to-right nested call
        lowering) inside Lean 4:
        1. Evaluates both `execStmt` and `execCStmt (compileModule demoMod)` in Lean 4 and checks
           exact left-to-right simulation (`(bump_ref(#acc, 10) * 100) + bump_ref(#acc, 20) == 515`).
        2. Emits Freestanding C11 directly from Lean 4 (`Zensin.emitVerifiedModuleC11`), verifies
           `pred` and `must` are 100% erased, compiles with `gcc -std=c11 -Wall -Wextra -Werror -pedantic`,
           and confirms the native binary produces identical results (`550`, `slots[2] == 35`).
        """
        toolchain = find_lean_toolchain()
        self.assertIsNotNone(toolchain)
        assert toolchain is not None
        lake_bin, lean_bin = toolchain
        subprocess.run(
            [str(lake_bin), "build", "Zensin"],
            cwd=str(ROOT_DIR),
            check=True,
            capture_output=True,
        )

        lean_driver = """import Zensin

open Zensin

def bumpRefFn : FnIR :=
  { name := "bump_ref"
    params := [{ name := "p", ty := .ptr .u64 }, { name := "delta", ty := .u64 }]
    retType := some .u64
    body := Stmt.ofList [
      .letBind "prev" (.deref (.var "p")) .u64,
      .storeDeref (.var "p") (.binary .add (.var "prev") (.var "delta")),
      .ret (some (.var "prev"))
    ] }

def entrySurfaceBody : SurfaceStmt :=
  .seq (.must (.predCall "ValidIdx" [.var "idx" .u64]))
  (.seq (.letBind "seed" (.call .u64 (.direct "hw_read_seed") [.wordLit 1#64]) .u64)
  (.seq (.letBind "acc" (.binary .bitAnd (.var "seed" .u64) (.constVar "MASK" .u64)) .u64)
  (.seq (.letBind "pair_sum"
          (.binary .add
            (.binary .mul
              (.call .u64 (.direct "bump_ref") [.refVar "acc" .u64, .wordLit 10#64])
              (.wordLit 100#64))
            (.call .u64 (.direct "bump_ref") [.refVar "acc" .u64, .wordLit 20#64]))
          .u64)
  (.seq (.exprCall (some .u64) (.direct "bump_ref")
          [.refMem "slots" (.var "idx" .u64) .u64, .var "acc" .u64])
        (.ret (some (.binary .add (.var "pair_sum" .u64) (.memLoad "slots" (.var "idx" .u64) .u64))))))))

def entryFn : FnIR :=
  { name := "entry"
    params := [{ name := "idx", ty := .u64 }]
    retType := some .u64
    body := (anfStmt 0 entrySurfaceBody).1 }

def demoMod : ModuleIR :=
  { consts := [{ name := "MASK", ty := .u64, value := .wordLit 0xFF#64 }]
    mems   := [{ name := "slots", size := 4#64, elemType := .u64 }]
    preds  := [{ name := "ValidIdx",
                 params := [{ name := "i", ty := .u64 }],
                 body := .binary .lt (.var "i") (.wordLit 4#64) }]
    extFns := [{ name := "hw_read_seed",
                 params := [{ name := "ch", ty := .u64 }],
                 retName := some "seed",
                 retType := some .u64,
                 preCond := some (.binary .lt (.var "ch") (.wordLit 2#64)),
                 postCond := some (.binary .le (.var "seed") (.wordLit 0xFF#64)) }]
    fns    := [bumpRefFn, entryFn] }

def mockExt : ExtOracle := fun fnName args st =>
  if fnName == "hw_read_seed" then
    match args with
    | [.word ch] => some (some (.word (ch + 4#64)), st)
    | _ => none
  else
    none

#eval show IO Unit from do
  let some st0 := initModuleState demoMod
    | throw (IO.userError "initModuleState failed")
  let callSt : Stmt := .callStmt (.letVar "res" .u64) (.direct "entry") [.wordLit 2#64]
  let zOut := execStmt demoMod mockExt 16 st0 callSt
  let cOut := execCStmt (compileModule demoMod) mockExt 16 st0 (compileStmt demoMod callSt)
  match zOut, cOut with
  | .next sZ, .next sC =>
      if sZ.vars "res" != some (.word 550#64) || sC.vars "res" != some (.word 550#64) then
        throw (IO.userError "unexpected return value")
      if sZ.mem "slots" 2#64 != 35#64 || sC.mem "slots" 2#64 != 35#64 then
        throw (IO.userError "unexpected mem state")
  | _, _ =>
      throw (IO.userError "simulation did not terminate normally")
  IO.println "===BEGIN_LEAN_C11==="
  IO.println (emitVerifiedModuleC11 demoMod)
  IO.println "===END_LEAN_C11==="
"""
        proc = subprocess.run(
            [str(lake_bin), "env", str(lean_bin), "--stdin"],
            cwd=str(ROOT_DIR),
            input=lean_driver,
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            check=False,
        )
        self.assertEqual(
            proc.returncode,
            0,
            f"Lean 4 Milestone A driver failed:\n{proc.stdout}\n{proc.stderr}",
        )
        m = re.search(
            r"===BEGIN_LEAN_C11===\s*(.*?)\s*===END_LEAN_C11===",
            proc.stdout,
            re.DOTALL,
        )
        self.assertIsNotNone(m, f"Missing C11 output block:\n{proc.stdout}")
        assert m is not None
        emitted_c11 = m.group(1)

        # `pred ValidIdx` and `must(...)` must be 100% erased from the C11 translation unit!
        self.assertNotIn("ValidIdx", emitted_c11)
        self.assertNotIn("must", emitted_c11)
        self.assertIn("extern uint64_t hw_read_seed(uint64_t ZS_UNUSED ch);", emitted_c11)

        c_harness = (
            emitted_c11
            + "\n#include <stdio.h>\n#include <inttypes.h>\n"
            + "uint64_t hw_read_seed(uint64_t ch) { return ch + 4ULL; }\n"
            + "int main(void) {\n"
            + "    uint64_t r = entry(2ULL);\n"
            + '    printf("%" PRIu64 " %" PRIu64 "\\n", r, slots[2]);\n'
            + "    return 0;\n"
            + "}\n"
        )
        with tempfile.TemporaryDirectory() as tmpdir:
            c_file = Path(tmpdir) / "lean_emitted.c"
            exe_file = Path(tmpdir) / "lean_emitted.exe"
            c_file.write_text(c_harness, encoding="utf-8")
            gcc_proc = subprocess.run(
                [
                    GCC_BIN,
                    "-std=c11",
                    "-Wall",
                    "-Wextra",
                    "-Werror",
                    "-pedantic",
                    "-O2",
                    str(c_file),
                    "-o",
                    str(exe_file),
                ],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(
                gcc_proc.returncode,
                0,
                f"GCC rejected Lean-emitted Freestanding C11:\n{gcc_proc.stderr}\nCode:\n{c_harness}",
            )
            run_out = subprocess.run(
                [str(exe_file)], check=True, capture_output=True, text=True
            ).stdout.strip()
            self.assertEqual(run_out, "550 35")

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
