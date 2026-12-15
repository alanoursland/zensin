"""Audit Surface Report, Anti-Specification-Gaming Analyzer & Real Lean 4 Kernel Proof Gate.

Prints a compact, human-verifiable summary of:
1. Predicate definitions (`pred`) + automated triviality warnings (always-true / always-false).
2. External / privileged hardware boundaries (`ext fn` and `mem` regions).
3. Indirect control-flow call sites (`(@fn_ref)(...)`).
4. Function contracts (`Assumes` -> `Guarantees`) + vacuous-precondition warnings.
5. Companion Lean 4 proof-file gate verification via the REAL Lean 4 kernel:
   - Exact live specification equivalence check (preventing stale `.lean` specs/proofs from
     unlocking compilation after `.zs` source edits),
   - `lake build` + `lake env lean` kernel typechecking of `ProofSuite` and every obligation,
   - Semantic kernel `ConstantInfo` & LRAT certificate verification via `Zensin.AxiomAudit`
     (zero regex/naming-convention trust; rejects `sorryAx`, custom axioms, and forged certificates).
"""

from __future__ import annotations
from dataclasses import dataclass, field
import os
from pathlib import Path
import random
import re
import shutil
import subprocess
import tempfile
from typing import Dict, FrozenSet, List, Optional, Tuple
from .ast_nodes import BoolLit, MemDecl
from .codegen_lean import emit_lean_spec
from .codegen_py import load_python_module
from .fuzzer import BOUNDARY_WORDS, _gen_arg, build_predicate_pools
from .printer import format_expr, format_param, format_type
from .sema import BOOL_TYPE, U64_TYPE, CheckedProgram


FOUNDATIONAL_LEAN_AXIOMS: FrozenSet[str] = frozenset(
    {
        "propext",
        "Quot.sound",
        "Classical.choice",
    }
)

DEFAULT_LEAN_WORKSPACE: Path = Path(__file__).resolve().parent.parent


@dataclass
class LeanProofAudit:
    proof_path: str
    passed: bool
    missing_theorems: List[str] = field(default_factory=list)
    forbidden_tokens: List[Tuple[int, str]] = field(default_factory=list)  # (line_no, token)
    stale_spec: bool = False
    kernel_verified: bool = False
    axioms_used: List[str] = field(default_factory=list)
    unauthorized_axioms: List[str] = field(default_factory=list)
    kernel_error: Optional[str] = None


@dataclass
class AuditReport:
    warnings: List[str]
    summary_text: str
    lean_audit: Optional[LeanProofAudit] = None


def find_lean_toolchain() -> Optional[Tuple[Path, Path]]:
    """Locates `(lake_bin, lean_bin)` on `PATH` or under `~/.elan/bin`."""
    lake_w = shutil.which("lake")
    lean_w = shutil.which("lean")
    if lake_w and lean_w:
        return Path(lake_w), Path(lean_w)

    exe_suffix = ".exe" if os.name == "nt" else ""
    candidate_dirs: List[Path] = []
    elan_env = os.environ.get("ELAN_HOME")
    if elan_env:
        candidate_dirs.append(Path(elan_env) / "bin")
    candidate_dirs.append(Path.home() / ".elan" / "bin")

    for d in candidate_dirs:
        lk = d / f"lake{exe_suffix}"
        ln = d / f"lean{exe_suffix}"
        if lk.is_file() and ln.is_file():
            return lk, ln
    return None


def _find_lake_workspace(proof_file: Path) -> Optional[Path]:
    resolved = proof_file.resolve()
    for parent in [resolved.parent, *resolved.parents]:
        if (parent / "lakefile.lean").is_file() or (parent / "lakefile.toml").is_file():
            return parent
        cand_build_lean = parent / "build" / "lean"
        if (cand_build_lean / "lakefile.lean").is_file():
            return cand_build_lean
    if (DEFAULT_LEAN_WORKSPACE / "lakefile.lean").is_file() or (
        DEFAULT_LEAN_WORKSPACE / "lakefile.toml"
    ).is_file():
        return DEFAULT_LEAN_WORKSPACE
    # Materialize a standalone ephemeral Lake workspace under `proof_file.parent / "build" / "lean"`
    from .builder import ensure_lake_workspace, resolve_project_layout

    layout = resolve_project_layout(resolved)
    ensure_lake_workspace(layout)
    if (layout.lake_workspace_dir / "lakefile.lean").is_file():
        return layout.lake_workspace_dir
    return None


def strip_lean_comments(text: str) -> str:
    """Removes Lean 4 block comments `/- ... -/` (nested) and line comments `-- ...`
    while preserving string/char literals and exact line numbers so `sorry` / `axiom`
    line reporting stays exact.
    """
    chars = list(text)
    n = len(chars)
    i = 0
    depth = 0
    while i < n:
        if depth == 0:
            if chars[i] == "'":
                if i + 3 < n and chars[i + 1] == "\\" and chars[i + 3] == "'":
                    i += 4
                    continue
                if i + 2 < n and chars[i + 1] != "\\" and chars[i + 2] == "'":
                    i += 3
                    continue
            if chars[i] == '"':
                i += 1
                while i < n:
                    if chars[i] == "\\" and i + 1 < n:
                        i += 2
                    elif chars[i] == '"':
                        i += 1
                        break
                    else:
                        i += 1
                continue
            if i + 1 < n and chars[i] == "/" and chars[i + 1] == "-":
                depth = 1
                chars[i] = " "
                chars[i + 1] = " "
                i += 2
                continue
            if i + 1 < n and chars[i] == "-" and chars[i + 1] == "-":
                while i < n and chars[i] != "\n":
                    chars[i] = " "
                    i += 1
                continue
            i += 1
        else:
            if i + 1 < n and chars[i] == "/" and chars[i + 1] == "-":
                depth += 1
                chars[i] = " "
                chars[i + 1] = " "
                i += 2
            elif i + 1 < n and chars[i] == "-" and chars[i + 1] == "/":
                depth -= 1
                chars[i] = " "
                chars[i + 1] = " "
                i += 2
            else:
                if chars[i] != "\n":
                    chars[i] = " "
                i += 1
    return "".join(chars)


LEAN_MODULE_HEADER_RE = re.compile(
    r"\s*(?P<hdr>(?:module\b(?:\s+prelude\b)?|prelude\b)(?:\s*;)*)"
)

LEAN_HEADER_IMPORT_RE = re.compile(
    r"\s*(?:;\s*)*(?P<stmt>(?:(?:public|meta)\s+)*import(?:\s+(?:all|runtime))?\s+(?P<mod>[A-Za-z0-9_.«»']+)(?:\s*;)*)"
)

LEAN_IMPORT_RE = re.compile(
    r"(?m)(?:^|(?<=;))[ \t]*(?P<stmt>(?:(?:public|meta)\s+)*import(?:\s+(?:all|runtime))?\s+(?P<mod>[A-Za-z0-9_.«»']+)(?:[ \t]*;)*)"
)


def _normalize_newlines(s: str) -> str:
    return s.replace("\r\n", "\n").strip()


def strip_lean_import_decls(raw: str) -> Tuple[List[str], str]:
    """Parses the top-level Lean 4 module header (`[module] [prelude]` and all `import` /
    `public import` / `meta import` / `import all` / `import runtime` declarations, including
    `;`-separated headers) and blanks out ONLY the header/import/semicolon syntax tokens while
    preserving all comments and exact line numbers.
    """
    clean = strip_lean_comments(raw)
    chars = list(raw)
    imports: List[str] = []
    pos = 0

    mod_m = LEAN_MODULE_HEADER_RE.match(clean, pos)
    if mod_m is not None:
        for idx in range(mod_m.start("hdr"), mod_m.end("hdr")):
            if clean[idx] not in (" ", "\t", "\r", "\n"):
                chars[idx] = " "
        pos = mod_m.end()

    while True:
        imp_m = LEAN_HEADER_IMPORT_RE.match(clean, pos)
        if imp_m is None:
            break
        imports.append(imp_m.group("mod"))
        for idx in range(imp_m.start(), imp_m.end()):
            if clean[idx] not in (" ", "\t", "\r", "\n"):
                chars[idx] = " "
        pos = imp_m.end()

    return imports, "".join(chars)


def collect_workspace_proof_deps(
    primary_file: Path,
    lean_root: Path,
    *,
    skip_modules: FrozenSet[str] = frozenset(),
) -> Tuple[Tuple[str, ...], List[Tuple[int, str]]]:
    """Transitively discovers all local workspace `.lean` helper modules imported by `primary_file`
    (supporting `import`, `public import`, `meta import`, `import all`) and collects any forbidden
    surface tokens (`sorry`, `sorryAx`, `admit`, `axiom`) inside those helper files.
    """
    resolved_primary = primary_file.resolve()
    resolved_root = lean_root.resolve()
    search_bases = (
        resolved_root / "proofs",
        resolved_root.parent.parent / "proofs"
        if resolved_root.name == "lean"
        else resolved_root / "proofs",
        resolved_root,
        resolved_root / "build" / "lean",
        resolved_root / "lean",
        resolved_primary.parent,
    )
    skip_pkgs = {"Std", "Init", "Lean", "Zensin", "Gen", "Gate"}

    visited: set[Path] = set()
    dep_modules: List[str] = []
    dep_forbidden: List[Tuple[int, str]] = []
    queue: List[Path] = [resolved_primary]

    while queue:
        cur = queue.pop(0)
        if cur in visited or not cur.is_file():
            continue
        visited.add(cur)
        cur_raw = cur.read_text(encoding="utf-8")
        cur_clean = strip_lean_comments(cur_raw)
        if cur != resolved_primary:
            for line_no, line in enumerate(cur_clean.splitlines(), start=1):
                for bad in ("sorry", "sorryAx", "admit", "axiom"):
                    if re.search(rf"\b{bad}\b", line):
                        dep_forbidden.append((line_no, bad))

        cur_imps, _ = strip_lean_import_decls(cur_raw)
        for imp in cur_imps:
            imp_clean = imp.replace("«", "").replace("»", "")
            if (
                imp in skip_modules
                or imp_clean in skip_modules
                or imp_clean.split(".", 1)[0] in skip_pkgs
            ):
                continue
            imp_rel = Path(*imp_clean.split(".")).with_suffix(".lean")
            resolved_dep = next(
                (
                    (base / imp_rel).resolve()
                    for base in search_bases
                    if (base / imp_rel).is_file()
                ),
                None,
            )
            if resolved_dep is not None:
                if imp not in dep_modules:
                    dep_modules.append(imp)
                if resolved_dep not in visited:
                    queue.append(resolved_dep)

    return tuple(dep_modules), dep_forbidden


def _resolve_imported_spec_file(
    imports: List[str],
    spec_ns: str,
    proof_dir: Path,
    lean_root: Path,
) -> Optional[Path]:
    """Resolves the `.lean` file corresponding to the imported `<spec_ns>` specification."""
    matching_imps = [
        imp for imp in imports if imp == spec_ns or imp.endswith(f".{spec_ns}")
    ]
    for imp in matching_imps:
        rel = Path(*imp.split(".")).with_suffix(".lean")
        for base in (
            lean_root,
            lean_root / "build" / "lean",
            lean_root / "lean",
            proof_dir,
        ):
            cand = base / rel
            if cand.is_file():
                return cand
    return None


def _resolve_lake_module_name(rel_to_root: Path) -> Optional[str]:
    parts = rel_to_root.with_suffix("").parts
    if len(parts) >= 3 and parts[:2] == ("build", "lean") and parts[2] in ("Gen", "Gate", "Zensin"):
        return ".".join(parts[2:])
    if len(parts) >= 2 and parts[0] == "lean" and parts[1] == "Zensin":
        return ".".join(parts[1:])
    if len(parts) == 2 and parts[0] == "proofs":
        return parts[1]
    if len(parts) >= 2 and parts[0] in ("Gen", "Gate", "Zensin"):
        return ".".join(parts)
    return None


def _is_workspace_import_resolvable(imp: str, lean_root: Path) -> bool:
    rel = Path(*imp.split(".")).with_suffix(".lean")
    return any(
        (base / rel).is_file()
        for base in (
            lean_root,
            lean_root / "build" / "lean",
            lean_root / "lean",
            lean_root / "proofs",
            lean_root.parent.parent / "proofs" if lean_root.name == "lean" else lean_root / "proofs",
        )
    )


def _parse_semantic_axiom_ok(output: str, target_const: str) -> Optional[List[str]]:
    esc = re.escape(target_const)
    m = re.search(rf"ZENSIN_AXIOM_AUDIT_OK\s+{esc}:\s*\[([^\]]*)\]", output)
    if m is None:
        return None
    raw_list = m.group(1).strip()
    if not raw_list:
        return []
    return [tok.strip() for tok in raw_list.split(",") if tok.strip()]


def _extract_unauthorized_from_error(output: str) -> List[str]:
    found: List[str] = []
    for pat in (
        r"FORBIDDEN AXIOM '([^']+)'",
        r"UNAUTHORIZED AXIOM '([^']+)'",
        r"FORBIDDEN UNSAFE AXIOM '([^']+)'",
        r"FORGED BV_DECIDE CERTIFICATE REJECTED: '([^']+)'",
    ):
        for m in re.finditer(pat, output):
            ax = m.group(1)
            if ax not in found:
                found.append(ax)
    return found


def audit_lean_proof_file(checked: CheckedProgram, proof_file: Path) -> LeanProofAudit:
    """Verifies `proof_file` against `checked` through the real Lean 4 kernel:
    1. Verifies the imported `<Spec>.lean` file matches `emit_lean_spec(checked, spec_ns)`
       from the live `.zs` source (blocking stale specs/proofs after `.zs` edits).
    2. Compiles `<Spec>.lean` and `<Proofs>.lean` through `lake build` / `lean`.
    3. Verifies `<ProofNs>.verified_module : <SpecNs>.ProofSuite` and every individual
       obligation proof inside the Lean 4 kernel (plus live-spec definitional equality
       for pure modules).
    4. Runs `Zensin.AxiomAudit.cliAuditTarget` inside Lean 4 to semantically inspect
       every transitive `ConstantInfo` and re-execute every `verifyBVExpr` LRAT certificate.
    """
    if not proof_file.is_file():
        return LeanProofAudit(
            proof_path=str(proof_file),
            passed=False,
            kernel_verified=False,
            kernel_error=f"Proof file does not exist: {proof_file}",
        )

    raw = proof_file.read_text(encoding="utf-8")
    clean = strip_lean_comments(raw)

    forbidden: List[Tuple[int, str]] = []
    for line_no, line in enumerate(clean.splitlines(), start=1):
        for bad in ("sorry", "sorryAx", "admit", "axiom"):
            if re.search(rf"\b{bad}\b", line):
                forbidden.append((line_no, bad))

    all_obs = [ob for c in checked.fn_contracts.values() for ob in c.obligations]
    imports, _ = strip_lean_import_decls(raw)

    ns_match = re.search(r"(?m)^\s*namespace\s+([A-Za-z0-9_.]+)", clean)
    suite_match = re.search(
        r"\b(?:theorem|lemma|def)\s+verified_module\s*:\s*([A-Za-z0-9_.]+)\.ProofSuite\b",
        clean,
    )

    # Support minimal authored `proofs/<Module>.lean` files (which import `Gen.<Module>` and omit
    # `verified_module` boilerplate because `Gate.<Module>Gate` auto-discharges via `zs_discharge_or`)!
    expected_gen_imp = f"Gen.{proof_file.stem}"
    gen_imp_match = (
        expected_gen_imp
        if expected_gen_imp in imports
        else next((imp for imp in imports if imp.startswith("Gen.")), None)
    )
    is_authored_minimal_proof = suite_match is None and gen_imp_match is not None

    if is_authored_minimal_proof:
        assert gen_imp_match is not None
        mod_short = gen_imp_match.split(".", 1)[1]
        lean_root = _find_lake_workspace(proof_file)
        if lean_root is None:
            return LeanProofAudit(
                proof_path=str(proof_file),
                passed=False,
                forbidden_tokens=forbidden,
                kernel_verified=False,
                kernel_error="Could not locate Lean 4 Lake workspace (lakefile.lean).",
            )
        resolved_proof = proof_file.resolve()
        resolved_root = lean_root.resolve()
        dep_mods, dep_forbidden = collect_workspace_proof_deps(
            resolved_proof,
            resolved_root,
            skip_modules=frozenset({gen_imp_match}),
        )
        forbidden.extend(dep_forbidden)
        spec_file = _resolve_imported_spec_file(
            imports, gen_imp_match, resolved_proof.parent, resolved_root
        )
        if spec_file is None:
            return LeanProofAudit(
                proof_path=str(proof_file),
                passed=False,
                forbidden_tokens=forbidden,
                stale_spec=True,
                kernel_verified=False,
                kernel_error=f"Generated spec '{gen_imp_match}' not found; run `zsc build` first.",
            )
        actual_spec = spec_file.read_text(encoding="utf-8")
        src_m = re.search(r"(?m)^\s*source\s*:\s*(.+)$", actual_spec)
        sha_m = re.search(r"(?m)^\s*sha256\s*:\s*([0-9a-fA-F]+)\s*$", actual_spec)
        expected_spec = emit_lean_spec(
            checked,
            module_name=gen_imp_match,
            source_label=src_m.group(1).strip() if src_m else None,
            source_sha256=sha_m.group(1).strip() if sha_m else None,
        )
        if _normalize_newlines(actual_spec) != _normalize_newlines(expected_spec):
            return LeanProofAudit(
                proof_path=str(proof_file),
                passed=False,
                forbidden_tokens=forbidden,
                stale_spec=True,
                kernel_verified=False,
                kernel_error=(
                    f"STALE SPECIFICATION: '{spec_file}' does not match the current .zs source. "
                    f"Run `zsc build` to regenerate."
                ),
            )
        toolchain = find_lean_toolchain()
        if toolchain is None:
            return LeanProofAudit(
                proof_path=str(proof_file),
                passed=False,
                forbidden_tokens=forbidden,
                kernel_verified=False,
                kernel_error="Lean 4 kernel (lake/lean) not found on PATH or ~/.elan/bin.",
            )
        lake_bin, lean_bin = toolchain
        authored_ns_list = tuple(
            dict.fromkeys(re.findall(r"(?m)^\s*namespace\s+([A-Za-z0-9_.]+)", clean))
        )
        from .codegen_lean import emit_lean_gate

        proof_in_proofs_dir = resolved_proof.parent.name == "proofs" and resolved_proof.stem == mod_short
        ws_dep_mods = [d for d in dep_mods if _is_workspace_import_resolvable(d, resolved_root)]
        reconf_flags = ["-R"] if ws_dep_mods else []
        imported_gate_targets = [
            f"+Gate.{im.module_name}Gate" for im in checked.imported_modules
        ]
        try:
            if proof_in_proofs_dir:
                b_proc = subprocess.run(
                    [
                        str(lake_bin),
                        "build",
                        *reconf_flags,
                        "+Zensin.Tactics",
                        "+Zensin.AxiomAudit",
                        f"+{gen_imp_match}",
                        f"+{mod_short}",
                        *imported_gate_targets,
                        *[f"+{d}" for d in ws_dep_mods if d != mod_short],
                    ],
                    cwd=str(resolved_root),
                    capture_output=True,
                    text=True,
                    encoding="utf-8",
                    errors="replace",
                    check=False,
                )
                if b_proc.returncode != 0:
                    err_out = ((b_proc.stdout or "") + "\n" + (b_proc.stderr or "")).strip()
                    unauth = _extract_unauthorized_from_error(err_out)
                    return LeanProofAudit(
                        proof_path=str(proof_file),
                        passed=False,
                        forbidden_tokens=forbidden,
                        unauthorized_axioms=unauth,
                        kernel_verified=False,
                        kernel_error=f"`lake build {mod_short}` failed:\n{err_out}",
                    )
                gate_harness = emit_lean_gate(
                    checked,
                    mod_short,
                    spec_module=gen_imp_match,
                    gate_module=f"__AuditGate_{mod_short}",
                    authored_proof_import=mod_short,
                    authored_proof_namespaces=authored_ns_list,
                    extra_proof_modules=tuple(ws_dep_mods),
                )
            else:
                b_proc = subprocess.run(
                    [
                        str(lake_bin),
                        "build",
                        *reconf_flags,
                        "+Zensin.Tactics",
                        "+Zensin.AxiomAudit",
                        f"+{gen_imp_match}",
                        *imported_gate_targets,
                        *[f"+{imp}" for imp in ws_dep_mods],
                    ],
                    cwd=str(resolved_root),
                    capture_output=True,
                    text=True,
                    encoding="utf-8",
                    errors="replace",
                    check=False,
                )
                if b_proc.returncode != 0:
                    err_out = ((b_proc.stdout or "") + "\n" + (b_proc.stderr or "")).strip()
                    return LeanProofAudit(
                        proof_path=str(proof_file),
                        passed=False,
                        forbidden_tokens=forbidden,
                        kernel_verified=False,
                        kernel_error=f"`lake build` failed:\n{err_out}",
                    )
                inline_gate = emit_lean_gate(
                    checked,
                    mod_short,
                    spec_module=gen_imp_match,
                    gate_module=f"__AuditGate_{mod_short}",
                    authored_proof_import="__InlineProof",
                    authored_proof_namespaces=authored_ns_list,
                    extra_proof_modules=tuple(ws_dep_mods),
                ).replace("import __InlineProof\n", "").replace("(some `__InlineProof)", "none")
                merged_imps: List[str] = [
                    "Std.Tactic.BVDecide",
                    "Zensin.Tactics",
                    "Zensin.AxiomAudit",
                    gen_imp_match,
                ]
                for imp in [*imports, *ws_dep_mods]:
                    if imp not in merged_imps:
                        merged_imps.append(imp)
                imp_header = "\n".join(f"import {imp}" for imp in merged_imps)
                _, raw_body = strip_lean_import_decls(raw)
                _, gate_body_no_imps = strip_lean_import_decls(inline_gate)
                gate_harness = imp_header + "\n\n" + raw_body + "\n\n" + gate_body_no_imps
            axiom_proc = subprocess.run(
                [str(lake_bin), "env", str(lean_bin), "--stdin"],
                cwd=str(resolved_root),
                input=gate_harness,
                capture_output=True,
                text=True,
                encoding="utf-8",
                errors="replace",
                check=False,
            )
        except OSError as exc:
            return LeanProofAudit(
                proof_path=str(proof_file),
                passed=False,
                forbidden_tokens=forbidden,
                kernel_verified=False,
                kernel_error=f"Failed to execute Lean 4 kernel: {exc}",
            )
        ax_out = ((axiom_proc.stdout or "") + "\n" + (axiom_proc.stderr or "")).strip()
        target_sym = f"__AuditGate_{mod_short}.verified_module"
        parsed_axs = _parse_semantic_axiom_ok(ax_out, target_sym)
        if axiom_proc.returncode != 0 or parsed_axs is None or forbidden:
            unauth = _extract_unauthorized_from_error(ax_out)
            if any(tok in ("sorry", "sorryAx") for _, tok in forbidden) and "sorryAx" not in unauth:
                unauth.append("sorryAx")
            return LeanProofAudit(
                proof_path=str(proof_file),
                passed=False,
                forbidden_tokens=forbidden,
                unauthorized_axioms=unauth,
                kernel_verified=False,
                kernel_error=f"Lean 4 kernel / AxiomAudit rejected proof suite:\n{ax_out}",
            )
        return LeanProofAudit(
            proof_path=str(proof_file),
            passed=True,
            kernel_verified=True,
            axioms_used=parsed_axs,
        )

    uses_gate_suffix = all(
        bool(re.search(rf"\b(theorem|lemma|def)\s+{re.escape(ob.id)}_gate\b", clean))
        for ob in all_obs
    ) and bool(all_obs)
    ob_suffix = "_gate" if uses_gate_suffix else "_proof"
    expected_theorems = ["verified_module"] + [f"{ob.id}{ob_suffix}" for ob in all_obs]

    missing: List[str] = []
    for thm in expected_theorems:
        if not re.search(rf"\b(theorem|lemma|def)\s+{re.escape(thm)}\b", clean):
            missing.append(thm)

    if not ns_match or not suite_match:
        return LeanProofAudit(
            proof_path=str(proof_file),
            passed=False,
            missing_theorems=missing,
            forbidden_tokens=forbidden,
            kernel_verified=False,
            kernel_error=(
                "Proof file must declare `namespace <ProofNs>` and "
                "`theorem verified_module : <SpecModule>.ProofSuite`."
            ),
        )

    proof_ns = ns_match.group(1)
    spec_ns = suite_match.group(1)
    verified_sym = f"{proof_ns}.verified_module"

    lean_root = _find_lake_workspace(proof_file)
    if lean_root is None:
        return LeanProofAudit(
            proof_path=str(proof_file),
            passed=False,
            missing_theorems=missing,
            forbidden_tokens=forbidden,
            kernel_verified=False,
            kernel_error="Could not locate Lean 4 Lake workspace (lakefile.lean).",
        )

    resolved_proof = proof_file.resolve()
    resolved_root = lean_root.resolve()
    dep_mods_full, dep_forbidden_full = collect_workspace_proof_deps(
        resolved_proof,
        resolved_root,
        skip_modules=frozenset({spec_ns}),
    )
    forbidden.extend(dep_forbidden_full)
    ws_dep_mods_full = [d for d in dep_mods_full if _is_workspace_import_resolvable(d, resolved_root)]

    # 1. Anti-Stale-Proof Gate: verify the imported `<SpecNs>.lean` file matches the live `.zs` AST!
    spec_file = _resolve_imported_spec_file(imports, spec_ns, resolved_proof.parent, resolved_root)
    if spec_file is None:
        return LeanProofAudit(
            proof_path=str(proof_file),
            passed=False,
            missing_theorems=missing,
            forbidden_tokens=forbidden,
            stale_spec=True,
            kernel_verified=False,
            kernel_error=(
                f"Proof file does not import a resolvable specification module for '{spec_ns}'."
            ),
        )

    actual_spec = spec_file.read_text(encoding="utf-8")
    src_m = re.search(r"(?m)^\s*source\s*:\s*(.+)$", actual_spec)
    sha_m = re.search(r"(?m)^\s*sha256\s*:\s*([0-9a-fA-F]+)\s*$", actual_spec)
    expected_spec = emit_lean_spec(
        checked,
        module_name=spec_ns,
        source_label=src_m.group(1).strip() if src_m else None,
        source_sha256=sha_m.group(1).strip() if sha_m else None,
    )
    if _normalize_newlines(actual_spec) != _normalize_newlines(expected_spec):
        return LeanProofAudit(
            proof_path=str(proof_file),
            passed=False,
            missing_theorems=missing,
            forbidden_tokens=forbidden,
            stale_spec=True,
            kernel_verified=False,
            kernel_error=(
                f"STALE SPECIFICATION: '{spec_file}' does not match the current .zs source. "
                f"Re-run `zsc build` or `zsc emit-lean` and re-verify proofs before compiling."
            ),
        )

    toolchain = find_lean_toolchain()
    if toolchain is None:
        return LeanProofAudit(
            proof_path=str(proof_file),
            passed=False,
            missing_theorems=missing,
            forbidden_tokens=forbidden,
            kernel_verified=False,
            kernel_error="Lean 4 kernel (lake/lean) not found on PATH or ~/.elan/bin.",
        )
    lake_bin, lean_bin = toolchain

    # 2. Build kernel verification harness:
    #    - Typechecks `verified_module : <SpecNs>.ProofSuite` and every obligation proof,
    #    - For pure modules without nominal `MemState`, ALSO cross-checks definitional equality
    #      against an inline `__ZscLiveKernelSpec` emitted directly from `checked`,
    #    - Invokes `Zensin.AxiomAudit.cliAuditTarget` to semantically verify all axioms & LRAT certs.
    check_lines: List[str] = []
    if "structure MemState" not in expected_spec:
        live_inline_spec = emit_lean_spec(checked, module_name="__ZscLiveKernelSpec")
        check_lines.append(live_inline_spec)
        for idx, ob in enumerate(all_obs):
            check_lines.append(
                f"theorem __zsc_live_ob_{idx} : __ZscLiveKernelSpec.{ob.id}_Prop := {proof_ns}.{ob.id}{ob_suffix}"
            )

    check_lines.append(f"theorem __zsc_gate_suite : {spec_ns}.ProofSuite := {verified_sym}")
    for idx, ob in enumerate(all_obs):
        check_lines.append(
            f"theorem __zsc_gate_ob_{idx} : {spec_ns}.{ob.id}_Prop := {proof_ns}.{ob.id}{ob_suffix}"
        )
    for dmod in ws_dep_mods_full:
        check_lines.append(
            "#eval show Lean.Meta.MetaM Unit from do "
            f"let _ ← Zensin.AxiomAudit.verifyModuleAxioms `{dmod} true; pure ()"
        )

    lake_mod_name: Optional[str] = None
    try:
        rel_to_root = resolved_proof.relative_to(resolved_root)
        lake_mod_name = _resolve_lake_module_name(rel_to_root)
    except ValueError:
        lake_mod_name = None

    mod_arg_full = f"(some `{lake_mod_name})" if lake_mod_name else "none"
    check_lines.append(
        f"#eval show Lean.Meta.MetaM Unit from Zensin.AxiomAudit.cliAuditGate ``{verified_sym} {mod_arg_full} true"
    )
    trailer = "\n".join(check_lines) + "\n"

    try:
        if lake_mod_name is not None:
            mod_name = lake_mod_name
            build_proc = subprocess.run(
                [
                    str(lake_bin),
                    "build",
                    "+Zensin.AxiomAudit",
                    f"+{mod_name}",
                    *[f"+{d}" for d in ws_dep_mods_full if d != mod_name],
                ],
                cwd=str(resolved_root),
                capture_output=True,
                text=True,
                encoding="utf-8",
                errors="replace",
                check=False,
            )
            if build_proc.returncode != 0:
                err_out = ((build_proc.stdout or "") + "\n" + (build_proc.stderr or "")).strip()
                return LeanProofAudit(
                    proof_path=str(proof_file),
                    passed=False,
                    missing_theorems=missing,
                    forbidden_tokens=forbidden,
                    kernel_verified=False,
                    kernel_error=f"`lake build {mod_name}` failed (exit {build_proc.returncode}):\n{err_out}",
                )

            dep_imp_lines = "".join(
                f"import {d}\n" for d in ws_dep_mods_full if d != mod_name
            )
            harness_src = f"import Zensin.AxiomAudit\nimport {mod_name}\n{dep_imp_lines}\n{trailer}"
            axiom_proc = subprocess.run(
                [str(lake_bin), "env", str(lean_bin), "--stdin"],
                cwd=str(resolved_root),
                input=harness_src,
                capture_output=True,
                text=True,
                encoding="utf-8",
                errors="replace",
                check=False,
            )
        else:
            # Always run `lake build` on `Zensin.AxiomAudit` and all workspace imports
            # so `.olean` artifacts are guaranteed fresh against `.lean` sources on disk.
            ws_imports = list(
                dict.fromkeys(
                    [
                        imp
                        for imp in [*imports, *ws_dep_mods_full]
                        if _is_workspace_import_resolvable(imp, resolved_root)
                    ]
                )
            )
            targets_to_build = ["+Zensin.AxiomAudit"] + [
                f"+{imp}" for imp in ws_imports if imp != "Zensin.AxiomAudit"
            ]
            b_proc = subprocess.run(
                [str(lake_bin), "build", *targets_to_build],
                cwd=str(resolved_root),
                capture_output=True,
                text=True,
                encoding="utf-8",
                errors="replace",
                check=False,
            )
            if b_proc.returncode != 0:
                err_out = ((b_proc.stdout or "") + "\n" + (b_proc.stderr or "")).strip()
                return LeanProofAudit(
                    proof_path=str(proof_file),
                    passed=False,
                    missing_theorems=missing,
                    forbidden_tokens=forbidden,
                    kernel_verified=False,
                    kernel_error=f"`lake build` for dependencies failed:\n{err_out}",
                )

            local_sibs = [
                imp
                for imp in imports
                if imp not in ws_imports
                and imp.split(".")[0] not in ("Std", "Init", "Lean")
                and (resolved_proof.parent / Path(*imp.split(".")).with_suffix(".lean")).is_file()
            ]
            with tempfile.TemporaryDirectory() as tmp_olean_dir:
                for sib in local_sibs:
                    sib_src = resolved_proof.parent / Path(*sib.split(".")).with_suffix(".lean")
                    sib_out = Path(tmp_olean_dir) / Path(*sib.split(".")).with_suffix(".olean")
                    sib_out.parent.mkdir(parents=True, exist_ok=True)
                    sib_proc = subprocess.run(
                        [
                            str(lake_bin),
                            "env",
                            str(lean_bin),
                            str(sib_src),
                            "-o",
                            str(sib_out),
                        ],
                        cwd=str(resolved_root),
                        capture_output=True,
                        text=True,
                        encoding="utf-8",
                        errors="replace",
                        check=False,
                    )
                    if sib_proc.returncode != 0:
                        err_out = ((sib_proc.stdout or "") + "\n" + (sib_proc.stderr or "")).strip()
                        return LeanProofAudit(
                            proof_path=str(proof_file),
                            passed=False,
                            missing_theorems=missing,
                            forbidden_tokens=forbidden,
                            kernel_verified=False,
                            kernel_error=f"Lean kernel rejected spec '{sib_src}':\n{err_out}",
                        )

                env_map = os.environ.copy()
                if local_sibs:
                    lp_proc = subprocess.run(
                        [str(lake_bin), "env"],
                        cwd=str(resolved_root),
                        capture_output=True,
                        text=True,
                        encoding="utf-8",
                        errors="replace",
                        check=False,
                    )
                    base_lp = str(resolved_root / ".lake" / "build" / "lib" / "lean")
                    for ln in (lp_proc.stdout or "").splitlines():
                        if ln.startswith("LEAN_PATH="):
                            base_lp = ln.split("=", 1)[1].strip().strip('"')
                    sep = ";" if os.name == "nt" else ":"
                    env_map["LEAN_PATH"] = f"{tmp_olean_dir}{sep}{base_lp}"
                    cmd = [str(lean_bin), "--stdin"]
                else:
                    cmd = [
                        str(lake_bin),
                        "env",
                        str(lean_bin),
                        "--stdin",
                    ]

                # Normalize header imports (`module`, `public import`, `;`-separated imports)
                # and include `Zensin.AxiomAudit` + transitive workspace dependencies.
                merged_top_imps: List[str] = ["Zensin.AxiomAudit"]
                for imp in [*imports, *ws_dep_mods_full]:
                    if imp not in merged_top_imps:
                        merged_top_imps.append(imp)
                _, stripped_raw_body = strip_lean_import_decls(raw)
                imp_hdr = "\n".join(f"import {imp}" for imp in merged_top_imps)
                harness_head = f"{imp_hdr}\n\n{stripped_raw_body}"
                harness_src = f"{harness_head}\n\n{trailer}"
                axiom_proc = subprocess.run(
                    cmd,
                    cwd=str(resolved_root),
                    input=harness_src,
                    capture_output=True,
                    text=True,
                    encoding="utf-8",
                    errors="replace",
                    env=env_map,
                    check=False,
                )
    except OSError as exc:
        return LeanProofAudit(
            proof_path=str(proof_file),
            passed=False,
            missing_theorems=missing,
            forbidden_tokens=forbidden,
            kernel_verified=False,
            kernel_error=f"Failed to execute Lean 4 kernel: {exc}",
        )

    combined_out = ((axiom_proc.stdout or "") + "\n" + (axiom_proc.stderr or "")).strip()
    if axiom_proc.returncode != 0:
        unauth = _extract_unauthorized_from_error(combined_out)
        return LeanProofAudit(
            proof_path=str(proof_file),
            passed=False,
            missing_theorems=missing,
            forbidden_tokens=forbidden,
            kernel_verified=False,
            unauthorized_axioms=unauth,
            kernel_error=f"Lean 4 kernel / AxiomAudit rejected proof suite (exit {axiom_proc.returncode}):\n{combined_out}",
        )

    axioms = _parse_semantic_axiom_ok(combined_out, verified_sym)
    if axioms is None:
        return LeanProofAudit(
            proof_path=str(proof_file),
            passed=False,
            missing_theorems=missing,
            forbidden_tokens=forbidden,
            kernel_verified=False,
            kernel_error=f"Missing `ZENSIN_AXIOM_AUDIT_OK` confirmation from Lean kernel:\n{combined_out}",
        )

    passed = (not forbidden) and (not missing)
    return LeanProofAudit(
        proof_path=str(proof_file),
        passed=passed,
        missing_theorems=missing,
        forbidden_tokens=forbidden,
        stale_spec=False,
        kernel_verified=True,
        axioms_used=axioms,
        unauthorized_axioms=[],
        kernel_error=None,
    )


def generate_audit_report(
    checked: CheckedProgram,
    module_label: str = "module.zs",
    proof_file: Optional[Path] = None,
    probe_samples: int = 256,
) -> AuditReport:
    warnings: List[str] = []
    lines: List[str] = [
        f"=== ZENSIN AUDIT SURFACE: {module_label} ===",
        "",
    ]

    mod = load_python_module(checked, "zs_audit_probe")
    rng = random.Random(0xA0D17)
    pred_pools = build_predicate_pools(checked, mod, rng)

    # 1. Predicates
    lines.append(f"[1] Specification Predicates ({len(checked.preds)})")
    if not checked.preds:
        lines.append("  (none)")
    else:
        for pname, pdecl in checked.preds.items():
            params_s = ", ".join(format_param(p) for p in pdecl.params)
            body_s = format_expr(pdecl.body)
            lines.append(f"  pred {pname}({params_s}) := {body_s}")

            py_pred = getattr(mod, pname)
            p_types = []
            can_probe = True
            for p in pdecl.params:
                if p.type_ann is None or (hasattr(p.type_ann, "name") and p.type_ann.name in ("u64", "Word")):
                    p_types.append(U64_TYPE)
                elif hasattr(p.type_ann, "name") and p.type_ann.name == "bool":
                    p_types.append(BOOL_TYPE)
                else:
                    can_probe = False
                    break
            if can_probe:
                seen_true = False
                seen_false = False
                probes = []
                if len(p_types) == 1 and p_types[0] == U64_TYPE:
                    probes.extend((w,) for w in BOUNDARY_WORDS)
                while len(probes) < probe_samples:
                    probes.append(tuple(_gen_arg(pt, rng) for pt in p_types))
                for args in probes:
                    try:
                        res = bool(py_pred(*args))
                        if res:
                            seen_true = True
                        else:
                            seen_false = True
                    except Exception:
                        pass
                if seen_true and not seen_false:
                    w = f"SPEC-GAMING WARNING: pred '{pname}' evaluated to TRUE on 100% of {len(probes)} probe inputs!"
                    warnings.append(w)
                    lines.append(f"    !! {w}")
                elif seen_false and not seen_true:
                    w = f"VACUITY WARNING: pred '{pname}' evaluated to FALSE on 100% of {len(probes)} probe inputs!"
                    warnings.append(w)
                    lines.append(f"    !! {w}")
    lines.append("")

    # 2. Hardware / Memory Boundaries
    ext_fns = [c for c in checked.fn_contracts.values() if c.is_ext]
    lines.append(
        f"[2] Trust & Hardware Boundaries ({len(ext_fns)} ext fn, {len(checked.mems)} mem regions)"
    )
    if not ext_fns and not checked.mems:
        lines.append("  (pure module — zero hardware ext hooks or global mem arrays)")
    for decl in checked.program.decls:
        if isinstance(decl, MemDecl):
            m = checked.mems[decl.name]
            lines.append(f"  mem {m.name}[{m.size}]: {format_type(decl.elem_type)}")
            if m.fields:
                fields = ", ".join(f"{i}={format_param(f)}" for i, f in enumerate(m.fields))
                lines.append(f"    {m.capacity} words, stride {len(m.fields)} ({fields})")
    for ec in ext_fns:
        ps = ", ".join(format_param(p) for p in ec.params)
        rs = format_type(ec.ret_phys_type) if ec.ret_phys_type else "()"
        lines.append(f"  ext fn {ec.name}({ps}) -> {rs}")
        if ec.preconditions:
            lines.append("    Requires from Zs : " + "; ".join(format_expr(p) for p in ec.preconditions))
        if ec.postconditions:
            lines.append("    Hardware Axiom   : " + "; ".join(format_expr(p) for p in ec.postconditions))
    lines.append("")

    # 3. Indirect Control Flow
    indirect_total = sum(len(c.indirect_calls) for c in checked.fn_contracts.values())
    lines.append(f"[3] Dynamic Dispatch / Indirect Calls ({indirect_total})")
    if indirect_total == 0:
        lines.append("  (none — 100% static call graph)")
    else:
        for c in checked.fn_contracts.values():
            for ic in c.indirect_calls:
                lines.append(f"  fn {c.name} @ line {ic.span}: {format_expr(ic)}")
    lines.append("")

    # 4. Function Contracts & Obligations
    real_fns = [c for c in checked.fn_contracts.values() if not c.is_ext]
    total_obs = sum(len(c.obligations) for c in real_fns)
    lines.append(f"[4] Function Contracts ({len(real_fns)} fn, {total_obs} proof obligations)")
    for c in real_fns:
        ps = ", ".join(format_param(p) for p in c.params)
        rs = format_type(c.ret_phys_type) if c.ret_phys_type else "()"
        lines.append(f"  fn {c.name}({ps}) -> {rs}")
        if c.preconditions:
            pre_s = "; ".join(format_expr(p) for p in c.preconditions)
            lines.append(f"    Assumes (Caller Pre) : {pre_s}")
            if any(p == BoolLit(False) for p in c.preconditions):
                w = f"VACUOUS PRECONDITION: fn '{c.name}' assumes literal 'false' on entry!"
                warnings.append(w)
                lines.append(f"    !! {w}")
            elif all(pt in (U64_TYPE, BOOL_TYPE) for pt in c.param_phys_types) and c.params:
                sat_hits = 0
                probes = []
                if len(c.param_phys_types) == 1 and c.param_phys_types[0] == U64_TYPE:
                    probes.extend((w,) for w in BOUNDARY_WORDS)
                while len(probes) < probe_samples:
                    probes.append(
                        tuple(
                            _gen_arg(pt, rng, p.type_ann, pred_pools)
                            for p, pt in zip(c.params, c.param_phys_types)
                        )
                    )
                py_fn = getattr(mod, c.name)
                ZsMustError = mod.ZsMustError
                for args in probes:
                    mod.reset_all_mem()
                    try:
                        py_fn(*args)
                        sat_hits += 1
                    except ZsMustError as exc:
                        if not str(exc).startswith(f"Precondition failed at '{c.name}'"):
                            sat_hits += 1
                    except Exception:
                        sat_hits += 1
                if sat_hits == 0:
                    w = (
                        f"VACUITY SUSPECT: fn '{c.name}' preconditions matched 0/{len(probes)} "
                        f"probe inputs — verify preconditions are not contradictory!"
                    )
                    warnings.append(w)
                    lines.append(f"    !! {w}")
        else:
            lines.append("    Assumes (Caller Pre) : (unrestricted)")

        if c.postconditions:
            post_s = "; ".join(format_expr(p) for p in c.postconditions)
            lines.append(f"    Guarantees (Post)    : {post_s}")
        else:
            lines.append("    Guarantees (Post)    : (none)")

        by_kind: Dict[str, int] = {}
        for ob in c.obligations:
            by_kind[ob.kind] = by_kind.get(ob.kind, 0) + 1
        kind_s = ", ".join(f"{k}={v}" for k, v in sorted(by_kind.items())) or "0"
        lines.append(f"    Proof Obligations    : {len(c.obligations)} ({kind_s})")

    lean_audit: Optional[LeanProofAudit] = None
    if proof_file is not None:
        lines.append("")
        lean_audit = audit_lean_proof_file(checked, proof_file)
        status = (
            "VERIFIED BY LEAN 4 KERNEL (fresh spec, exit 0, LRAT & axioms verified)"
            if lean_audit.passed
            else "FAILED LEAN 4 KERNEL PROOF GATE"
        )
        lines.append(f"[5] Companion Lean 4 Proof Gate ({lean_audit.proof_path}): {status}")
        if lean_audit.kernel_verified:
            ax_s = ", ".join(lean_audit.axioms_used) if lean_audit.axioms_used else "(none)"
            lines.append(f"  Kernel Axioms      : {ax_s}")
        for ax in lean_audit.unauthorized_axioms:
            w = f"UNAUTHORIZED KERNEL AXIOM '{ax}' in {lean_audit.proof_path}"
            warnings.append(w)
            lines.append(f"  !! {w}")
        for ln, tok in lean_audit.forbidden_tokens:
            w = f"FORBIDDEN PROOF TOKEN '{tok}' at {lean_audit.proof_path}:{ln}"
            warnings.append(w)
            lines.append(f"  !! {w}")
        for mthm in lean_audit.missing_theorems:
            w = f"MISSING OBLIGATION PROOF '{mthm}' in {lean_audit.proof_path}"
            warnings.append(w)
            lines.append(f"  !! {w}")
        if lean_audit.kernel_error:
            w = f"LEAN KERNEL ERROR: {lean_audit.kernel_error}"
            warnings.append(w)
            lines.append(f"  !! {w}")

    return AuditReport(
        warnings=warnings,
        summary_text="\n".join(lines) + "\n",
        lean_audit=lean_audit,
    )
