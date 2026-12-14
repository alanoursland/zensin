"""Audit Surface Report, Anti-Specification-Gaming Analyzer & Real Lean 4 Kernel Proof Gate.

Prints a compact, human-verifiable summary of:
1. Predicate definitions (`pred`) + automated triviality warnings (always-true / always-false).
2. External / privileged hardware boundaries (`ext fn` and `mem` regions).
3. Indirect control-flow call sites (`(@fn_ref)(...)`).
4. Function contracts (`Assumes` -> `Guarantees`) + vacuous-precondition warnings.
5. Companion Lean 4 proof-file gate verification via the REAL Lean 4 kernel (`lake build` +
   `lake env lean` + `#print axioms`), rejecting `sorryAx`, custom `axiom`s, type mismatches,
   and missing obligation proofs. Never passes on regex checks alone.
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
from typing import Dict, FrozenSet, List, Optional, Set, Tuple
from .ast_nodes import BoolLit
from .codegen_py import load_python_module
from .fuzzer import BOUNDARY_WORDS, _gen_arg, build_predicate_pools
from .printer import format_expr, format_param, format_type
from .sema import BOOL_TYPE, U64_TYPE, CheckedProgram


# Standard Lean 4 foundational axioms + `Std.Tactic.BVDecide` kernel reflection axioms.
# `sorryAx` and any user-declared `axiom` are strictly forbidden.
ALLOWED_LEAN_AXIOMS: FrozenSet[str] = frozenset(
    {
        "propext",
        "Quot.sound",
        "Classical.choice",
        "Lean.ofReduceBool",
        "Lean.trustCompiler",
    }
)

_BV_DECIDE_NATIVE_AXIOM_RE = re.compile(r"^[A-Za-z0-9_.✝]+\._native\.bv_decide\.ax_\d+_\d+✝?$")


def is_allowed_lean_axiom(ax: str) -> bool:
    """Returns True iff `ax` is a standard Lean 4 foundational axiom or a Lean 4.36+
    `Std.Tactic.BVDecide` kernel native-reduction certificate (`*._native.bv_decide.ax_*`).
    Strictly rejects `sorryAx` and any custom user axioms.
    """
    if ax == "sorryAx" or "sorry" in ax:
        return False
    return (ax in ALLOWED_LEAN_AXIOMS) or bool(_BV_DECIDE_NATIVE_AXIOM_RE.match(ax))

DEFAULT_LEAN_WORKSPACE: Path = Path(__file__).resolve().parent.parent / "lean"


@dataclass
class LeanProofAudit:
    proof_path: str
    passed: bool
    missing_theorems: List[str] = field(default_factory=list)
    forbidden_tokens: List[Tuple[int, str]] = field(default_factory=list)  # (line_no, token)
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
    if (DEFAULT_LEAN_WORKSPACE / "lakefile.lean").is_file() or (
        DEFAULT_LEAN_WORKSPACE / "lakefile.toml"
    ).is_file():
        return DEFAULT_LEAN_WORKSPACE
    return None


def strip_lean_comments(text: str) -> str:
    """Removes Lean 4 block comments `/- ... -/` (nested) and line comments `-- ...`
    while preserving line numbers so `sorry` / `axiom` line reporting stays exact.
    """
    chars = list(text)
    n = len(chars)
    i = 0
    depth = 0
    while i < n:
        if depth == 0:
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


def _parse_print_axioms(output: str, target_const: str) -> Optional[List[str]]:
    esc = re.escape(target_const)
    if re.search(rf"'{esc}'\s+does not depend on any axioms", output):
        return []
    m = re.search(rf"'{esc}'\s+depends on axioms:\s*\[([^\]]*)\]", output, flags=re.DOTALL)
    if m:
        return [tok.strip() for tok in m.group(1).split(",") if tok.strip()]
    return None


def audit_lean_proof_file(checked: CheckedProgram, proof_file: Path) -> LeanProofAudit:
    """Verifies `proof_file` through the real Lean 4 kernel (`lake build` + `lean` + `#print axioms`).
    Static source scanning is retained strictly for line-number diagnostics; a proof gate
    NEVER passes unless the Lean 4 kernel exits 0 and `#print axioms` reports zero `sorryAx`
    and zero unauthorized axioms.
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
    expected_theorems = ["verified_module"] + [f"{ob.id}_proof" for ob in all_obs]

    missing: List[str] = []
    for thm in expected_theorems:
        if not re.search(rf"\b(theorem|lemma|def)\s+{re.escape(thm)}\b", clean):
            missing.append(thm)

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

    ns_match = re.search(r"(?m)^\s*namespace\s+([A-Za-z0-9_.]+)", clean)
    suite_match = re.search(
        r"\b(?:theorem|lemma|def)\s+verified_module\s*:\s*([A-Za-z0-9_.]+)\.ProofSuite\b",
        clean,
    )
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

    # Build kernel verification harness confirming `ProofSuite`, every individual obligation,
    # and printing the exact kernel axiom footprint of `verified_module`.
    check_lines: List[str] = [
        f"def __zsc_gate_suite : {spec_ns}.ProofSuite := {verified_sym}",
    ]
    for idx, ob in enumerate(all_obs):
        check_lines.append(
            f"def __zsc_gate_ob_{idx} : {spec_ns}.{ob.id}_Prop := {proof_ns}.{ob.id}_proof"
        )
    check_lines.append(f"#print axioms {verified_sym}")
    trailer = "\n".join(check_lines) + "\n"

    resolved_proof = proof_file.resolve()
    resolved_root = lean_root.resolve()
    try:
        rel_to_root = resolved_proof.relative_to(resolved_root)
        in_workspace = True
    except ValueError:
        rel_to_root = None
        in_workspace = False

    try:
        if in_workspace and rel_to_root is not None:
            mod_name = ".".join(rel_to_root.with_suffix("").parts)
            build_proc = subprocess.run(
                [str(lake_bin), "--dir", str(resolved_root), "build", mod_name],
                capture_output=True,
                text=True,
                check=False,
            )
            if build_proc.returncode != 0:
                err_out = (build_proc.stdout + "\n" + build_proc.stderr).strip()
                return LeanProofAudit(
                    proof_path=str(proof_file),
                    passed=False,
                    missing_theorems=missing,
                    forbidden_tokens=forbidden,
                    kernel_verified=False,
                    kernel_error=f"`lake build {mod_name}` failed (exit {build_proc.returncode}):\n{err_out}",
                )

            harness_src = f"import {mod_name}\n\n{trailer}"
            axiom_proc = subprocess.run(
                [str(lake_bin), "--dir", str(resolved_root), "env", str(lean_bin), "--stdin"],
                input=harness_src,
                capture_output=True,
                text=True,
                check=False,
            )
        else:
            # Standalone or temporary proof file outside `lean_root`:
            # 1. Ensure any workspace imports (`Zensin.*`) have up-to-date `.olean` artifacts.
            imports = re.findall(r"(?m)^\s*import\s+([A-Za-z0-9_.]+)", clean)
            ws_imports = [
                imp
                for imp in imports
                if (resolved_root / Path(*imp.split(".")).with_suffix(".lean")).is_file()
            ]
            missing_oleans = [
                imp
                for imp in ws_imports
                if not (
                    resolved_root
                    / ".lake"
                    / "build"
                    / "lib"
                    / "lean"
                    / Path(*imp.split(".")).with_suffix(".olean")
                ).is_file()
            ]
            if missing_oleans:
                b_proc = subprocess.run(
                    [str(lake_bin), "--dir", str(resolved_root), "build", *missing_oleans],
                    capture_output=True,
                    text=True,
                    check=False,
                )
                if b_proc.returncode != 0:
                    err_out = (b_proc.stdout + "\n" + b_proc.stderr).strip()
                    return LeanProofAudit(
                        proof_path=str(proof_file),
                        passed=False,
                        missing_theorems=missing,
                        forbidden_tokens=forbidden,
                        kernel_verified=False,
                        kernel_error=f"`lake build` for dependencies failed:\n{err_out}",
                    )

            # 2. If `proof_file` imports a sibling local `.lean` spec in `proof_file.parent`,
            #    compile that sibling spec into a temp `LEAN_PATH` directory first.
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
                            "--dir",
                            str(resolved_root),
                            "env",
                            str(lean_bin),
                            str(sib_src),
                            "-o",
                            str(sib_out),
                        ],
                        capture_output=True,
                        text=True,
                        check=False,
                    )
                    if sib_proc.returncode != 0:
                        err_out = (sib_proc.stdout + "\n" + sib_proc.stderr).strip()
                        return LeanProofAudit(
                            proof_path=str(proof_file),
                            passed=False,
                            missing_theorems=missing,
                            forbidden_tokens=forbidden,
                            kernel_verified=False,
                            kernel_error=f"Lean kernel rejected spec '{sib_src}':\n{err_out}",
                        )

                # Query `lake env` LEAN_PATH if we compiled local sibling `.olean`s
                env_map = os.environ.copy()
                if local_sibs:
                    lp_proc = subprocess.run(
                        [str(lake_bin), "--dir", str(resolved_root), "env"],
                        capture_output=True,
                        text=True,
                        check=False,
                    )
                    base_lp = str(resolved_root / ".lake" / "build" / "lib" / "lean")
                    for ln in lp_proc.stdout.splitlines():
                        if ln.startswith("LEAN_PATH="):
                            base_lp = ln.split("=", 1)[1].strip().strip('"')
                    sep = ";" if os.name == "nt" else ":"
                    env_map["LEAN_PATH"] = f"{tmp_olean_dir}{sep}{base_lp}"
                    cmd = [str(lean_bin), "--stdin"]
                else:
                    cmd = [
                        str(lake_bin),
                        "--dir",
                        str(resolved_root),
                        "env",
                        str(lean_bin),
                        "--stdin",
                    ]

                harness_src = f"{raw}\n\n{trailer}"
                axiom_proc = subprocess.run(
                    cmd,
                    input=harness_src,
                    capture_output=True,
                    text=True,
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

    combined_out = (axiom_proc.stdout + "\n" + axiom_proc.stderr).strip()
    if axiom_proc.returncode != 0:
        # Even if compilation failed, check if `sorryAx` or errors were reported
        axioms_on_err = _parse_print_axioms(combined_out, verified_sym) or []
        unauth_on_err = [a for a in axioms_on_err if not is_allowed_lean_axiom(a)]
        return LeanProofAudit(
            proof_path=str(proof_file),
            passed=False,
            missing_theorems=missing,
            forbidden_tokens=forbidden,
            kernel_verified=False,
            axioms_used=axioms_on_err,
            unauthorized_axioms=unauth_on_err,
            kernel_error=f"Lean 4 kernel rejected proof suite (exit {axiom_proc.returncode}):\n{combined_out}",
        )

    axioms = _parse_print_axioms(combined_out, verified_sym)
    if axioms is None:
        return LeanProofAudit(
            proof_path=str(proof_file),
            passed=False,
            missing_theorems=missing,
            forbidden_tokens=forbidden,
            kernel_verified=False,
            kernel_error=f"Missing `#print axioms {verified_sym}` output from Lean kernel:\n{combined_out}",
        )

    unauthorized = [a for a in axioms if not is_allowed_lean_axiom(a)]
    passed = (not forbidden) and (not missing) and (not unauthorized)
    return LeanProofAudit(
        proof_path=str(proof_file),
        passed=passed,
        missing_theorems=missing,
        forbidden_tokens=forbidden,
        kernel_verified=True,
        axioms_used=axioms,
        unauthorized_axioms=unauthorized,
        kernel_error=(
            f"Unauthorized axioms in `{verified_sym}`: {', '.join(unauthorized)}"
            if unauthorized
            else None
        ),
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
    for m in checked.mems.values():
        lines.append(f"  mem {m.name}[{m.size}]: {format_type(m.elem_type)}")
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
            "VERIFIED BY LEAN 4 KERNEL (exit 0, #print axioms clean)"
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
