"""Audit Surface Report & Anti-Specification-Gaming Analyzer for Zs-0.

Prints a compact, human-verifiable summary of:
1. Predicate definitions (`pred`) + automated triviality warnings (always-true / always-false).
2. External / privileged hardware boundaries (`ext fn` and `mem` regions).
3. Indirect control-flow call sites (`(@fn_ref)(...)`).
4. Function contracts (`Assumes` -> `Guarantees`) + vacuous-precondition warnings.
5. Companion Lean 4 proof-file gate verification (rejecting `sorry`, `admit`, `axiom`,
   and missing obligation proofs).
"""

from __future__ import annotations
from dataclasses import dataclass, field
from pathlib import Path
import random
import re
from typing import Dict, List, Optional, Set, Tuple
from .ast_nodes import BoolLit
from .codegen_py import load_python_module
from .fuzzer import BOUNDARY_WORDS, _gen_arg, build_predicate_pools
from .printer import format_expr, format_param, format_type
from .sema import BOOL_TYPE, U64_TYPE, CheckedProgram


@dataclass
class LeanProofAudit:
    proof_path: str
    passed: bool
    missing_theorems: List[str] = field(default_factory=list)
    forbidden_tokens: List[Tuple[int, str]] = field(default_factory=list)  # (line_no, token)


@dataclass
class AuditReport:
    warnings: List[str]
    summary_text: str
    lean_audit: Optional[LeanProofAudit] = None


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


def audit_lean_proof_file(checked: CheckedProgram, proof_file: Path) -> LeanProofAudit:
    raw = proof_file.read_text(encoding="utf-8")
    clean = strip_lean_comments(raw)

    forbidden: List[Tuple[int, str]] = []
    for line_no, line in enumerate(clean.splitlines(), start=1):
        for bad in ("sorry", "admit", "axiom"):
            if re.search(rf"\b{bad}\b", line):
                forbidden.append((line_no, bad))

    expected_theorems = ["verified_module"]
    for c in checked.fn_contracts.values():
        for ob in c.obligations:
            expected_theorems.append(f"{ob.id}_proof")

    missing: List[str] = []
    for thm in expected_theorems:
        if not re.search(rf"\b(theorem|lemma|def)\s+{re.escape(thm)}\b", clean):
            missing.append(thm)

    passed = (not forbidden) and (not missing)
    return LeanProofAudit(
        proof_path=str(proof_file),
        passed=passed,
        missing_theorems=missing,
        forbidden_tokens=forbidden,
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

            # Probe predicate for triviality (always True or always False -> spec gaming risk!)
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
                # Probe precondition satisfiability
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
                # Evaluate preconditions directly via a small wrapper check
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
        status = "VERIFIED GATE CLEAN (no sorry/axiom)" if lean_audit.passed else "FAILED PROOF GATE"
        lines.append(f"[5] Companion Lean 4 Proof Gate ({lean_audit.proof_path}): {status}")
        for ln, tok in lean_audit.forbidden_tokens:
            w = f"FORBIDDEN PROOF TOKEN '{tok}' at {lean_audit.proof_path}:{ln}"
            warnings.append(w)
            lines.append(f"  !! {w}")
        for mthm in lean_audit.missing_theorems:
            w = f"MISSING OBLIGATION PROOF '{mthm}' in {lean_audit.proof_path}"
            warnings.append(w)
            lines.append(f"  !! {w}")

    return AuditReport(
        warnings=warnings,
        summary_text="\n".join(lines) + "\n",
        lean_audit=lean_audit,
    )
