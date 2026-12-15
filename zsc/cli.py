"""Command-line interface for the Zs-0 proving compiler prototype (`py -m zsc`)."""

from __future__ import annotations
import argparse
from pathlib import Path
import re
import sys
from typing import List, Optional
from .audit import generate_audit_report
from .codegen_c import emit_c
from .codegen_lean import emit_lean_proof_template, emit_lean_spec, sync_lean_proof_file
from .codegen_py import emit_python
from .codegen_rust import emit_rust
from .fuzzer import fuzz_program
from .grow import GrowError, grow_source
from .lexer import LexError
from .parser import ParseError, parse
from .printer import format_source_preserving_comments, print_program
from .sema import SemanticError, analyze
from .verify_lite import verify_lite


def _safe_write(stream, text: str) -> None:
    try:
        stream.write(text)
    except UnicodeEncodeError:
        enc = getattr(stream, "encoding", None) or "utf-8"
        stream.write(text.encode(enc, errors="replace").decode(enc, errors="replace"))


def _to_lean_module_name(stem: str) -> str:
    parts = re.split(r"[^a-zA-Z0-9]+", stem)
    camel = "".join(p[:1].upper() + p[1:] for p in parts if p)
    if not camel or camel[0].isdigit():
        camel = "Zs" + camel
    return camel


def main(argv: Optional[List[str]] = None) -> int:
    ap = argparse.ArgumentParser(
        prog="zsc",
        description="Zensin-0 (Zs-0) experimental proving compiler & verification suite",
    )
    sub = ap.add_subparsers(dest="cmd", required=True)

    p_build = sub.add_parser(
        "build",
        help="Verify .zs modules via Lean 4 Gate (`build/lean/`) and emit #line-mapped C11/Rust/Python/Audit into `build/`",
    )
    p_build.add_argument(
        "sources",
        nargs="*",
        type=Path,
        help="Optional .zs files or directories (defaults to project src/ or examples/)",
    )
    p_build.add_argument(
        "--targets",
        type=str,
        default="c,rs,py,audit",
        help="Comma-separated outputs to emit into build/ (c,rs,py,audit)",
    )
    p_build.add_argument(
        "--no-line-directives",
        action="store_true",
        help="Omit `#line` source-span directives from generated build/c/*.c",
    )
    p_build.add_argument(
        "--ffi-c",
        action="store_true",
        help="Export Rust functions and mem arrays with #[no_mangle] extern \"C\" ABI",
    )
    p_build.add_argument(
        "--force",
        action="store_true",
        help="Ignore build/manifest.json cache and force full Lean 4 kernel rebuild",
    )

    p_check = sub.add_parser("check", help="Parse, typecheck, check definite assignment, and extract obligations")
    p_check.add_argument("source", type=Path)

    p_print = sub.add_parser("print", help="Format .zs source canonically while preserving comments")
    p_print.add_argument("source", type=Path)
    p_print.add_argument("--strip-comments", action="store_true", help="Emit pure AST without comments")

    p_grow = sub.add_parser("grow", help="Expand higher-level .zsg (bitfield / table) source into pure Zs-0")
    p_grow.add_argument("source", type=Path)
    p_grow.add_argument("-o", "--output", type=Path, default=None)

    p_audit = sub.add_parser("audit", help="Print the 30-second human Audit Surface & spec-gaming report")
    p_audit.add_argument("source", type=Path)
    p_audit.add_argument("--proofs", type=Path, default=None, help="Optional companion Proofs.lean file to gate-check")

    p_fuzz = sub.add_parser("fuzz", help="Run high-speed counterexample property fuzzing on the Python target")
    p_fuzz.add_argument("source", type=Path)
    p_fuzz.add_argument("--trials", type=int, default=1000)
    p_fuzz.add_argument("--fn", type=str, default=None)

    p_vl = sub.add_parser("verify-lite", help="Run built-in algebraic, interval & finite-domain obligation verifier")
    p_vl.add_argument("source", type=Path)
    p_vl.add_argument("--verbose", action="store_true", help="Print verdict for every individual obligation")

    p_py = sub.add_parser("emit-py", help="Emit deterministic 64-bit Python simulation module")
    p_py.add_argument("source", type=Path)
    p_py.add_argument("-o", "--output", type=Path, default=None)

    p_c = sub.add_parser("emit-c", help="Emit UB-free freestanding C11 source (requires proof gate unless --unverified)")
    p_c.add_argument("source", type=Path)
    p_c.add_argument("-o", "--output", type=Path, default=None)
    p_c.add_argument("--proofs", type=Path, default=None, help="Companion Proofs.lean file to unlock C codegen")
    p_c.add_argument("--auto-gate", action="store_true", help="Unlock C11 via `zsc build` Lean 4 Gate (`build/lean/Gate/*Gate.lean`)")
    p_c.add_argument("--line-directives", action="store_true", help="Include `#line` source-span directives")
    p_c.add_argument("--unverified", action="store_true", help="Dev-only: emit C without requiring a companion Lean proof gate")

    p_rs = sub.add_parser("emit-rs", help="Emit verified-style #![no_std] Rust source (requires proof gate unless --unverified)")
    p_rs.add_argument("source", type=Path)
    p_rs.add_argument("-o", "--output", type=Path, default=None)
    p_rs.add_argument("--proofs", type=Path, default=None, help="Companion Proofs.lean file to unlock Rust codegen")
    p_rs.add_argument("--auto-gate", action="store_true", help="Unlock Rust via `zsc build` Lean 4 Gate (`build/lean/Gate/*Gate.lean`)")
    p_rs.add_argument("--unverified", action="store_true", help="Dev-only: emit Rust without requiring a companion Lean proof gate")
    p_rs.add_argument("--ffi-c", action="store_true", help="Export functions and mem arrays with #[no_mangle] extern \"C\" ABI")

    p_lean = sub.add_parser("emit-lean", help="Emit Lean 4 formal model & obligation suite (+ template Proofs.lean)")
    p_lean.add_argument("source", type=Path)
    p_lean.add_argument("--module", type=str, default=None)
    p_lean.add_argument("--out-dir", type=Path, default=None)
    p_lean.add_argument("--import-prefix", type=str, default="", help="Module prefix for import in Proofs.lean (e.g. 'Zensin.Generated.')")
    p_lean.add_argument("--init-proofs", action="store_true", help="Also write <Module>Proofs.lean template if missing")
    p_lean.add_argument("--overwrite-proofs", action="store_true", help="Overwrite <Module>Proofs.lean template")
    p_lean.add_argument("--sync-proofs", action="store_true", help="Non-destructively sync <Module>Proofs.lean stubs while preserving custom proofs")

    p_lsp = sub.add_parser("lsp", help="Start the Zensin JSON-RPC 2.0 Language Server over stdio")
    p_lsp.add_argument("--stdio", action="store_true", help="Communicate via Content-Length framed stdin/stdout (default)")

    args = ap.parse_args(argv)

    if args.cmd == "lsp":
        from .lsp import run_stdio_server

        return run_stdio_server()

    if args.cmd == "build":
        from .builder import QuarantineError, build_project, expand_source_inputs

        sources = expand_source_inputs(args.sources, Path.cwd())
        if not sources:
            print("zsc build: no .zs source files found.", file=sys.stderr)
            return 1
        targets = tuple(t.strip() for t in args.targets.split(",") if t.strip())
        try:
            summary = build_project(
                sources,
                targets=targets,
                line_directives=not args.no_line_directives,
                ffi_c_rust=args.ffi_c,
                force=args.force,
            )
        except (ValueError, QuarantineError) as err:
            print(f"zsc build error: {err}", file=sys.stderr)
            return 1

        failed = 0
        for r in summary.results:
            rel_s = r.source_path.name
            if r.verified:
                mode = "cached" if r.cache_hit else "Lean 4 kernel verified"
                print(
                    f"[VERIFIED] {rel_s} -> {r.gate_module} "
                    f"({r.obligations_total} obligations, {len(r.authored_theorems)} authored theorems, {mode})"
                )
            else:
                failed += 1
                _safe_write(
                    sys.stderr,
                    f"[QUARANTINED] {rel_s} -> {r.gate_module} FAILED:\n{r.error_message}\n",
                )
        return 1 if failed > 0 else 0

    try:
        src_text = args.source.read_text(encoding="utf-8")
        if args.cmd == "grow":
            grown = grow_source(src_text)
            if args.output:
                args.output.parent.mkdir(parents=True, exist_ok=True)
                args.output.write_text(grown, encoding="utf-8")
                print(f"Grew {args.source} -> {args.output}")
            else:
                sys.stdout.write(grown)
            return 0

        prog = parse(src_text)
        if args.cmd == "print":
            if args.strip_comments:
                sys.stdout.write(print_program(prog))
            else:
                sys.stdout.write(format_source_preserving_comments(src_text))
            return 0

        checked = analyze(prog, source_path=args.source.resolve())

        if args.cmd == "check":
            total_obs = sum(len(c.obligations) for c in checked.fn_contracts.values())
            print(
                f"OK: {args.source} ({len(checked.preds)} predicates, "
                f"{len(checked.fn_contracts)} functions, {total_obs} proof obligations)"
            )
            return 0

        if args.cmd == "audit":
            rep = generate_audit_report(checked, str(args.source), proof_file=args.proofs)
            _safe_write(sys.stdout, rep.summary_text)
            if rep.lean_audit is not None and not rep.lean_audit.passed:
                return 1
            return 0

        if args.cmd == "verify-lite":
            summary = verify_lite(checked)
            total = len(summary.verdicts)
            print(
                f"VERIFY-LITE: {args.source} ({total} obligations: "
                f"{summary.proven_algebraic} algebraic, "
                f"{summary.proven_finite} exhaustive-finite, "
                f"{summary.deferred_to_lean} deferred-to-Lean, "
                f"{summary.falsified} falsified)"
            )
            for v in summary.verdicts:
                if args.verbose or v.status == "FALSIFIED":
                    cx_s = ""
                    if v.counterexample:
                        kv = ", ".join(
                            f"{k}={hex(val) if isinstance(val, int) and val >= 16 else val}"
                            for k, val in v.counterexample.items()
                        )
                        cx_s = f" | counterexample: {{{kv}}}"
                    print(
                        f"  [{v.status}] {v.obligation.id} ({v.obligation.kind} @ {v.obligation.span}): "
                        f"{v.reason}{cx_s}"
                    )
            return 1 if summary.falsified > 0 else 0

        if args.cmd == "fuzz":
            reports = fuzz_program(checked, trials_per_fn=args.trials, target_fn=args.fn)
            failed = False
            for r in reports:
                if r.skipped:
                    print(f"[SKIP] {r.fn_name}: {r.skip_reason}")
                    continue
                if r.counterexamples:
                    failed = True
                    cx = r.counterexamples[0]
                    fmt_args = ", ".join(hex(a) if isinstance(a, int) and a >= 16 else repr(a) for a in cx.args)
                    print(
                        f"[FAIL] {r.fn_name}({fmt_args}) -> {cx.failure_kind}: {cx.message}"
                    )
                else:
                    print(
                        f"[PASS] {r.fn_name}: {r.valid_inputs_tested} valid inputs passed "
                        f"({r.precondition_rejected} filtered by preconditions)"
                    )
            return 1 if failed else 0

        if args.cmd == "emit-py":
            code = emit_python(checked)
            if args.output:
                args.output.parent.mkdir(parents=True, exist_ok=True)
                args.output.write_text(code, encoding="utf-8")
            else:
                sys.stdout.write(code)
            return 0

        if args.cmd in ("emit-c", "emit-rs"):
            total_obs = sum(len(c.obligations) for c in checked.fn_contracts.values())
            lean_verified_c_text: Optional[str] = None
            if not args.unverified:
                if getattr(args, "auto_gate", False) or (total_obs == 0 and args.proofs is None):
                    from .builder import QuarantineError, build_single_module

                    try:
                        bres = build_single_module(
                            args.source,
                            targets=("c",) if args.cmd == "emit-c" else ("rs",),
                            line_directives=getattr(args, "line_directives", False),
                            ffi_c_rust=getattr(args, "ffi_c", False),
                        )
                    except (ValueError, QuarantineError) as qerr:
                        _safe_write(sys.stderr, f"zsc build error: {qerr}\n")
                        return 2
                    if not bres.verified:
                        _safe_write(sys.stderr, (bres.error_message or "Lean 4 Gate failed.") + "\n")
                        return 2
                    if args.cmd == "emit-c":
                        c_target = bres.emitted_targets.get("c")
                        if c_target is None or not c_target.is_file():
                            _safe_write(
                                sys.stderr,
                                "VERIFIED C11 EMISSION BLOCKED: Lean 4 `zensin` compiler did not produce verified C11 artifact.\n",
                            )
                            return 2
                        lean_verified_c_text = c_target.read_text(encoding="utf-8")
                else:
                    if args.proofs is None:
                        print(
                            f"COMPILATION GATE LOCKED: {args.source} has {total_obs} proof obligation(s). "
                            f"Run `zsc build {args.source}` or supply '--proofs <Proofs.lean>' "
                            f"(or '--unverified' for dev-only inspection).",
                            file=sys.stderr,
                        )
                        return 2
                    rep = generate_audit_report(checked, str(args.source), proof_file=args.proofs)
                    if rep.lean_audit is None or not rep.lean_audit.passed or not rep.lean_audit.kernel_verified:
                        _safe_write(sys.stderr, rep.summary_text)
                        return 2
                    if args.cmd == "emit-c":
                        from .builder import emit_c_via_lean_checked

                        lean_verified_c_text, lean_c_err = emit_c_via_lean_checked(
                            src_text,
                            line_directives=getattr(args, "line_directives", False),
                            source_label=args.source.as_posix(),
                            workspace_hint=args.source.resolve().parent,
                        )
                        if lean_verified_c_text is None:
                            _safe_write(
                                sys.stderr,
                                "VERIFIED C11 EMISSION BLOCKED: Lean 4 `zensin` compiler failed to emit verified C11 "
                                "(refusing unverified Python emitter fallback).\n"
                                + (f"{lean_c_err}\n" if lean_c_err else ""),
                            )
                            return 2
            if args.cmd == "emit-c":
                if not args.unverified:
                    assert lean_verified_c_text is not None
                    code = lean_verified_c_text
                else:
                    code = emit_c(
                        checked,
                        line_directives=getattr(args, "line_directives", False),
                        source_label=args.source.as_posix(),
                    )
            else:
                code = emit_rust(checked, extern_c_abi=getattr(args, "ffi_c", False))
            if args.output:
                args.output.parent.mkdir(parents=True, exist_ok=True)
                args.output.write_text(code, encoding="utf-8")
            else:
                sys.stdout.write(code)
            return 0

        if args.cmd == "emit-lean":
            mod_name = args.module or _to_lean_module_name(args.source.stem)
            spec_code = emit_lean_spec(checked, mod_name)
            if args.out_dir:
                args.out_dir.mkdir(parents=True, exist_ok=True)
                spec_path = args.out_dir / f"{mod_name}.lean"
                spec_path.write_text(spec_code, encoding="utf-8")
                print(f"Wrote {spec_path}")
                if args.sync_proofs:
                    proof_path = args.out_dir / f"{mod_name}Proofs.lean"
                    existing_txt = (
                        proof_path.read_text(encoding="utf-8") if proof_path.exists() else None
                    )
                    synced_txt, added_ids, pruned_ids = sync_lean_proof_file(
                        checked, existing_txt, mod_name, args.import_prefix
                    )
                    proof_path.write_text(synced_txt, encoding="utf-8")
                    print(
                        f"Synced {proof_path} (+{len(added_ids)} new, -{len(pruned_ids)} obsolete)"
                    )
                elif args.init_proofs or args.overwrite_proofs:
                    proof_path = args.out_dir / f"{mod_name}Proofs.lean"
                    if args.overwrite_proofs or not proof_path.exists():
                        proof_path.write_text(
                            emit_lean_proof_template(checked, mod_name, args.import_prefix),
                            encoding="utf-8",
                        )
                        print(f"Wrote {proof_path}")
            else:
                _safe_write(sys.stdout, spec_code)
            return 0

    except (LexError, ParseError, SemanticError, GrowError) as err:
        print(str(err), file=sys.stderr)
        return 1

    return 0
