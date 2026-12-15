"""Dependency-Free JSON-RPC 2.0 `stdio` Language Server for Zensin (`py -m zsc lsp --stdio`).

Implements the Two-Speed Proving Loop architecture (`notes/vscode-extension-plan.md`):
- Speed 1 (<30 ms): Lex/LL(1)/sema diagnostics, obligation-aware Markdown hovers,
  goto-definition, find-references, structured outline, canonical formatting (`printer.py`),
  and LSP 3.17 semantic tokens powered directly by the Lean-4-verified `lsp_tokens.zs` engine.
- Speed 2 (On Save / Background): Sub-50ms counterexample falsification pre-check followed by
  the authoritative Lean 4 kernel gate (`audit_lean_proof_file` -> live spec freshness +
  `lake build` + `Zensin.AxiomAudit` semantic LRAT verification), CodeLens status, Quick-Fix
  non-destructive `--sync-proofs`, bidirectional `Alt+P` `.zs` <-> `*Proofs.lean` jumping,
  `zensin-c://` virtual C11 preview, and structured `zensin/auditSurface` TreeView data.
"""

from __future__ import annotations
from dataclasses import dataclass, field
import json
import os
from pathlib import Path
import re
import sys
import threading
from typing import Any, BinaryIO, Callable, Dict, List, Optional, Tuple
from urllib.parse import unquote, urlsplit

from .ast_nodes import (
    AssignStmt,
    ConstDecl,
    ExtFnDecl,
    FnDecl,
    IfStmt,
    LetStmt,
    MemDecl,
    PredDecl,
    Program,
    Span,
    Stmt,
    StructDecl,
    WhileStmt,
)
from .audit import AuditReport, LeanProofAudit, generate_audit_report
from .builder import (
    ProjectLayout,
    QuarantineError,
    _canonical_source_id,
    _rel_posix,
    _write_if_changed,
    build_single_module,
    compute_compiler_hash,
    compute_transitive_module_proof_closure,
    compute_transitive_proof_closure,
    compute_transitive_zs_closure,
    ensure_lake_workspace,
    load_manifest,
    quarantine_if_dirty,
    resolve_project_layout,
    sha256_file,
    sha256_text,
    verify_in_memory_module,
)
from .codegen_c import emit_c
from .codegen_lean import (
    emit_lean_gate,
    emit_lean_spec,
    upsert_authored_obligation_override,
)
from .codegen_py import load_python_module
from .grow import GrowError, grow_source
from .lexer import LexError, Token, tokenize
from .parser import ParseError, parse
from .printer import (
    format_expr,
    format_param,
    format_source_preserving_comments,
    format_type,
)
from .sema import (
    CheckedProgram,
    FnContract,
    ProofObligation,
    SemanticError,
    analyze,
    resolve_zs_import_path,
)
from .verify_lite import VerifyLiteSummary, verify_lite


ROOT_DIR: Path = Path(__file__).resolve().parent.parent


def _resolve_lsp_tokens_zs() -> Path:
    for candidate in (
        ROOT_DIR / "editors" / "vscode-zensin" / "lsp_tokens.zs",
        ROOT_DIR / "lsp_tokens.zs",
        ROOT_DIR.parent / "lsp_tokens.zs",
    ):
        if candidate.is_file():
            return candidate
    return ROOT_DIR / "editors" / "vscode-zensin" / "lsp_tokens.zs"


LSP_TOKENS_ZS_PATH: Path = _resolve_lsp_tokens_zs()

# Must match `ST_*` and `MOD_*` constants in `editors/vscode-zensin/lsp_tokens.zs` 1-to-1!
SEMANTIC_TOKEN_TYPES: List[str] = [
    "keyword",   # 0: ST_KEYWORD
    "macro",     # 1: ST_MACRO (must, where, invariant, pred)
    "modifier",  # 2: ST_MODIFIER (ext, mem)
    "type",      # 3: ST_TYPE (u64, bool, UpperCamel predicates)
    "function",  # 4: ST_FUNCTION
    "variable",  # 5: ST_VARIABLE
    "number",    # 6: ST_NUMBER
    "operator",  # 7: ST_OPERATOR (#, @, ->, ==, ...)
    "comment",   # 8: ST_COMMENT
]

SEMANTIC_TOKEN_MODIFIERS: List[str] = [
    "declaration",       # bit 0 (1): MOD_DECLARATION
    "readonly",          # bit 1 (2): MOD_READONLY
    "referenceSigil",    # bit 2 (4): MOD_REFERENCE_SIGIL (# and @)
    "contractGate",      # bit 3 (8): MOD_CONTRACT_GATE (must, where, invariant, pred)
    "externalBoundary",  # bit 4 (16): MOD_EXT_BOUNDARY (ext, mem)
]


def uri_to_path(uri: str) -> Optional[Path]:
    if not uri.startswith("file://"):
        return None
    parsed = urlsplit(uri)
    if parsed.scheme != "file":
        return None
    raw_path = unquote(parsed.path)
    if parsed.netloc and parsed.netloc.lower() != "localhost":
        raw_path = f"//{unquote(parsed.netloc)}{raw_path}"
    elif os.name == "nt" and re.match(r"^/[A-Za-z]:", raw_path):
        raw_path = raw_path[1:]
    return Path(raw_path)


def path_to_uri(path: Path) -> str:
    """Converts `path` to an RFC 8089 percent-encoded `file://` URI (escaping `#`, `?`, `%`, spaces)."""
    return path.resolve().as_uri()


def _to_lean_module_name(stem: str) -> str:
    parts = re.split(r"[^a-zA-Z0-9]+", stem)
    camel = "".join(p[:1].upper() + p[1:] for p in parts if p)
    if not camel or camel[0].isdigit():
        camel = "Zs" + camel
    return camel


def _camel_to_snake(name: str) -> str:
    s1 = re.sub(r"(.)([A-Z][a-z]+)", r"\1_\2", name)
    return re.sub(r"([a-z0-9])([A-Z])", r"\1_\2", s1).lower()


class VerifiedZensinSemanticTokenizer:
    """Wraps the Lean-4-verified `editors/vscode-zensin/lsp_tokens.zs` module."""

    def __init__(self) -> None:
        self._lock = threading.Lock()
        self._mod: Optional[Any] = None

    def _ensure_loaded(self) -> Any:
        if self._mod is None:
            src = LSP_TOKENS_ZS_PATH.read_text(encoding="utf-8")
            checked = analyze(parse(src))
            self._mod = load_python_module(checked, "zs_verified_lsp_tokens")
        return self._mod

    def tokenize_delta(self, text: str, checked: Optional[CheckedProgram] = None) -> List[int]:
        raw_bytes = text.encode("utf-8", errors="replace")
        with self._lock:
            mod = self._ensure_loaded()
            cap = int(mod.LSP_SRC_CAP)
            n = min(len(raw_bytes), cap)
            mod.reset_all_mem()
            src_arr = mod.lsp_src
            for idx in range(n):
                src_arr[idx] = raw_bytes[idx]
            data_words = int(mod.scan_semantic_tokens(n))
            data = [int(mod.lsp_data[k]) for k in range(data_words)]

        # Optional semantic overlay from `CheckedProgram`: highlight `ext fn` call sites
        # and global `mem` array usages with `MOD_EXT_BOUNDARY` (16).
        if checked is not None and data:
            ext_names = {c.name for c in checked.fn_contracts.values() if c.is_ext}
            mem_names = set(checked.mems.keys())
            if ext_names or mem_names:
                lines = text.splitlines()
                cur_line = 0
                cur_col = 0
                for off in range(0, len(data), 5):
                    d_line, d_col, length, _ttype, tmods = data[off : off + 5]
                    if d_line > 0:
                        cur_line += d_line
                        cur_col = d_col
                    else:
                        cur_col += d_col
                    if 0 <= cur_line < len(lines):
                        ident = lines[cur_line][cur_col : cur_col + length]
                        if ident in ext_names or ident in mem_names:
                            data[off + 4] = tmods | 16
        return data


@dataclass
class DocumentState:
    uri: str
    text: str
    version: int = 0
    tokens: List[Token] = field(default_factory=list)
    program: Optional[Program] = None
    checked: Optional[CheckedProgram] = None
    syntax_diagnostics: List[Dict[str, Any]] = field(default_factory=list)
    verification_diagnostics: List[Dict[str, Any]] = field(default_factory=list)
    verify_lite_summary: Optional[VerifyLiteSummary] = None
    lean_audit: Optional[LeanProofAudit] = None
    audit_report: Optional[AuditReport] = None
    verify_generation: int = 0
    verified_source_sha256: Optional[str] = None
    verified_proof_sha256: Optional[str] = None
    verified_in_memory: bool = False


class ZensinLanguageServer:
    def __init__(
        self,
        send_notification: Optional[Callable[[str, Dict[str, Any]], None]] = None,
        background_lean: bool = True,
    ) -> None:
        self._send_notification = send_notification or (lambda _m, _p: None)
        self._background_lean = background_lean
        self._docs: Dict[str, DocumentState] = {}
        self._lock = threading.RLock()
        self._tokenizer = VerifiedZensinSemanticTokenizer()
        self.workspace_root: Path = ROOT_DIR
        self.lean_workspace_override: str = ""
        self.verify_on_save_mode: str = "lean-kernel"

    # -----------------------------------------------------------------------
    # JSON-RPC 2.0 Dispatch
    # -----------------------------------------------------------------------

    def handle_message(self, msg: Dict[str, Any]) -> Optional[Dict[str, Any]]:
        method = msg.get("method")
        msg_id = msg.get("id")
        params = msg.get("params") or {}

        if method == "initialize":
            root_uri = params.get("rootUri")
            if isinstance(root_uri, str):
                p = uri_to_path(root_uri)
                if p is not None and p.exists():
                    self.workspace_root = p
            init_opts = params.get("initializationOptions") or {}
            if isinstance(init_opts.get("leanWorkspacePath"), str):
                self.lean_workspace_override = init_opts["leanWorkspacePath"]
            if isinstance(init_opts.get("verifyOnSave"), str):
                self.verify_on_save_mode = init_opts["verifyOnSave"]
            return self._ok(
                msg_id,
                {
                    "capabilities": {
                        "textDocumentSync": {
                            "openClose": True,
                            "change": 1,  # Full document sync (<30ms onsystems files)
                            "save": {"includeText": True},
                        },
                        "hoverProvider": True,
                        "definitionProvider": True,
                        "referencesProvider": True,
                        "documentSymbolProvider": True,
                        "documentFormattingProvider": True,
                        "codeLensProvider": {"resolveProvider": False},
                        "codeActionProvider": {"codeActionKinds": ["quickfix"]},
                        "semanticTokensProvider": {
                            "legend": {
                                "tokenTypes": SEMANTIC_TOKEN_TYPES,
                                "tokenModifiers": SEMANTIC_TOKEN_MODIFIERS,
                            },
                            "full": True,
                        },
                    },
                    "serverInfo": {"name": "zsc-lsp", "version": "0.1.0"},
                },
            )

        if method == "initialized":
            return None

        if method == "shutdown":
            return self._ok(msg_id, None)

        if method == "exit":
            return None

        if method == "workspace/didChangeConfiguration":
            settings = (params.get("settings") or {}).get("zensin") or {}
            if isinstance(settings.get("verifyOnSave"), str):
                self.verify_on_save_mode = settings["verifyOnSave"]
            if isinstance(settings.get("lean", {}).get("workspacePath"), str):
                self.lean_workspace_override = settings["lean"]["workspacePath"]
            return None

        if method == "textDocument/didOpen":
            td = params.get("textDocument") or {}
            self._on_open_or_change(
                uri=td.get("uri", ""),
                text=td.get("text", ""),
                version=int(td.get("version", 0)),
                run_fast_falsify=True,
            )
            return None

        if method == "textDocument/didChange":
            td = params.get("textDocument") or {}
            changes = params.get("contentChanges") or []
            if changes:
                self._on_open_or_change(
                    uri=td.get("uri", ""),
                    text=changes[-1].get("text", ""),
                    version=int(td.get("version", 0)),
                    run_fast_falsify=False,
                )
            return None

        if method == "textDocument/didSave":
            td = params.get("textDocument") or {}
            uri = td.get("uri", "")
            saved_text = params.get("text")
            if isinstance(saved_text, str):
                self._on_open_or_change(uri=uri, text=saved_text, version=0, run_fast_falsify=False)
            self._on_save(uri)
            return None

        if method == "textDocument/didClose":
            td = params.get("textDocument") or {}
            uri = td.get("uri", "")
            with self._lock:
                self._docs.pop(uri, None)
            self._send_notification("textDocument/publishDiagnostics", {"uri": uri, "diagnostics": []})
            return None

        try:
            if method == "textDocument/hover":
                return self._ok(msg_id, self._handle_hover(params))
            if method == "textDocument/definition":
                return self._ok(msg_id, self._handle_definition(params))
            if method == "textDocument/references":
                return self._ok(msg_id, self._handle_references(params))
            if method == "textDocument/documentSymbol":
                return self._ok(msg_id, self._handle_document_symbols(params))
            if method == "textDocument/formatting":
                return self._ok(msg_id, self._handle_formatting(params))
            if method == "textDocument/semanticTokens/full":
                return self._ok(msg_id, self._handle_semantic_tokens(params))
            if method == "textDocument/codeLens":
                return self._ok(msg_id, self._handle_codelens(params))
            if method == "textDocument/codeAction":
                return self._ok(msg_id, self._handle_code_action(params))

            # Custom Zensin Proving-IDE Requests
            if method == "zensin/switchSourceProof":
                return self._ok(msg_id, self._handle_switch_source_proof(params))
            if method == "zensin/syncProofStubs":
                return self._ok(msg_id, self._handle_sync_proof_stubs(params))
            if method == "zensin/extractObligationOverride":
                return self._ok(msg_id, self._handle_sync_proof_stubs(params))
            if method == "zensin/previewVerifiedC":
                return self._ok(msg_id, self._handle_preview_verified_c(params))
            if method == "zensin/auditSurface":
                return self._ok(msg_id, self._handle_audit_surface(params))
            if method == "zensin/verifyNow":
                return self._ok(msg_id, self._handle_verify_now(params))
        except Exception as exc:
            if msg_id is not None:
                return self._err(msg_id, -32603, str(exc))
            return None

        if msg_id is not None:
            return self._err(msg_id, -32601, f"Method not found: {method}")
        return None

    @staticmethod
    def _ok(msg_id: Any, result: Any) -> Dict[str, Any]:
        return {"jsonrpc": "2.0", "id": msg_id, "result": result}

    @staticmethod
    def _err(msg_id: Any, code: int, message: str) -> Dict[str, Any]:
        return {"jsonrpc": "2.0", "id": msg_id, "error": {"code": code, "message": message}}

    # -----------------------------------------------------------------------
    # Speed 1: Sub-30ms Analysis & Diagnostics
    # -----------------------------------------------------------------------

    def _get_or_load_doc(self, uri: str) -> Optional[DocumentState]:
        with self._lock:
            if uri in self._docs:
                return self._docs[uri]
        path = uri_to_path(uri)
        if path is not None and path.is_file():
            txt = path.read_text(encoding="utf-8")
            self._on_open_or_change(uri, txt, version=0, run_fast_falsify=False)
            with self._lock:
                return self._docs.get(uri)
        return None

    def _snapshot_open_buffers_map(self) -> Dict[str, str]:
        bufs: Dict[str, str] = {}
        with self._lock:
            items = list(self._docs.items())
        for u, doc in items:
            p = uri_to_path(u)
            if p is not None:
                bufs[_canonical_source_id(p)] = doc.text
        return bufs

    def _on_open_or_change(
        self,
        uri: str,
        text: str,
        version: int,
        run_fast_falsify: bool,
        _refresh_dependents: bool = True,
    ) -> None:
        is_grow = uri.endswith(".zsg")
        syntax_diags: List[Dict[str, Any]] = []
        tokens: List[Token] = []
        prog: Optional[Program] = None
        checked: Optional[CheckedProgram] = None
        zs_disk = uri_to_path(uri)
        _, layout, _, _, _ = self._resolve_project_and_paths(uri)
        open_bufs = self._snapshot_open_buffers_map()
        if zs_disk is not None:
            open_bufs[_canonical_source_id(zs_disk)] = text

        try:
            effective_src = grow_source(text) if is_grow else text
            tokens = tokenize(effective_src)
            prog = parse(effective_src)
            checked = analyze(
                prog,
                source_path=zs_disk,
                project_root=layout.project_root,
                open_buffers=open_bufs,
            )
        except (LexError, ParseError, SemanticError) as err:
            sp: Span = getattr(err, "span", Span(1, 1))
            syntax_diags.append(self._make_diag(text, sp, str(err), severity=1))
        except GrowError as err:
            syntax_diags.append(self._make_diag(text, Span(1, 1), str(err), severity=1))

        with self._lock:
            prev = self._docs.get(uri)
            state = DocumentState(
                uri=uri,
                text=text,
                version=version,
                tokens=tokens,
                program=prog,
                checked=checked,
                syntax_diagnostics=syntax_diags,
                # Invalidate previous Lean kernel stamp on edit until re-verified!
                lean_audit=None if (prev is None or prev.text != text) else prev.lean_audit,
                verify_generation=(prev.verify_generation + 1) if prev else 1,
            )
            if prev is not None and prev.text == text:
                state.verification_diagnostics = prev.verification_diagnostics
                state.verify_lite_summary = prev.verify_lite_summary
                state.audit_report = prev.audit_report
                state.verified_source_sha256 = prev.verified_source_sha256
                state.verified_proof_sha256 = prev.verified_proof_sha256
                state.verified_in_memory = prev.verified_in_memory
            self._docs[uri] = state

        # Quarantine stale `build/c/<stem>.c` immediately if buffer diverges from verified manifest!
        if zs_disk is not None and zs_disk.is_file():
            self._quarantine_with_lsp_diagnostic(
                zs_disk,
                state,
                source_text_override=text,
            )

        # Also refresh & quarantine any open downstream documents that import `zs_disk`!
        if _refresh_dependents and zs_disk is not None:
            edited_stem = zs_disk.stem
            with self._lock:
                other_docs = [
                    (u, d.text, d.version)
                    for u, d in self._docs.items()
                    if u != uri and d.program is not None and any(imp.module_name == edited_stem for imp in d.program.imports)
                ]
            for dep_u, dep_txt, dep_ver in other_docs:
                self._on_open_or_change(
                    dep_u,
                    dep_txt,
                    dep_ver,
                    run_fast_falsify=False,
                    _refresh_dependents=False,
                )

        if run_fast_falsify and checked is not None and not is_grow:
            self._run_stage_a_falsification(state)
        else:
            self._publish_diagnostics(state)

    def _quarantine_with_lsp_diagnostic(
        self,
        zs_disk: Path,
        state: Optional[DocumentState],
        *,
        source_text_override: Optional[str] = None,
        force_quarantine: bool = False,
    ) -> None:
        try:
            quarantine_if_dirty(
                zs_disk,
                source_text_override=source_text_override,
                force_quarantine=force_quarantine,
                workspace_hint=self.workspace_root,
            )
        except QuarantineError as qerr:
            msg = str(qerr)
            sys.stderr.write(f"[zensin-lsp] {msg}\n")
            self._send_notification("window/showMessage", {"type": 1, "message": msg})
            if state is not None:
                with self._lock:
                    state.lean_audit = None
                    state.verification_diagnostics.append(
                        self._make_diag(state.text, Span(1, 1), msg, severity=1, code="zensin.quarantineError")
                    )
                self._publish_diagnostics(state)

    def _publish_diagnostics(self, state: DocumentState) -> None:
        combined = list(state.syntax_diagnostics) + list(state.verification_diagnostics)
        self._send_notification(
            "textDocument/publishDiagnostics",
            {"uri": state.uri, "diagnostics": combined},
        )

    @staticmethod
    def _make_diag(
        text: str,
        span: Span,
        message: str,
        severity: int = 1,
        code: Optional[str] = None,
    ) -> Dict[str, Any]:
        lines = text.splitlines()
        line0 = max(0, (span.line - 1) if span.line > 0 else 0)
        col0 = max(0, (span.col - 1) if span.col > 0 else 0)
        end_col = col0 + 1
        if 0 <= line0 < len(lines):
            ln = lines[line0]
            col0 = min(col0, len(ln))
            m = re.match(r"[A-Za-z0-9_#@]+", ln[col0:])
            end_col = col0 + (len(m.group(0)) if m else max(1, len(ln) - col0))
        diag: Dict[str, Any] = {
            "range": {
                "start": {"line": line0, "character": col0},
                "end": {"line": line0, "character": max(col0 + 1, end_col)},
            },
            "severity": severity,
            "source": "zensin",
            "message": message,
        }
        if code:
            diag["code"] = code
        return diag

    # -----------------------------------------------------------------------
    # Speed 2: Two-Stage Verification (Fast Falsify -> Real Lean 4 Kernel)
    # -----------------------------------------------------------------------

    def _resolve_project_and_paths(
        self, uri: str
    ) -> Tuple[str, ProjectLayout, Path, Path, Path]:
        """Returns `(module_name, layout, gen_spec_path, gate_path, authored_proofs_path)`.
        Uses `resolve_project_layout` with `workspace_hint=self.workspace_root` so external and
        nested projects build and store proofs strictly inside their own `<project>/build/` and
        `<project>/proofs/` directories, never colliding with the compiler's own workspace.
        """
        zs_path = uri_to_path(uri)
        anchor = (
            zs_path
            if (zs_path is not None and zs_path.parent.exists())
            else self.workspace_root
        )
        layout = resolve_project_layout(anchor, workspace_hint=self.workspace_root)
        stem = zs_path.stem if zs_path is not None else "ZsModule"
        mod_name = _to_lean_module_name(stem)
        spec_path = layout.gen_dir / f"{mod_name}.lean"
        gate_path = layout.gate_dir / f"{mod_name}Gate.lean"
        proofs_path = layout.proofs_dir / f"{mod_name}.lean"
        return mod_name, layout, spec_path, gate_path, proofs_path

    def _run_stage_a_falsification(self, state: DocumentState) -> bool:
        """Runs sub-50ms counterexample falsification. Returns True iff 0 falsifications."""
        if state.checked is None:
            return False
        summary = verify_lite(state.checked)
        v_diags: List[Dict[str, Any]] = []
        for v in summary.verdicts:
            if v.status == "FALSIFIED":
                cx_s = ""
                if v.counterexample:
                    kv = ", ".join(
                        f"{k} = {hex(val) if isinstance(val, int) and val >= 16 else val}"
                        for k, val in v.counterexample.items()
                    )
                    cx_s = f" | Counterexample: {{{kv}}}"
                v_diags.append(
                    self._make_diag(
                        state.text,
                        v.obligation.span,
                        f"FALSIFIED [{v.obligation.id}] ({v.obligation.kind}): {v.reason}{cx_s}",
                        severity=1,
                        code=v.obligation.id,
                    )
                )
        with self._lock:
            state.verify_lite_summary = summary
            state.verification_diagnostics = v_diags
        self._publish_diagnostics(state)
        return summary.falsified == 0

    def _on_save(self, uri: str) -> None:
        state = self._get_or_load_doc(uri)
        if state is None:
            return
        zs_disk = uri_to_path(uri)
        if zs_disk is not None and zs_disk.is_file():
            self._quarantine_with_lsp_diagnostic(
                zs_disk,
                state,
                source_text_override=state.text,
            )
        if state.checked is None or self.verify_on_save_mode == "off":
            return

        # Stage A: Fast falsification pre-check (<50 ms)
        clean_stage_a = self._run_stage_a_falsification(state)
        if not clean_stage_a:
            if zs_disk is not None and zs_disk.is_file():
                self._quarantine_with_lsp_diagnostic(
                    zs_disk,
                    state,
                    force_quarantine=True,
                )
            return
        if self.verify_on_save_mode == "fast-falsify":
            return

        # Stage B: Real Lean 4 Kernel Gate (`zsc build` -> `Gate.<Mod>Gate` + `Zensin.AxiomAudit`)
        gen = state.verify_generation
        if self._background_lean:
            t = threading.Thread(
                target=self._run_stage_b_lean_kernel, args=(uri, gen), daemon=True
            )
            t.start()
        else:
            self._run_stage_b_lean_kernel(uri, gen)

    def _run_stage_b_lean_kernel(self, uri: str, expected_gen: int) -> Optional[LeanProofAudit]:
        with self._lock:
            state = self._docs.get(uri)
            if state is None or state.checked is None or state.verify_generation != expected_gen:
                return None
            checked = state.checked
            text_snap = state.text

        if uri.startswith("file:///virtual/"):
            return None
        zs_path = uri_to_path(uri)
        if zs_path is None or not zs_path.parent.exists():
            return None

        snap_sha = sha256_text(text_snap)
        on_disk_matches_buffer = zs_path.is_file() and sha256_file(zs_path) == snap_sha
        if on_disk_matches_buffer:
            bres = build_single_module(zs_path, workspace_hint=self.workspace_root)
            # Guard against race where on-disk file changed mid-build
            if bres.source_sha256 != snap_sha:
                return None
        else:
            # Unsaved buffer diverges from disk: verify `text_snap` directly in memory
            # without trusting stale on-disk `.zs` or unlocking `build/c/` on disk!
            bres = verify_in_memory_module(
                zs_path,
                text_snap,
                checked,
                workspace_hint=self.workspace_root,
            )

        la = bres.to_lean_proof_audit()
        rep = generate_audit_report(checked, uri, proof_file=None)
        rep.lean_audit = la

        new_diags: List[Dict[str, Any]] = []
        if not la.passed:
            all_obs = {
                ob.id: ob for c in checked.fn_contracts.values() for ob in c.obligations
            }
            matched_any = False
            err_txt = la.kernel_error or ""
            failed_set = set(bres.failed_obligations)
            for ob_id, ob in all_obs.items():
                if (
                    ob_id in failed_set
                    or re.search(rf"\b{re.escape(ob_id)}_(?:gate|proof)\b", err_txt)
                ):
                    matched_any = True
                    new_diags.append(
                        self._make_diag(
                            text_snap,
                            ob.span,
                            f"Lean 4 Kernel Proof Failed for '{ob_id}' ({ob.description}). "
                            f"Use Quick Fix to extract a custom proof override into proofs/{bres.module_name}.lean.",
                            severity=2,
                            code=ob_id,
                        )
                    )
            if not matched_any:
                first_sp = next((ob.span for ob in all_obs.values()), Span(1, 1))
                new_diags.append(
                    self._make_diag(
                        text_snap,
                        first_sp,
                        la.kernel_error or "Lean 4 kernel rejected module proof gate.",
                        severity=2,
                        code="zensin.leanKernelFail",
                    )
                )

        with self._lock:
            cur = self._docs.get(uri)
            if (
                cur is None
                or cur.verify_generation != expected_gen
                or sha256_text(cur.text) != snap_sha
            ):
                return la
            cur.lean_audit = la
            cur.audit_report = rep
            cur.verification_diagnostics = new_diags
            if la.passed and la.kernel_verified:
                cur.verified_source_sha256 = bres.source_sha256
                cur.verified_proof_sha256 = bres.proof_sha256
                cur.verified_in_memory = not on_disk_matches_buffer
            else:
                cur.verified_source_sha256 = None
                cur.verified_proof_sha256 = None
                cur.verified_in_memory = False
            self._publish_diagnostics(cur)
        self._send_notification("zensin/verificationUpdated", {"uri": uri})
        return la

    def _handle_verify_now(self, params: Dict[str, Any]) -> Dict[str, Any]:
        uri = params.get("uri", "")
        state = self._get_or_load_doc(uri)
        if state is None or state.checked is None:
            return {"status": "syntax_error"}
        ok_a = self._run_stage_a_falsification(state)
        if not ok_a:
            return {"status": "falsified", "falsified": state.verify_lite_summary.falsified if state.verify_lite_summary else 1}
        la = self._run_stage_b_lean_kernel(uri, state.verify_generation)
        if la is None:
            return {"status": "no_proof_file"}
        return {
            "status": "verified" if (la.passed and la.kernel_verified) else "failed",
            "passed": la.passed,
            "kernelVerified": la.kernel_verified,
            "staleSpec": la.stale_spec,
            "axiomsUsed": la.axioms_used,
            "kernelError": la.kernel_error,
        }

    # -----------------------------------------------------------------------
    # Hover, Goto Definition, Find References, Outline, Formatting & Tokens
    # -----------------------------------------------------------------------

    @staticmethod
    def _word_at_position(text: str, line0: int, col0: int) -> Optional[str]:
        lines = text.splitlines()
        if not (0 <= line0 < len(lines)):
            return None
        ln = lines[line0]
        for m in re.finditer(r"[A-Za-z_][A-Za-z0-9_]*", ln):
            if m.start() <= col0 <= m.end():
                return m.group(0)
        return None

    def _handle_hover(self, params: Dict[str, Any]) -> Optional[Dict[str, Any]]:
        uri = (params.get("textDocument") or {}).get("uri", "")
        pos = params.get("position") or {}
        line0 = int(pos.get("line", 0))
        col0 = int(pos.get("character", 0))
        state = self._get_or_load_doc(uri)
        if state is None or state.checked is None:
            return None

        checked = state.checked
        word = self._word_at_position(state.text, line0, col0)
        md_sections: List[str] = []

        if word:
            # 0. Imported module header hover (`import <mod>`)
            imp_match = next(
                (im for im in checked.imported_modules if im.stem == word),
                None,
            )
            if imp_match is not None and state.program is not None and any(
                imp.module_name == word and imp.span.line == line0 + 1
                for imp in state.program.imports
            ):
                dc = imp_match.checked
                loc_p = dc.local_program or dc.program
                n_fns = sum(1 for d in loc_p.decls if isinstance(d, FnDecl))
                n_exts = sum(1 for d in loc_p.decls if isinstance(d, ExtFnDecl))
                n_preds = sum(1 for d in loc_p.decls if isinstance(d, PredDecl))
                n_mems = sum(1 for d in loc_p.decls if isinstance(d, MemDecl))
                n_consts = sum(1 for d in loc_p.decls if isinstance(d, ConstDecl))
                md_sections.append(
                    f"```zensin\nimport {word}\n```\n\n"
                    f"**Module:** `{imp_match.module_name}` (`{imp_match.source_label or word + '.zs'}`)\n\n"
                    f"Exports `{n_fns}` fn, `{n_exts}` ext fn, `{n_preds}` pred, `{n_mems}` mem, `{n_consts}` const."
                )

            # 1. Function or `ext fn` contract card
            elif word in checked.fn_contracts:
                fc = checked.fn_contracts[word]
                kind_kw = "ext fn" if fc.is_ext else "fn"
                ps = ", ".join(format_param(p) for p in fc.params)
                rs = format_type(fc.ret_phys_type) if fc.ret_phys_type else "()"
                card = [f"```zensin\n{kind_kw} {fc.name}({ps}) -> {rs}\n```"]
                if fc.is_imported and fc.source_file:
                    card.append(f"*Imported from `{fc.source_file}`*")
                if fc.preconditions:
                    card.append(
                        "**Assumes (Caller Pre):** "
                        + "; ".join(f"`{format_expr(e)}`" for e in fc.preconditions)
                    )
                else:
                    card.append("**Assumes (Caller Pre):** *(unrestricted)*")
                if fc.postconditions:
                    label = "**Hardware Axiom:** " if fc.is_ext else "**Guarantees (Post):** "
                    card.append(label + "; ".join(f"`{format_expr(e)}`" for e in fc.postconditions))
                if fc.reads_mem or fc.writes_mem:
                    rw = []
                    if fc.reads_mem:
                        rw.append("reads `" + "`, `".join(sorted(fc.reads_mem)) + "`")
                    if fc.writes_mem:
                        rw.append("writes `" + "`, `".join(sorted(fc.writes_mem)) + "`")
                    card.append("**Memory Footprint:** " + ", ".join(rw))
                if not fc.is_ext and not fc.is_imported:
                    gate_badge = self._fn_verification_badge(state, fc)
                    card.append(f"**Proof Obligations ({len(fc.obligations)}):** {gate_badge}")
                md_sections.append("\n\n".join(card))

            # 2. Refinement Predicate expansion
            elif word in checked.preds:
                pd = checked.preds[word]
                ps = ", ".join(format_param(p) for p in pd.params)
                src_note = (
                    f"\n\n*Imported from `{checked.decl_source_files[word]}`*"
                    if (
                        word in checked.decl_source_files
                        and checked.decl_source_files[word] != checked.source_label
                    )
                    else ""
                )
                md_sections.append(
                    f"```zensin\npred {pd.name}({ps}) {{\n    {format_expr(pd.body)}\n}}\n```{src_note}"
                )

            # 3. Constant or Memory region
            elif word in checked.consts:
                ct, cv = checked.consts[word]
                src_note = (
                    f"\n\n*Imported from `{checked.decl_source_files[word]}`*"
                    if (
                        word in checked.decl_source_files
                        and checked.decl_source_files[word] != checked.source_label
                    )
                    else ""
                )
                md_sections.append(
                    f"```zensin\nconst {word}: {format_type(ct)} = {format_expr(cv)}\n```{src_note}"
                )
            elif word in checked.mems:
                md = checked.mems[word]
                src_note = (
                    f" (imported from `{checked.decl_source_files[word]}`)"
                    if (
                        word in checked.decl_source_files
                        and checked.decl_source_files[word] != checked.source_label
                    )
                    else ""
                )
                md_sections.append(
                    f"```zensin\nmem {md.name}[{md.size}]: {format_type(md.elem_type)}\n```\n"
                    f"Contiguous global word region ({md.size} × 64-bit words){src_note}."
                )

        # 4. Extracted Proof Obligations on `line0 + 1`
        target_line1 = line0 + 1
        line_obs: List[ProofObligation] = [
            ob
            for c in checked.fn_contracts.values()
            for ob in c.obligations
            if ob.span.line == target_line1
        ]
        if line_obs:
            ob_lines = ["**Extracted Lean 4 Proof Obligations:**"]
            for ob in line_obs:
                ob_lines.append(
                    f"- `{ob.id}` (**{ob.kind}**): `{format_expr(ob.condition)}`"
                )
                if ob.path_assumptions:
                    assump_preview = ", ".join(
                        f"`{format_expr(a)}`" for a in ob.path_assumptions[-4:]
                    )
                    prefix = "…, " if len(ob.path_assumptions) > 4 else ""
                    ob_lines.append(f"  - *Path assumptions:* {prefix}{assump_preview}")
            md_sections.append("\n".join(ob_lines))

        if not md_sections:
            return None

        return {
            "contents": {
                "kind": "markdown",
                "value": "\n\n---\n\n".join(md_sections),
            }
        }

    def _fn_verification_badge(self, state: DocumentState, fc: FnContract) -> str:
        n = len(fc.obligations)
        if state.lean_audit is not None and state.lean_audit.passed and state.lean_audit.kernel_verified:
            return f"✓ {n}/{n} Lean 4 Kernel Verified"
        if n == 0:
            return "0 extracted obligations (Lean 4 kernel not yet run)"
        if state.verify_lite_summary is not None:
            fn_verdicts = [
                v for v in state.verify_lite_summary.verdicts if v.obligation.fn_name == fc.name
            ]
            fals = sum(1 for v in fn_verdicts if v.status == "FALSIFIED")
            if fals:
                return f"✗ {fals}/{n} Falsified by Counterexample"
            alg = sum(1 for v in fn_verdicts if v.status in ("PROVEN_ALGEBRAIC", "PROVEN_FINITE"))
            return f"Pre-checked ({alg}/{n} algebraic; awaiting Lean 4 kernel gate)"
        return f"{n} extracted (save or run Lean 4 kernel gate to verify)"

    def _collect_symbol_defs(self, state: DocumentState) -> Dict[str, Span]:
        defs: Dict[str, Span] = {}
        if state.program is None:
            return defs
        for d in state.program.decls:
            defs[d.name] = d.span
            if isinstance(d, FnDecl):
                for p in d.params:
                    defs[f"{d.name}::{p.name}"] = p.span
                self._collect_local_defs(d.name, d.body, defs)
        return defs

    def _collect_local_defs(
        self, fn_name: str, stmts: Tuple[Stmt, ...], defs: Dict[str, Span]
    ) -> None:
        for st in stmts:
            if isinstance(st, LetStmt):
                defs[f"{fn_name}::{st.name}"] = st.span
            elif isinstance(st, IfStmt):
                self._collect_local_defs(fn_name, st.then_body, defs)
                self._collect_local_defs(fn_name, st.else_body, defs)
            elif isinstance(st, WhileStmt):
                self._collect_local_defs(fn_name, st.body, defs)

    def _enclosing_fn_name(self, state: DocumentState, line1: int) -> Optional[str]:
        if state.program is None:
            return None
        best: Optional[FnDecl] = None
        for d in state.program.decls:
            if isinstance(d, FnDecl) and d.span.line <= line1:
                best = d
        return best.name if best is not None else None

    def _handle_definition(self, params: Dict[str, Any]) -> Optional[Dict[str, Any]]:
        uri = (params.get("textDocument") or {}).get("uri", "")
        pos = params.get("position") or {}
        line0 = int(pos.get("line", 0))
        col0 = int(pos.get("character", 0))
        state = self._get_or_load_doc(uri)
        if state is None or state.program is None:
            return None
        word = self._word_at_position(state.text, line0, col0)
        if not word:
            return None

        # 1. Jump directly to imported `.zs` module file on `import <module>`
        zs_disk = uri_to_path(uri)
        _, layout, _, _, _ = self._resolve_project_and_paths(uri)
        if any(imp.module_name == word and imp.span.line == line0 + 1 for imp in state.program.imports):
            dep_p = resolve_zs_import_path(
                word,
                importer_path=zs_disk,
                project_root=layout.project_root,
            )
            if dep_p is not None and dep_p.is_file():
                return {
                    "uri": path_to_uri(dep_p),
                    "range": {
                        "start": {"line": 0, "character": 0},
                        "end": {"line": 0, "character": 0},
                    },
                }

        # 2. Local parameter / variable / top-level definition in current file
        defs = self._collect_symbol_defs(state)
        fn_ctx = self._enclosing_fn_name(state, line0 + 1)
        sp = defs.get(f"{fn_ctx}::{word}") if fn_ctx else None
        if sp is None:
            sp = defs.get(word)
        if sp is not None:
            r_line = max(0, sp.line - 1)
            r_col = max(0, sp.col - 1)
            return {
                "uri": uri,
                "range": {
                    "start": {"line": r_line, "character": r_col},
                    "end": {"line": r_line, "character": r_col + len(word)},
                },
            }

        # 3. Cross-file definition inside an imported `.zs` module!
        if state.checked is not None and word in state.checked.symbol_origins:
            origin_path, origin_span = state.checked.symbol_origins[word]
            if origin_path is not None and origin_path.is_file():
                r_line = max(0, origin_span.line - 1)
                r_col = max(0, origin_span.col - 1)
                return {
                    "uri": path_to_uri(origin_path),
                    "range": {
                        "start": {"line": r_line, "character": r_col},
                        "end": {"line": r_line, "character": r_col + len(word)},
                    },
                }
        return None

    def _handle_references(self, params: Dict[str, Any]) -> List[Dict[str, Any]]:
        uri = (params.get("textDocument") or {}).get("uri", "")
        pos = params.get("position") or {}
        line0 = int(pos.get("line", 0))
        col0 = int(pos.get("character", 0))
        state = self._get_or_load_doc(uri)
        if state is None:
            return []
        word = self._word_at_position(state.text, line0, col0)
        if not word:
            return []

        locs: List[Dict[str, Any]] = []
        scanned_cids: set[str] = set()

        def _append_tokens(doc_uri: str, toks: List[Token]) -> None:
            for tok in toks:
                if tok.kind == "IDENT" and tok.value == word:
                    tl = max(0, tok.span.line - 1)
                    tc = max(0, tok.span.col - 1)
                    locs.append(
                        {
                            "uri": doc_uri,
                            "range": {
                                "start": {"line": tl, "character": tc},
                                "end": {"line": tl, "character": tc + len(word)},
                            },
                        }
                    )

        _append_tokens(uri, state.tokens)
        zs_disk = uri_to_path(uri)
        if zs_disk is not None:
            scanned_cids.add(_canonical_source_id(zs_disk))

        # If `word` is a module-level symbol (not strictly a private local variable), scan cross-file `.zs` modules!
        fn_ctx = self._enclosing_fn_name(state, line0 + 1)
        local_defs = self._collect_symbol_defs(state)
        is_purely_local_var = bool(fn_ctx and f"{fn_ctx}::{word}" in local_defs)
        if not is_purely_local_var:
            _, layout, _, _, _ = self._resolve_project_and_paths(uri)
            candidate_files: List[Path] = []
            if state.checked is not None:
                for im in state.checked.imported_modules:
                    if im.source_path is not None and im.source_path.is_file():
                        candidate_files.append(im.source_path)
            for folder in (
                layout.project_root / "src",
                layout.project_root / "examples",
                layout.project_root,
            ):
                if folder.is_dir():
                    for zp in sorted(folder.glob("*.zs")):
                        candidate_files.append(zp)
            open_bufs = self._snapshot_open_buffers_map()
            for zp in candidate_files:
                cid = _canonical_source_id(zp)
                if cid in scanned_cids:
                    continue
                scanned_cids.add(cid)
                try:
                    raw_z = open_bufs[cid] if cid in open_bufs else zp.read_text(encoding="utf-8")
                    _append_tokens(path_to_uri(zp), tokenize(raw_z))
                except (OSError, LexError):
                    continue
        return locs

    def _handle_document_symbols(self, params: Dict[str, Any]) -> List[Dict[str, Any]]:
        uri = (params.get("textDocument") or {}).get("uri", "")
        state = self._get_or_load_doc(uri)
        if state is None or state.program is None:
            return []

        groups: Dict[str, Tuple[int, List[Dict[str, Any]]]] = {
            "Imports": (2, []),
            "Constants": (14, []),
            "Structs": (23, []),
            "Memory Regions": (8, []),
            "Predicates": (23, []),
            "External Hardware Hooks": (9, []),
            "Functions": (12, []),
        }
        for imp in state.program.imports:
            ln0 = max(0, imp.span.line - 1)
            col0 = max(0, imp.span.col - 1)
            rng = {
                "start": {"line": ln0, "character": col0},
                "end": {"line": ln0, "character": col0 + len("import ") + len(imp.module_name)},
            }
            groups["Imports"][1].append(
                {"name": imp.module_name, "kind": 2, "range": rng, "selectionRange": rng}
            )
        for d in state.program.decls:
            ln0 = max(0, d.span.line - 1)
            col0 = max(0, d.span.col - 1)
            rng = {
                "start": {"line": ln0, "character": col0},
                "end": {"line": ln0, "character": col0 + len(d.name)},
            }
            if isinstance(d, ConstDecl):
                groups["Constants"][1].append(
                    {"name": d.name, "kind": 14, "range": rng, "selectionRange": rng}
                )
            elif isinstance(d, StructDecl):
                groups["Structs"][1].append(
                    {"name": d.name, "kind": 23, "range": rng, "selectionRange": rng}
                )
            elif isinstance(d, MemDecl):
                groups["Memory Regions"][1].append(
                    {
                        "name": f"{d.name}[{d.size}]",
                        "kind": 18,
                        "range": rng,
                        "selectionRange": rng,
                    }
                )
            elif isinstance(d, PredDecl):
                groups["Predicates"][1].append(
                    {"name": d.name, "kind": 23, "range": rng, "selectionRange": rng}
                )
            elif isinstance(d, ExtFnDecl):
                groups["External Hardware Hooks"][1].append(
                    {"name": d.name, "kind": 12, "range": rng, "selectionRange": rng}
                )
            elif isinstance(d, FnDecl):
                groups["Functions"][1].append(
                    {"name": d.name, "kind": 12, "range": rng, "selectionRange": rng}
                )

        top_syms: List[Dict[str, Any]] = []
        for gname, (gkind, children) in groups.items():
            if children:
                top_syms.append(
                    {
                        "name": gname,
                        "kind": gkind,
                        "range": children[0]["range"],
                        "selectionRange": children[0]["selectionRange"],
                        "children": children,
                    }
                )
        return top_syms

    def _handle_formatting(self, params: Dict[str, Any]) -> List[Dict[str, Any]]:
        uri = (params.get("textDocument") or {}).get("uri", "")
        if uri.endswith(".zsg"):
            return []
        state = self._get_or_load_doc(uri)
        if state is None or state.program is None:
            return []
        formatted = format_source_preserving_comments(state.text)
        if formatted == state.text:
            return []
        lines = state.text.splitlines()
        end_line = len(lines)
        end_col = len(lines[-1]) if lines else 0
        return [
            {
                "range": {
                    "start": {"line": 0, "character": 0},
                    "end": {"line": end_line, "character": end_col},
                },
                "newText": formatted,
            }
        ]

    def _handle_semantic_tokens(self, params: Dict[str, Any]) -> Dict[str, Any]:
        uri = (params.get("textDocument") or {}).get("uri", "")
        state = self._get_or_load_doc(uri)
        if state is None:
            return {"data": []}
        return {"data": self._tokenizer.tokenize_delta(state.text, state.checked)}

    # -----------------------------------------------------------------------
    # Milestone 3: CodeLens, Quick-Fix Proof Sync, Alt+P Bridge & C11 Preview
    # -----------------------------------------------------------------------

    def _validate_live_verification_state(
        self, state: DocumentState, uri: str
    ) -> Tuple[bool, Optional[str]]:
        """Validates that `state.lean_audit` still matches the live buffer, transitive proof
        closure on disk, `build/manifest.json` metadata, and the SHA-256 of `build/c/<stem>.c`.
        If any artifact on disk was tampered with or drifted, immediately quarantines `build/c/`
        and invalidates `state.lean_audit`.
        """
        la = state.lean_audit
        if la is None or not la.passed or not la.kernel_verified:
            return False, None

        raw_buf_sha = sha256_text(state.text)
        zs_disk = uri_to_path(uri)
        mod_name, layout, _spec_p, _gate_p, proofs_path = self._resolve_project_and_paths(uri)
        if zs_disk is not None:
            cur_src_closure_sha, dep_zs_paths, _ = compute_transitive_zs_closure(
                zs_disk,
                layout,
                source_text_override=state.text,
            )
            cur_proof_sha, _, _ = compute_transitive_module_proof_closure(
                zs_disk,
                layout,
                dep_zs_paths=dep_zs_paths,
            )
        else:
            cur_src_closure_sha = raw_buf_sha
            cur_proof_sha = (
                compute_transitive_proof_closure(proofs_path, layout)[0]
                if proofs_path.is_file()
                else None
            )

        def _invalidate_and_quarantine() -> Tuple[bool, Optional[str]]:
            if zs_disk is not None and zs_disk.is_file():
                self._quarantine_with_lsp_diagnostic(
                    zs_disk,
                    state,
                    force_quarantine=True,
                )
            with self._lock:
                state.lean_audit = None
                if state.audit_report is not None:
                    state.audit_report.lean_audit = None
                state.verified_source_sha256 = None
                state.verified_proof_sha256 = None
                state.verified_in_memory = False
            return False, None

        if (
            state.verified_source_sha256 != cur_src_closure_sha
            or state.verified_proof_sha256 != cur_proof_sha
        ):
            return _invalidate_and_quarantine()

        if state.verified_in_memory:
            return True, None

        if zs_disk is None or not zs_disk.is_file() or sha256_file(zs_disk) != raw_buf_sha:
            return _invalidate_and_quarantine()

        manifest = load_manifest(layout.manifest_path)
        entry = manifest.get("modules", {}).get(mod_name)
        if not isinstance(entry, dict):
            return _invalidate_and_quarantine()
        rel_src = _rel_posix(zs_disk, layout.project_root)
        c_info = (entry.get("emitted_targets") or {}).get("c")
        built_c = layout.build_dir / "c" / f"{zs_disk.stem}.c"
        if (
            entry.get("verified") is not True
            or entry.get("tcb_engine") != "lean4-zensin"
            or entry.get("compiler_hash") != compute_compiler_hash()
            or entry.get("source_path") != rel_src
            or entry.get("source_sha256") != cur_src_closure_sha
            or entry.get("proof_sha256") != cur_proof_sha
            or not isinstance(c_info, dict)
            or c_info.get("path") != _rel_posix(built_c, layout.project_root)
            or not built_c.is_file()
            or sha256_file(built_c) != c_info.get("sha256")
        ):
            return _invalidate_and_quarantine()

        return True, built_c.read_text(encoding="utf-8")

    def _handle_codelens(self, params: Dict[str, Any]) -> List[Dict[str, Any]]:
        uri = (params.get("textDocument") or {}).get("uri", "")
        state = self._get_or_load_doc(uri)
        if state is None or state.program is None or state.checked is None:
            return []

        self._validate_live_verification_state(state, uri)
        mod_name, _layout, _spec_p, gate_p, proofs_p = self._resolve_project_and_paths(uri)
        has_proofs = proofs_p.is_file()
        la = state.lean_audit
        lenses: List[Dict[str, Any]] = []

        for d in state.program.decls:
            if not isinstance(d, FnDecl):
                continue
            fc = state.checked.fn_contracts[d.name]
            ln0 = max(0, d.span.line - 1)
            rng = {
                "start": {"line": ln0, "character": 0},
                "end": {"line": ln0, "character": len(d.name)},
            }
            n_obs = len(fc.obligations)
            if la is not None and la.passed and la.kernel_verified:
                status_title = f"✓ {n_obs}/{n_obs} Lean 4 Kernel Verified"
            elif la is not None and not la.passed:
                status_title = f"⚠ Lean 4 Kernel Proof Failed ({n_obs} obs)"
            elif n_obs == 0:
                status_title = "0 Obligations (Unverified — Save to Run Lean 4 Kernel)"
            else:
                status_title = f"Pre-checked ({n_obs} obs — Save to Run Lean 4 Kernel Gate)"

            lenses.append(
                {
                    "range": rng,
                    "command": {
                        "title": status_title,
                        "command": "zensin.switchSourceProof",
                        "arguments": [uri, ln0, 0],
                    },
                }
            )
            if has_proofs:
                lenses.append(
                    {
                        "range": rng,
                        "command": {
                            "title": f"Go to proofs/{proofs_p.name}",
                            "command": "zensin.switchSourceProof",
                            "arguments": [uri, ln0, 0],
                        },
                    }
                )
            else:
                lenses.append(
                    {
                        "range": rng,
                        "command": {
                            "title": f"Inspect {gate_p.name}" if gate_p.is_file() else f"Create proofs/{mod_name}.lean",
                            "command": "zensin.switchSourceProof" if gate_p.is_file() else "zensin.syncProofStubs",
                            "arguments": [uri, ln0, 0] if gate_p.is_file() else [uri],
                        },
                    }
                )
            lenses.append(
                {
                    "range": rng,
                    "command": {
                        "title": "Preview Verified C11",
                        "command": "zensin.previewVerifiedC",
                        "arguments": [uri],
                    },
                }
            )
        return lenses

    def _handle_code_action(self, params: Dict[str, Any]) -> List[Dict[str, Any]]:
        uri = (params.get("textDocument") or {}).get("uri", "")
        ctx = params.get("context") or {}
        diags = ctx.get("diagnostics") or []
        mod_name, _layout, _spec_p, _gate_p, _proofs_p = self._resolve_project_and_paths(uri)
        actions: List[Dict[str, Any]] = []
        seen_obs: set[str] = set()
        saw_zensin_diag = False
        for dg in diags:
            if dg.get("source") == "zensin":
                saw_zensin_diag = True
                code = dg.get("code")
                if isinstance(code, str) and re.match(r"^[A-Za-z0-9_]+_ob_\d+$", code) and code not in seen_obs:
                    seen_obs.add(code)
                    actions.append(
                        {
                            "title": f"Zensin: Extract custom proof override '{code}_proof' to proofs/{mod_name}.lean",
                            "kind": "quickfix",
                            "command": {
                                "title": f"Extract '{code}_proof' override",
                                "command": "zensin.extractObligationOverride",
                                "arguments": [uri, code],
                            },
                        }
                    )
        if saw_zensin_diag:
            actions.append(
                {
                    "title": f"Zensin: Open / Sync authored proofs/{mod_name}.lean & Generated Spec",
                    "kind": "quickfix",
                    "command": {
                        "title": "Open / Sync Companion Lean Proof File",
                        "command": "zensin.syncProofStubs",
                        "arguments": [uri],
                    },
                }
            )
        return actions

    def _materialize_gen_and_gate(
        self, uri: str, state: DocumentState
    ) -> Tuple[str, ProjectLayout, Path, Path, Path]:
        assert state.checked is not None
        mod_name, layout, spec_path, gate_path, proofs_path = self._resolve_project_and_paths(uri)
        ensure_lake_workspace(layout)
        zs_path = uri_to_path(uri)
        rel_src = (
            _rel_posix(zs_path, layout.project_root)
            if zs_path is not None
            else f"{mod_name}.zs"
        )
        src_sha = sha256_text(state.text)
        spec_mod = f"Gen.{mod_name}"
        spec_code = emit_lean_spec(
            state.checked,
            module_name=spec_mod,
            source_label=rel_src,
            source_sha256=src_sha,
        )
        _write_if_changed(spec_path, spec_code)

        has_proof = proofs_path.is_file()
        gate_code = emit_lean_gate(
            state.checked,
            mod_name,
            spec_module=spec_mod,
            gate_module=f"Gate.{mod_name}Gate",
            authored_proof_import=mod_name if has_proof else None,
            source_label=rel_src,
            source_sha256=src_sha,
        )
        _write_if_changed(gate_path, gate_code)
        return mod_name, layout, spec_path, gate_path, proofs_path

    def _handle_sync_proof_stubs(self, params: Dict[str, Any]) -> Dict[str, Any]:
        uri = params.get("uri", "")
        ob_id = params.get("obligationId")
        state = self._get_or_load_doc(uri)
        if state is None or state.checked is None:
            raise ValueError("Cannot sync Lean proofs while .zs has syntax or semantic errors.")

        mod_name, _layout, spec_path, gate_path, proofs_path = self._materialize_gen_and_gate(
            uri, state
        )
        existing_proofs = (
            proofs_path.read_text(encoding="utf-8") if proofs_path.is_file() else None
        )
        updated_proofs, inserted_id, target_line0 = upsert_authored_obligation_override(
            state.checked,
            existing_proofs,
            mod_name,
            obligation_id=ob_id if isinstance(ob_id, str) else None,
        )
        _write_if_changed(proofs_path, updated_proofs)
        # Re-emit Gate so `import <Mod>` & `zs_discharge_or` are active immediately
        self._materialize_gen_and_gate(uri, state)
        return {
            "moduleName": mod_name,
            "specUri": path_to_uri(spec_path),
            "gateUri": path_to_uri(gate_path),
            "proofsUri": path_to_uri(proofs_path),
            "addedObligations": [inserted_id] if inserted_id else [],
            "prunedObligations": [],
            "line": target_line0,
        }

    def _handle_switch_source_proof(self, params: Dict[str, Any]) -> Optional[Dict[str, Any]]:
        """Bidirectional `Alt+P` navigation between `.zs` and `proofs/<Module>.lean` / `Gate/<Module>Gate.lean`."""
        uri = params.get("uri", "")
        line0 = int(params.get("line", 0))
        _col0 = int(params.get("character", 0))
        file_path = uri_to_path(uri)
        if file_path is None:
            return None

        # Direction 1: `.zs` -> `proofs/<Module>.lean` (if authored) else `build/lean/Gate/<Module>Gate.lean`
        if file_path.suffix in (".zs", ".zsg"):
            state = self._get_or_load_doc(uri)
            if state is None or state.checked is None:
                return None

            mod_name, _layout, _spec_path, gate_path, proofs_path = self._materialize_gen_and_gate(
                uri, state
            )
            line1 = line0 + 1
            all_obs = [
                ob
                for c in state.checked.fn_contracts.values()
                for ob in c.obligations
            ]
            target_ob_id: Optional[str] = None
            fn_name = self._enclosing_fn_name(state, line1)
            exact = [ob for ob in all_obs if ob.span.line == line1]
            if exact:
                target_ob_id = exact[0].id
            elif fn_name and fn_name in state.checked.fn_contracts:
                fn_obs = state.checked.fn_contracts[fn_name].obligations
                if fn_obs:
                    nearest = min(fn_obs, key=lambda o: abs(o.span.line - line1))
                    target_ob_id = nearest.id

            # Prefer jumping to authored `proofs/<Module>.lean` if it exists and either overrides
            # `target_ob_id` or contains an architectural theorem mentioning `fn_name`!
            if proofs_path.is_file():
                p_txt = proofs_path.read_text(encoding="utf-8")
                p_lines = p_txt.splitlines()
                if target_ob_id:
                    cand_sym = f"{target_ob_id}_proof"
                    for idx, pl in enumerate(p_lines):
                        if re.match(rf"^\s*(?:theorem|lemma|def)\s+{re.escape(cand_sym)}\b", pl):
                            return {
                                "targetUri": path_to_uri(proofs_path),
                                "line": idx,
                                "character": max(0, pl.find(cand_sym)),
                                "symbol": cand_sym,
                            }
                if fn_name:
                    for idx, pl in enumerate(p_lines):
                        m_thm = re.match(r"^\s*(?:theorem|lemma)\s+([A-Za-z0-9_']+)\b", pl)
                        if m_thm and fn_name in m_thm.group(1):
                            sym = m_thm.group(1)
                            return {
                                "targetUri": path_to_uri(proofs_path),
                                "line": idx,
                                "character": max(0, pl.find(sym)),
                                "symbol": sym,
                            }

            # Otherwise jump to `theorem <ob_id>_gate` (or `verified_module`) in `Gate/<Module>Gate.lean`
            gate_text = gate_path.read_text(encoding="utf-8")
            target_sym = f"{target_ob_id}_gate" if target_ob_id else "verified_module"
            t_line0, t_col0 = 0, 0
            for idx, gline in enumerate(gate_text.splitlines()):
                if re.match(rf"^\s*(?:theorem|lemma|def)\s+{re.escape(target_sym)}\b", gline):
                    t_line0 = idx
                    t_col0 = max(0, gline.find(target_sym))
                    break
            return {
                "targetUri": path_to_uri(gate_path),
                "line": t_line0,
                "character": t_col0,
                "symbol": target_sym,
            }

        # Direction 2: `.lean` (`proofs/<Mod>.lean`, `build/lean/Gate/<Mod>Gate.lean`, `build/lean/Gen/<Mod>.lean`) -> `.zs`
        if file_path.suffix == ".lean" and file_path.is_file():
            layout = resolve_project_layout(file_path, workspace_hint=self.workspace_root)
            plines = file_path.read_text(encoding="utf-8").splitlines()
            start_idx = min(max(0, line0), max(0, len(plines) - 1))
            search_indices = list(range(start_idx, -1, -1))
            if start_idx + 1 < len(plines):
                search_indices.insert(1, start_idx + 1)

            # 2a. Direct `@zs-span <rel_path>:<line>:<col>` lookup in `Gen/*.lean` and `Gate/*Gate.lean`
            for idx in search_indices:
                sm = re.search(
                    r"@zs-span\s+([^\s:]+(?:\.zsg?)):(\d+):(\d+)", plines[idx]
                )
                if sm:
                    rel_p, ln_s, col_s = sm.group(1), sm.group(2), sm.group(3)
                    cand_p = (layout.project_root / rel_p).resolve()
                    if cand_p.is_file():
                        return {
                            "targetUri": path_to_uri(cand_p),
                            "line": max(0, int(ln_s) - 1),
                            "character": max(0, int(col_s) - 1),
                            "symbol": cand_p.name,
                        }

            # 2b. Infer module name from `proofs/<Mod>.lean`, `<Mod>Gate.lean`, or `<Mod>Proofs.lean`
            mod_name = file_path.stem
            for suf in ("Gate", "Proofs"):
                if mod_name.endswith(suf) and len(mod_name) > len(suf):
                    mod_name = mod_name[: -len(suf)]
                    break

            zs_target: Optional[Path] = None
            manifest = load_manifest(layout.manifest_path)
            m_entry = manifest.get("modules", {}).get(mod_name)
            if m_entry and m_entry.get("source_path"):
                cand = (layout.project_root / m_entry["source_path"]).resolve()
                if cand.is_file():
                    zs_target = cand

            if zs_target is None:
                snake_stem = _camel_to_snake(mod_name)
                candidate_zs = [
                    layout.project_root / "src" / f"{snake_stem}.zs",
                    layout.project_root / "examples" / f"{snake_stem}.zs",
                    layout.project_root / "editors" / "vscode-zensin" / f"{snake_stem}.zs",
                    layout.project_root / f"{snake_stem}.zs",
                    file_path.parent / f"{snake_stem}.zs",
                ]
                for folder in (
                    layout.project_root / "src",
                    layout.project_root / "examples",
                    layout.project_root / "editors" / "vscode-zensin",
                    layout.project_root,
                ):
                    if folder.is_dir():
                        for p in folder.glob("*.zs"):
                            if _to_lean_module_name(p.stem) == mod_name and p not in candidate_zs:
                                candidate_zs.append(p)
                zs_target = next((p for p in candidate_zs if p.is_file()), None)

            if zs_target is None:
                return None

            zs_line0, zs_col0 = 0, 0
            for idx in search_indices:
                dm = re.search(r"\((\d+):(\d+)\)", plines[idx])
                if dm:
                    zs_line0 = max(0, int(dm.group(1)) - 1)
                    zs_col0 = max(0, int(dm.group(2)) - 1)
                    break

            # If inside an authored theorem in `proofs/<Mod>.lean`, match any referenced `.zs` fn name!
            if zs_line0 == 0:
                zs_state = self._get_or_load_doc(path_to_uri(zs_target))
                if zs_state is not None and zs_state.program is not None:
                    fn_spans = {
                        d.name: d.span
                        for d in zs_state.program.decls
                        if isinstance(d, FnDecl)
                    }
                    window = "\n".join(
                        plines[max(0, start_idx - 5) : min(len(plines), start_idx + 15)]
                    )
                    for fname, fsp in fn_spans.items():
                        if re.search(rf"\b{re.escape(fname)}\b", window):
                            zs_line0 = max(0, fsp.line - 1)
                            zs_col0 = max(0, fsp.col - 1)
                            break

            return {
                "targetUri": path_to_uri(zs_target),
                "line": zs_line0,
                "character": zs_col0,
                "symbol": zs_target.name,
            }

        return None

    def _handle_preview_verified_c(self, params: Dict[str, Any]) -> Dict[str, Any]:
        from .builder import emit_c_via_lean

        uri = params.get("uri", "")
        state = self._get_or_load_doc(uri)
        if state is None or state.checked is None:
            return {
                "verified": False,
                "cSource": "/* Cannot emit C11 preview: fix syntax or semantic errors in .zs first. */\n",
            }
        # Strict Truth & Manifest Integrity Rule: NEVER label C11 output as Lean 4 Kernel Verified
        # unless the real Lean 4 kernel verified the module AND on-disk `build/c/<stem>.c` +
        # `proofs/<Mod>.lean` match the cryptographic hashes recorded in `build/manifest.json`!
        is_kernel_verified, c_body = self._validate_live_verification_state(state, uri)

        zs_disk = uri_to_path(uri)
        _, layout, _, _, _ = self._resolve_project_and_paths(uri)
        if c_body is None:
            zs_text = (
                grow_source(state.text)
                if (zs_disk is not None and zs_disk.suffix.lower() == ".zsg")
                else state.text
            )
            rel_lbl = (
                _rel_posix(zs_disk, layout.project_root)
                if zs_disk is not None
                else None
            )
            c_body = emit_c_via_lean(
                zs_text,
                source_label=rel_lbl,
                workspace_hint=zs_disk.parent if zs_disk is not None else self.workspace_root,
            )
        if c_body is None:
            is_kernel_verified = False
            c_body = emit_c(state.checked)
        if is_kernel_verified:
            banner = (
                "/* =========================================================================\n"
                " * [LEAN 4 KERNEL VERIFIED FREESTANDING C11]\n"
                " * All `must(...)` and `pred` contracts discharged with zero `sorryAx`\n"
                " * and semantically verified LRAT certificates (`Zensin.AxiomAudit`).\n"
                " * ========================================================================= */\n\n"
            )
        else:
            banner = (
                "/* =========================================================================\n"
                " * [UNVERIFIED PREVIEW — COMPILATION GATE LOCKED]\n"
                " * Save with companion `*Proofs.lean` passing `lake build` + `Zensin.AxiomAudit`\n"
                " * to unlock verified Freestanding C11 emission.\n"
                " * ========================================================================= */\n\n"
            )
        return {"verified": is_kernel_verified, "cSource": banner + c_body}

    # -----------------------------------------------------------------------
    # Milestone 4: Structured `zensin/auditSurface` for VS Code TreeView
    # -----------------------------------------------------------------------

    def _handle_audit_surface(self, params: Dict[str, Any]) -> Dict[str, Any]:
        uri = params.get("uri", "")
        state = self._get_or_load_doc(uri)
        if state is None or state.checked is None or state.program is None:
            return {"status": "unavailable"}

        self._validate_live_verification_state(state, uri)

        checked = state.checked
        rep = state.audit_report or generate_audit_report(checked, uri, proof_file=None)
        warn_text = "\n".join(rep.warnings)

        pred_items = []
        for pname, pd in checked.preds.items():
            badge = "ok"
            if f"SPEC-GAMING WARNING: pred '{pname}'" in warn_text:
                badge = "spec_gaming"
            elif f"VACUITY WARNING: pred '{pname}'" in warn_text:
                badge = "vacuous"
            pred_items.append(
                {
                    "name": pname,
                    "formula": format_expr(pd.body),
                    "badge": badge,
                    "line": max(0, pd.span.line - 1),
                    "character": max(0, pd.span.col - 1),
                }
            )

        mem_items = [
            {
                "name": m.name,
                "size": m.size,
                "elemType": format_type(m.elem_type),
                "line": max(0, m.span.line - 1),
                "character": max(0, m.span.col - 1),
            }
            for m in checked.mems.values()
        ]

        ext_items = [
            {
                "name": ec.name,
                "requires": [format_expr(e) for e in ec.preconditions],
                "hardwareAxioms": [format_expr(e) for e in ec.postconditions],
                "line": max(
                    0,
                    next(
                        (
                            d.span.line - 1
                            for d in state.program.decls
                            if isinstance(d, ExtFnDecl) and d.name == ec.name
                        ),
                        0,
                    ),
                ),
                "character": 0,
            }
            for ec in checked.fn_contracts.values()
            if ec.is_ext
        ]

        indirect_items = [
            {
                "fnName": fc.name,
                "expr": format_expr(ic),
                "line": max(0, ic.span.line - 1),
                "character": max(0, ic.span.col - 1),
            }
            for fc in checked.fn_contracts.values()
            for ic in fc.indirect_calls
        ]

        contract_items = []
        for d in state.program.decls:
            if isinstance(d, FnDecl):
                fc = checked.fn_contracts[d.name]
                vacuous = (
                    f"VACUOUS PRECONDITION: fn '{fc.name}'" in warn_text
                    or f"VACUITY SUSPECT: fn '{fc.name}'" in warn_text
                )
                contract_items.append(
                    {
                        "name": fc.name,
                        "obligations": len(fc.obligations),
                        "assumes": [format_expr(e) for e in fc.preconditions],
                        "guarantees": [format_expr(e) for e in fc.postconditions],
                        "vacuousWarning": vacuous,
                        "statusBadge": self._fn_verification_badge(state, fc),
                        "line": max(0, d.span.line - 1),
                        "character": max(0, d.span.col - 1),
                    }
                )

        la = state.lean_audit
        gate_info = {
            "verified": bool(la and la.passed and la.kernel_verified),
            "checked": la is not None,
            "staleSpec": bool(la and la.stale_spec),
            "axiomsUsed": la.axioms_used if la else [],
            "kernelError": la.kernel_error if la else None,
        }

        return {
            "status": "ok",
            "uri": uri,
            "predicates": pred_items,
            "trustBoundaries": {"mems": mem_items, "extFns": ext_items},
            "indirectCalls": indirect_items,
            "contracts": contract_items,
            "proofGate": gate_info,
        }


# ---------------------------------------------------------------------------
# `Content-Length` Framed JSON-RPC 2.0 `stdio` Transport
# ---------------------------------------------------------------------------


def read_lsp_message(stream: BinaryIO) -> Optional[Dict[str, Any]]:
    headers: Dict[str, str] = {}
    while True:
        line = stream.readline()
        if not line:
            return None
        decoded = line.decode("ascii", errors="replace").strip()
        if not decoded:
            break
        if ":" in decoded:
            k, v = decoded.split(":", 1)
            headers[k.strip().lower()] = v.strip()

    content_len = int(headers.get("content-length", "0"))
    if content_len <= 0:
        return None
    body = b""
    while len(body) < content_len:
        chunk = stream.read(content_len - len(body))
        if not chunk:
            return None
        body += chunk
    return json.loads(body.decode("utf-8"))


def write_lsp_message(stream: BinaryIO, payload: Dict[str, Any], lock: threading.Lock) -> None:
    encoded = json.dumps(payload, separators=(",", ":")).encode("utf-8")
    header = f"Content-Length: {len(encoded)}\r\n\r\n".encode("ascii")
    with lock:
        stream.write(header)
        stream.write(encoded)
        stream.flush()


def run_stdio_server(
    in_stream: Optional[BinaryIO] = None,
    out_stream: Optional[BinaryIO] = None,
) -> int:
    reader = in_stream or sys.stdin.buffer
    writer = out_stream or sys.stdout.buffer
    write_lock = threading.Lock()

    def notify(method: str, params: Dict[str, Any]) -> None:
        write_lsp_message(
            writer,
            {"jsonrpc": "2.0", "method": method, "params": params},
            write_lock,
        )

    server = ZensinLanguageServer(send_notification=notify, background_lean=True)
    while True:
        msg = read_lsp_message(reader)
        if msg is None:
            break
        if msg.get("method") == "exit":
            break
        resp = server.handle_message(msg)
        if resp is not None:
            write_lsp_message(writer, resp, write_lock)
    return 0
