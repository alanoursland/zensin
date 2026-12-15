"""Deterministic `build/` Engine, Content-Addressed `manifest.json`, and Hard C/Rust Quarantine.

Implements the `zsc build` architecture (`notes/build-and-proofs-architecture.md`):
1. Self-enclosed Lake workspace resolution:
   - Uses the root `lakefile.lean` when building inside the Zensin repository.
   - Automatically materializes `<project>/build/lean/{lakefile.lean, lean-toolchain, Zensin/Tactics.lean, Zensin/AxiomAudit.lean}`
     from `zsc/lean_runtime/` when running in any external standalone folder (zero-config, zero cross-project collision).
2. Hard Quarantine:
   - Unlinks `build/c/<stem>.c` and `build/rs/<stem>.rs` immediately whenever `.zs`, `proofs/<Module>.lean`,
     or compiler hashes drift, or whenever `lake build Gate.<Module>Gate` fails.
3. Zero-boilerplate proof gating:
   - Emits `build/lean/Gen/<Module>.lean` (`@zs-span` annotated) and `build/lean/Gate/<Module>Gate.lean`
     (`zs_discharge_or` + compile-time `Zensin.AxiomAudit.cliAuditGate`), unlocking `#line`-mapped
     Freestanding C11 and `#![no_std]` Rust outputs ONLY after the real Lean 4 kernel exits 0.
"""

from __future__ import annotations
from dataclasses import dataclass, field
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
from typing import Any, Dict, Iterable, List, Optional, Sequence, Set, Tuple

from .audit import (
    LeanProofAudit,
    find_lean_toolchain,
    generate_audit_report,
    strip_lean_comments,
    strip_lean_import_decls,
)
from .codegen_py import emit_python
from .codegen_rust import emit_rust
from .grow import GrowError, grow_source
from .lexer import LexError, tokenize
from .parser import ParseError, parse
from .sema import CheckedProgram, SemanticError, analyze, resolve_zs_import_path


ZSC_PKG_DIR: Path = Path(__file__).resolve().parent
LEAN_RUNTIME_DIR: Path = ZSC_PKG_DIR / "lean_runtime"

MANIFEST_SCHEMA_VERSION: int = 1

LEAN_CORE_ASSETS: Tuple[str, ...] = (
    "AST.lean",
    "CLowering.lean",
    "CoreSemantics.lean",
    "VCGen.lean",
    "CompileC.lean",
    "Parser.lean",
    "Sema.lean",
    "EmitLean.lean",
    "Main.lean",
    "Tactics.lean",
    "AxiomAudit.lean",
)


def to_lean_module_name(stem: str) -> str:
    parts = re.split(r"[^a-zA-Z0-9]+", stem)
    camel = "".join(p[:1].upper() + p[1:] for p in parts if p)
    if not camel or camel[0].isdigit():
        camel = "Zs" + camel
    return camel


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_text(text: str) -> str:
    return hashlib.sha256(text.replace("\r\n", "\n").encode("utf-8")).hexdigest()


def sha256_file(path: Path) -> str:
    return sha256_text(path.read_text(encoding="utf-8"))


def _write_if_changed(path: Path, content: str) -> bool:
    """Writes UTF-8 `content` (LF normalized) to `path` only if missing or changed."""
    normalized = content.replace("\r\n", "\n")
    if path.is_file():
        try:
            existing = path.read_text(encoding="utf-8").replace("\r\n", "\n")
            if existing == normalized:
                return False
        except OSError:
            pass
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(normalized.encode("utf-8"))
    return True


def _load_runtime_asset(filename: str) -> str:
    repo_root = ZSC_PKG_DIR.parent
    if filename.endswith(".lean") and (repo_root / "lean" / "Zensin" / filename).is_file():
        return (repo_root / "lean" / "Zensin" / filename).read_text(encoding="utf-8")
    bundled = LEAN_RUNTIME_DIR / filename
    if bundled.is_file():
        return bundled.read_text(encoding="utf-8")
    fallback = (
        (repo_root / "lean" / "Zensin" / filename)
        if filename.endswith(".lean")
        else (repo_root / filename)
    )
    if fallback.is_file():
        return fallback.read_text(encoding="utf-8")
    raise FileNotFoundError(f"Missing Lean runtime support asset '{filename}' in {LEAN_RUNTIME_DIR}")


def compute_lean_tcb_hash() -> str:
    """Computes a deterministic SHA-256 over the verified Lean 4 compiler core (`lean/Zensin/*.lean`)
    and `lean-toolchain` powering `lake exe zensin`.
    """
    h = hashlib.sha256()
    for asset in (*LEAN_CORE_ASSETS, "lean-toolchain"):
        h.update(asset.encode("utf-8"))
        h.update(_load_runtime_asset(asset).replace("\r\n", "\n").encode("utf-8"))
    return h.hexdigest()


def compute_compiler_hash() -> str:
    """Computes a deterministic SHA-256 over the Lean 4 `zensin` TCB compiler sources plus
    auxiliary target / build driver modules (`rs`, `py`, `audit`).
    """
    h = hashlib.sha256()
    h.update(b"lean_tcb:")
    h.update(compute_lean_tcb_hash().encode("utf-8"))
    aux_py = (
        "grow.py",
        "codegen_rust.py",
        "codegen_py.py",
        "audit.py",
        "builder.py",
    )
    for fname in aux_py:
        p = ZSC_PKG_DIR / fname
        if p.is_file():
            h.update(fname.encode("utf-8"))
            h.update(p.read_text(encoding="utf-8").replace("\r\n", "\n").encode("utf-8"))
    return h.hexdigest()


@dataclass(frozen=True)
class ProjectLayout:
    project_root: Path
    build_dir: Path
    proofs_dir: Path
    lake_workspace_dir: Path
    gen_dir: Path
    gate_dir: Path
    lake_dir: Path
    manifest_path: Path
    is_standalone: bool


@dataclass
class ModuleBuildResult:
    module_name: str
    stem: str
    source_path: Path
    source_sha256: str
    proof_path: Optional[Path]
    proof_sha256: Optional[str]
    gen_lean_path: Path
    gate_lean_path: Path
    gate_module: str
    verified: bool
    cache_hit: bool = False
    quarantined: bool = False
    obligations_total: int = 0
    custom_overrides: List[str] = field(default_factory=list)
    authored_theorems: List[str] = field(default_factory=list)
    verified_axioms: List[str] = field(default_factory=list)
    unauthorized_axioms: List[str] = field(default_factory=list)
    forbidden_tokens: List[Tuple[int, str]] = field(default_factory=list)
    failed_obligations: List[str] = field(default_factory=list)
    emitted_targets: Dict[str, Path] = field(default_factory=dict)
    error_message: Optional[str] = None
    checked: Optional[CheckedProgram] = None

    def to_lean_proof_audit(self) -> LeanProofAudit:
        p_label = (
            str(self.proof_path)
            if self.proof_path is not None and self.proof_path.is_file()
            else str(self.gate_lean_path)
        )
        return LeanProofAudit(
            proof_path=p_label,
            passed=self.verified,
            missing_theorems=[],
            forbidden_tokens=list(self.forbidden_tokens),
            stale_spec=False,
            kernel_verified=self.verified,
            axioms_used=list(self.verified_axioms),
            unauthorized_axioms=list(self.unauthorized_axioms),
            kernel_error=None if self.verified else self.error_message,
        )


@dataclass
class BuildSummary:
    layout: ProjectLayout
    results: List[ModuleBuildResult]
    layouts: Tuple[ProjectLayout, ...] = ()

    @property
    def all_verified(self) -> bool:
        return bool(self.results) and all(r.verified for r in self.results)


def _is_zensin_repo_root(cand: Path) -> bool:
    return (
        (cand / "lakefile.lean").is_file()
        and (cand / "lean" / "Zensin" / "Tactics.lean").is_file()
        and (cand / "lean" / "Zensin" / "AxiomAudit.lean").is_file()
    )


def _is_canonical_zensin_repo_member(resolved: Path, repo_root: Path) -> bool:
    """Returns True ONLY for canonical Zensin repository directories/files (`examples/`,
    `editors/vscode-zensin/`, `proofs/`, `build/lean/{Gen,Gate}`), NEVER for nested
    standalone projects or temporary workspaces located inside subdirectories of `repo_root`.
    """
    if resolved == repo_root:
        return True
    parent = resolved.parent
    return parent in (
        repo_root / "examples",
        repo_root / "editors" / "vscode-zensin",
        repo_root / "proofs",
        repo_root / "build" / "lean" / "Gen",
        repo_root / "build" / "lean" / "Gate",
    )


def _is_relative_to(child: Path, parent: Path) -> bool:
    try:
        child.relative_to(parent)
        return True
    except ValueError:
        return False


def resolve_project_layout(
    anchor: Path,
    *,
    workspace_hint: Optional[Path] = None,
) -> ProjectLayout:
    """Resolves `ProjectLayout` for a `.zs` file or workspace directory without ever crossing
    from an external or nested folder into Zensin's own repository or `bundled/` directory.
    """
    resolved = anchor.resolve()
    start_dir = resolved if resolved.is_dir() else resolved.parent
    resolved_hint = (
        workspace_hint.resolve()
        if (workspace_hint is not None and workspace_hint.exists())
        else None
    )

    # 1. Check if `resolved` is a canonical member of the Zensin repository itself
    #    (and `workspace_hint` was not explicitly scoped to a nested subproject!)
    for anc in [start_dir, *start_dir.parents]:
        if _is_zensin_repo_root(anc):
            hint_is_subproject = (
                resolved_hint is not None
                and resolved_hint != anc
                and _is_relative_to(resolved_hint, anc)
                and _is_relative_to(resolved, resolved_hint)
            )
            if not hint_is_subproject and _is_canonical_zensin_repo_member(resolved, anc):
                build_dir = anc / "build"
                return ProjectLayout(
                    project_root=anc,
                    build_dir=build_dir,
                    proofs_dir=anc / "proofs",
                    lake_workspace_dir=anc,
                    gen_dir=build_dir / "lean" / "Gen",
                    gate_dir=build_dir / "lean" / "Gate",
                    lake_dir=build_dir / "lean" / ".lake",
                    manifest_path=build_dir / "manifest.json",
                    is_standalone=False,
                )
            break

    # 2. Standalone or nested external project: walk upward locally (stopping immediately at
    #    `workspace_hint`, any enclosing Zensin repo root, `zsc` package dir, or filesystem root).
    project_root: Optional[Path] = None
    zsc_ancestors = {ZSC_PKG_DIR, ZSC_PKG_DIR.parent}
    chain = [start_dir, *list(start_dir.parents)[:4]]
    for anc in chain:
        if anc in zsc_ancestors or _is_zensin_repo_root(anc) or anc.parent == anc:
            break
        if (
            (anc / "build" / "manifest.json").is_file()
            or (anc / "proofs").is_dir()
            or (anc / "lakefile.lean").is_file()
        ):
            project_root = anc
            break
        if resolved_hint is not None and anc == resolved_hint:
            project_root = resolved_hint
            break

    if project_root is None:
        if (
            resolved_hint is not None
            and not _is_zensin_repo_root(resolved_hint)
            and _is_relative_to(resolved, resolved_hint)
        ):
            project_root = resolved_hint
        elif resolved.is_dir():
            project_root = resolved
        elif (
            start_dir.name in ("src", "examples")
            and start_dir.parent != start_dir
            and not _is_zensin_repo_root(start_dir.parent)
            and start_dir.parent not in zsc_ancestors
        ):
            project_root = start_dir.parent
        else:
            project_root = start_dir

    has_own_zensin = _is_zensin_repo_root(project_root)
    build_dir = project_root / "build"
    lake_ws = project_root if has_own_zensin else (build_dir / "lean")
    return ProjectLayout(
        project_root=project_root,
        build_dir=build_dir,
        proofs_dir=project_root / "proofs",
        lake_workspace_dir=lake_ws,
        gen_dir=build_dir / "lean" / "Gen",
        gate_dir=build_dir / "lean" / "Gate",
        lake_dir=build_dir / "lean" / ".lake",
        manifest_path=build_dir / "manifest.json",
        is_standalone=not has_own_zensin,
    )


STANDALONE_LAKEFILE_TEMPLATE: str = """import Lake
open Lake DSL System

def scanLeanStems (dirPath : FilePath) : IO (Array Lean.Name) := do
  if !(← dirPath.pathExists) then
    return #[]
  let entries ← dirPath.readDir
  let mut names : Array Lean.Name := #[]
  for entry in entries do
    if entry.path.extension == some "lean" then
      if let some stem := entry.path.fileStem then
        names := names.push (Lean.Name.mkSimple stem)
  return names.qsort (fun a b => a.toString < b.toString)

def proofRoots : Array Lean.Name := run_io (scanLeanStems "../../proofs")

package «zensin_standalone» where
  buildDir := ".lake"
  leanOptions := #[
    ⟨`autoImplicit, false⟩
  ]

@[default_target]
lean_lib «Zensin» where
  srcDir := "."
  roots := #[
    `Zensin.Tactics,
    `Zensin.AxiomAudit,
    `Zensin.AST,
    `Zensin.CLowering,
    `Zensin.Parser,
    `Zensin.Sema,
    `Zensin.EmitLean
  ]

lean_lib «Gen» where
  srcDir := "."
  roots := #[]
  globs := #[.submodules `Gen]

lean_lib «Proofs» where
  srcDir := "../../proofs"
  roots := proofRoots

lean_lib «Gate» where
  srcDir := "."
  roots := #[]
  globs := #[.submodules `Gate]

lean_exe «zensin» where
  srcDir := "."
  root := `Zensin.Main
"""


def ensure_lake_workspace(layout: ProjectLayout) -> None:
    """Ensures `build/lean/{Gen,Gate}` exist and, for standalone projects outside the Zensin repo,
    materializes the complete Lean 4 compiler (`Zensin/*.lean`), `lean-toolchain`, and
    `lakefile.lean` (exposing `lean_exe «zensin»`) inside `<project>/build/lean/`.
    """
    layout.gen_dir.mkdir(parents=True, exist_ok=True)
    layout.gate_dir.mkdir(parents=True, exist_ok=True)
    if not layout.is_standalone:
        return

    ws = layout.lake_workspace_dir
    zensin_sub = ws / "Zensin"
    zensin_sub.mkdir(parents=True, exist_ok=True)
    for asset in LEAN_CORE_ASSETS:
        _write_if_changed(zensin_sub / asset, _load_runtime_asset(asset))
    _write_if_changed(ws / "lean-toolchain", _load_runtime_asset("lean-toolchain"))
    _write_if_changed(ws / "lakefile.lean", STANDALONE_LAKEFILE_TEMPLATE)


def _zensin_exe_candidates(lake_dir: Path) -> List[Path]:
    exe_name = "zensin.exe" if os.name == "nt" else "zensin"
    return [
        lake_dir / "bin" / exe_name,
        lake_dir / "build" / "bin" / exe_name,
    ]


def _compiler_run_path(binary: Path, digest: str) -> Path:
    # Windows locks running images. Keep the Lake link target replaceable even
    # while a previous compiler is waiting for a long proof build to finish.
    if os.name == "nt":
        return binary.with_name(f"zensin-{digest[:20]}.exe")
    return binary


def _stamped_compiler(lake_dir: Path, tcb_hash: str) -> Optional[Path]:
    try:
        source, digest = (lake_dir / ".zensin_exe_hash").read_text(encoding="utf-8").split()
        if source != tcb_hash or not re.fullmatch(r"[0-9a-f]{64}", digest):
            return None
        for binary in _zensin_exe_candidates(lake_dir):
            path = _compiler_run_path(binary, digest)
            if path.is_file() and sha256_bytes(path.read_bytes()) == digest:
                return path
    except (OSError, ValueError):
        # Missing, incomplete, or legacy source-only stamp. Build from source.
        pass
    return None


def _publish_compiler(binary: Path, lake_dir: Path, tcb_hash: str) -> Path:
    data = binary.read_bytes()
    digest = sha256_bytes(data)
    path = _compiler_run_path(binary, digest)
    if path != binary and not path.is_file():
        # Publish a complete image atomically. Another builder may publish
        # and start the identical image while we are writing our copy.
        with tempfile.TemporaryDirectory(dir=path.parent) as staging:
            tmp = Path(staging) / "compiler.tmp"
            tmp.write_bytes(data)
            try:
                tmp.rename(path)
            except FileExistsError:
                pass
    if sha256_bytes(path.read_bytes()) != digest:
        raise OSError(f"Compiler image changed before publication: {path}")
    _write_if_changed(lake_dir / ".zensin_exe_hash", f"{tcb_hash} {digest}\n")
    return path


def ensure_zensin_exe(lake_bin: Path, layout: ProjectLayout) -> Tuple[Optional[Path], Optional[str]]:
    """Resolve a compiler bound to both its Lean sources and executable contents."""
    tcb_hash = compute_lean_tcb_hash()
    local = _stamped_compiler(layout.lake_dir, tcb_hash)
    if local is not None:
        return local, None

    # Standalone clients may share a matching compiler, but never rebuild in
    # another project's Lake directory or update that project's stamp.
    repo_root = ZSC_PKG_DIR.parent
    if layout.is_standalone and _is_zensin_repo_root(repo_root):
        shared = _stamped_compiler(repo_root / "build" / "lean" / ".lake", tcb_hash)
        if shared is not None:
            try:
                probe = subprocess.run(
                    [str(lake_bin), "--version"], capture_output=True, timeout=10,
                )
                if probe.returncode != 0:
                    return None, f"Lean 4 `lake --version` exited {probe.returncode}."
            except (OSError, subprocess.TimeoutExpired) as exc:
                return None, f"Failed to execute Lean 4 kernel: {exc}"
            return shared, None

    ok, out = _invoke_lake_build(lake_bin, layout.lake_workspace_dir, ["zensin"])
    if not ok:
        return None, out
    if compute_lean_tcb_hash() != tcb_hash:
        return None, "Lean compiler sources changed during compilation. Rebuild with a stable source tree."
    for binary in _zensin_exe_candidates(layout.lake_dir):
        if binary.is_file():
            try:
                return _publish_compiler(binary, layout.lake_dir, tcb_hash), None
            except OSError as exc:
                return None, f"Failed to prepare the Lean compiler executable: {exc}"
    return None, f"`lake build zensin` exited 0 in {layout.lake_workspace_dir} but `zensin` binary was not found.\n{out}"


def emit_c_via_lean_checked(
    source_text: str,
    *,
    line_directives: bool = False,
    source_label: Optional[str] = None,
    workspace_hint: Optional[Path] = None,
) -> Tuple[Optional[str], Optional[str]]:
    """Emits Freestanding C11 directly from Lean 4 (`lake exe zensin emit-c-preview`),
    using `Zensin.Parser` -> `Zensin.Sema` -> `Zensin.CompileC.emitVerifiedC11`.
    Returns `(c_source, None)` on success or `(None, error_message)` if the Lean toolchain
    is unavailable or source fails Lean checking.
    """
    toolchain = find_lean_toolchain()
    if toolchain is None:
        return None, "Lean 4 kernel (lake/lean) not found on PATH or ~/.elan/bin."
    lake_bin, _ = toolchain
    anchor = workspace_hint if (workspace_hint is not None and workspace_hint.exists()) else ZSC_PKG_DIR.parent
    layout = resolve_project_layout(anchor, workspace_hint=workspace_hint)
    ensure_lake_workspace(layout)
    zensin_exe, err = ensure_zensin_exe(lake_bin, layout)
    if zensin_exe is None or err is not None:
        return None, err or "Failed to build Lean 4 `zensin` compiler binary."

    tmp_dir = layout.build_dir / "lean"
    tmp_dir.mkdir(parents=True, exist_ok=True)
    tmp_in = tmp_dir / f".preview_{os.getpid()}.zs"
    try:
        _write_if_changed(tmp_in, source_text)
        cmd = [
            str(zensin_exe),
            "emit-c-preview",
            str(tmp_in),
            "--project-root",
            str(layout.project_root),
        ]
        if line_directives:
            cmd.append("--line-directives")
        if source_label:
            norm_lbl = source_label.replace("\\", "/") if os.name == "nt" else source_label
            cmd.extend(["--source-label", norm_lbl])
        proc = subprocess.run(
            cmd,
            cwd=str(layout.lake_workspace_dir),
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            timeout=60,
        )
        if proc.returncode == 0 and proc.stdout.strip():
            return proc.stdout, None
        err_out = ((proc.stderr or "") + "\n" + (proc.stdout or "")).strip()
        return None, err_out or f"`zensin emit-c-preview` exited with status {proc.returncode}."
    except (OSError, subprocess.TimeoutExpired) as exc:
        return None, f"Failed to execute Lean 4 `zensin emit-c-preview`: {exc}"
    finally:
        try:
            if tmp_in.is_file():
                tmp_in.unlink()
        except OSError:
            pass


def emit_c_via_lean(
    source_text: str,
    *,
    line_directives: bool = False,
    source_label: Optional[str] = None,
    workspace_hint: Optional[Path] = None,
) -> Optional[str]:
    """Emits Freestanding C11 directly from Lean 4 (`lake exe zensin emit-c-preview`)."""
    c_out, _ = emit_c_via_lean_checked(
        source_text,
        line_directives=line_directives,
        source_label=source_label,
        workspace_hint=workspace_hint,
    )
    return c_out


def load_manifest(manifest_path: Path) -> Dict[str, Any]:
    if manifest_path.is_file():
        try:
            data = json.loads(manifest_path.read_text(encoding="utf-8"))
            if isinstance(data, dict) and data.get("schema_version") == MANIFEST_SCHEMA_VERSION:
                data.setdefault("modules", {})
                return data
        except (OSError, json.JSONDecodeError):
            pass
    return {
        "schema_version": MANIFEST_SCHEMA_VERSION,
        "compiler_hash": "",
        "lean_toolchain": _load_runtime_asset("lean-toolchain").strip(),
        "modules": {},
    }


def save_manifest(manifest_path: Path, data: Dict[str, Any]) -> None:
    manifest_path.parent.mkdir(parents=True, exist_ok=True)
    payload = (json.dumps(data, indent=2, sort_keys=True) + "\n").encode("utf-8")
    manifest_path.write_bytes(payload)


def _gate_olean_candidates(layout: ProjectLayout, module_name: str) -> List[Path]:
    gate_stem = f"{module_name}Gate.olean"
    return [
        layout.lake_dir / "lib" / "lean" / "Gate" / gate_stem,
        layout.lake_dir / "lib" / "Gate" / gate_stem,
        layout.lake_dir / "build" / "lib" / "lean" / "Gate" / gate_stem,
        layout.lake_dir / "build" / "lib" / "Gate" / gate_stem,
    ]


def _gate_olean_exists(layout: ProjectLayout, module_name: str) -> bool:
    return any(p.is_file() for p in _gate_olean_candidates(layout, module_name))


class QuarantineError(RuntimeError, OSError):
    """Raised when a stale or unverified native artifact cannot be deleted during quarantine."""


def _expected_target_rel_path(target_key: str, stem: str) -> Path:
    if target_key == "c":
        return Path("build") / "c" / f"{stem}.c"
    if target_key == "rs":
        return Path("build") / "rs" / f"{stem}.rs"
    if target_key == "py":
        return Path("build") / "py" / f"{stem}.py"
    if target_key == "audit":
        return Path("build") / "audit" / f"{stem}.audit.md"
    return Path("build") / target_key / f"{stem}.{target_key}"


def _remove_gate_oleans(layout: ProjectLayout, module_name: str) -> None:
    errors: List[str] = []
    for p in _gate_olean_candidates(layout, module_name):
        for ext in (".olean", ".olean.server", ".olean.private", ".ilean", ".trace"):
            cand = p.with_name(f"{module_name}Gate{ext}")
            if cand.exists() or cand.is_symlink():
                try:
                    cand.unlink()
                except OSError as exc:
                    if cand.exists() or cand.is_symlink():
                        errors.append(
                            f"Quarantine failed: unable to delete stale gate artifact '{cand}': {exc}"
                        )
    if errors:
        raise QuarantineError("\n".join(errors))


def _unlink_verified_outputs(layout: ProjectLayout, stem: str) -> bool:
    """Deletes `build/c/<stem>.c` and `build/rs/<stem>.rs` immediately.
    Raises `QuarantineError` if any native artifact exists and cannot be removed.
    """
    removed = False
    errors: List[str] = []
    for rel in (Path("c") / f"{stem}.c", Path("rs") / f"{stem}.rs"):
        target = layout.build_dir / rel
        if target.exists() or target.is_symlink():
            try:
                target.unlink()
                removed = True
            except OSError as exc:
                if target.exists() or target.is_symlink():
                    errors.append(
                        f"Quarantine failed: unable to delete stale native artifact '{target}': {exc}"
                    )
    if errors:
        raise QuarantineError("\n".join(errors))
    return removed


def compute_transitive_proof_closure(
    proof_file: Path,
    layout: ProjectLayout,
) -> Tuple[str, Tuple[str, ...], List[Tuple[int, str]]]:
    """Computes a composite SHA-256 over `proof_file` AND all transitively imported local
    workspace `.lean` helper modules, returning `(closure_sha256, local_dep_modules, dep_forbidden_tokens)`.
    Modifying or deleting any shared lemma file automatically changes `closure_sha256` and
    invalidates dependent modules' manifest caches.
    """
    resolved_primary = proof_file.resolve()
    search_bases = (
        layout.proofs_dir,
        layout.lake_workspace_dir,
        layout.project_root / "lean",
    )
    skip_pkgs = {"Std", "Init", "Lean", "Zensin", "Gen", "Gate"}

    visited_files: Dict[Path, str] = {}
    dep_modules: List[str] = []
    missing_imports: List[str] = []
    dep_forbidden: List[Tuple[int, str]] = []

    queue: List[Path] = [resolved_primary]
    while queue:
        cur = queue.pop(0)
        if cur in visited_files or not cur.is_file():
            continue
        raw = cur.read_text(encoding="utf-8")
        visited_files[cur] = sha256_text(raw)
        clean = strip_lean_comments(raw)
        if cur != resolved_primary:
            for line_no, line in enumerate(clean.splitlines(), start=1):
                for bad in ("sorry", "sorryAx", "admit", "axiom"):
                    if re.search(rf"\b{bad}\b", line):
                        dep_forbidden.append((line_no, bad))

        cur_imps, _ = strip_lean_import_decls(raw)
        for imp in cur_imps:
            imp_clean = imp.replace("«", "").replace("»", "")
            top_pkg = imp_clean.split(".", 1)[0]
            if top_pkg in skip_pkgs:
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
                if resolved_dep not in visited_files:
                    queue.append(resolved_dep)
            else:
                if imp not in missing_imports:
                    missing_imports.append(imp)

    # Fast single-file preservation when zero local dependencies exist; composite hash otherwise
    if len(visited_files) == 1 and not missing_imports:
        return visited_files[resolved_primary], (), []

    h = hashlib.sha256()
    for fpath in sorted(visited_files.keys(), key=lambda p: _rel_posix(p, layout.project_root)):
        rel_key = _rel_posix(fpath, layout.project_root)
        h.update(f"file:{rel_key}:{visited_files[fpath]}\n".encode("utf-8"))
    for miss in sorted(missing_imports):
        h.update(f"missing:{miss}\n".encode("utf-8"))
    return h.hexdigest(), tuple(dep_modules), dep_forbidden


def _extract_zs_header_imports(raw_zs: str) -> List[str]:
    """Extracts leading `import <ident>` module identifiers even if a downstream function body
    currently contains an unsaved syntax error.
    """
    imports: List[str] = []
    try:
        toks = tokenize(raw_zs)
        idx = 0
        while idx < len(toks):
            if toks[idx].kind == "NL":
                idx += 1
                continue
            if toks[idx].kind == "import":
                if idx + 1 < len(toks) and toks[idx + 1].kind == "IDENT":
                    mod_id = toks[idx + 1].value
                    if mod_id not in imports:
                        imports.append(mod_id)
                    idx += 2
                    continue
            break
        return imports
    except LexError:
        for m in re.finditer(r"(?m)^\s*import\s+([A-Za-z_][A-Za-z0-9_]*)\b", raw_zs):
            if m.group(1) not in imports:
                imports.append(m.group(1))
        return imports


def compute_transitive_zs_closure(
    source_path: Path,
    layout: ProjectLayout,
    *,
    source_text_override: Optional[str] = None,
) -> Tuple[str, Tuple[Path, ...], Tuple[str, ...]]:
    """Computes a composite SHA-256 over `source_path` AND all transitively imported `.zs` files
    (matching Lean `Zensin.CLI.computeZsClosureSha256` byte-for-byte), returning
    `(closure_sha256, transitive_dep_paths, missing_imports)`.
    """
    resolved_primary = source_path.resolve()
    primary_cid = _canonical_source_id(resolved_primary)
    if source_text_override is not None:
        raw_primary = source_text_override
    elif resolved_primary.is_file():
        raw_primary = resolved_primary.read_text(encoding="utf-8")
    else:
        return "", (), ()

    if resolved_primary.suffix.lower() == ".zsg":
        try:
            eff_primary = grow_source(raw_primary)
        except GrowError:
            eff_primary = raw_primary
    else:
        eff_primary = raw_primary

    visited_hashes: Dict[str, Tuple[Path, str]] = {
        primary_cid: (resolved_primary, sha256_text(raw_primary))
    }
    dep_paths: List[Path] = []
    missing_imports: List[str] = []

    queue: List[Tuple[Path, str]] = [(resolved_primary, eff_primary)]
    while queue:
        cur_path, cur_text = queue.pop(0)
        for imp_name in _extract_zs_header_imports(cur_text):
            dep_p = resolve_zs_import_path(
                imp_name,
                importer_path=cur_path,
                project_root=layout.project_root,
            )
            if dep_p is None:
                if imp_name not in missing_imports:
                    missing_imports.append(imp_name)
                continue
            dep_cid = _canonical_source_id(dep_p)
            if dep_cid not in visited_hashes:
                dep_raw = dep_p.read_text(encoding="utf-8")
                visited_hashes[dep_cid] = (dep_p, sha256_text(dep_raw))
                dep_paths.append(dep_p)
                queue.append((dep_p, dep_raw))

    if len(visited_hashes) == 1 and not missing_imports:
        return visited_hashes[primary_cid][1], (), ()

    h = hashlib.sha256()
    sorted_entries = sorted(
        visited_hashes.values(),
        key=lambda item: _rel_posix(item[0], layout.project_root),
    )
    for fpath, fsha in sorted_entries:
        rel_key = _rel_posix(fpath, layout.project_root)
        h.update(f"file:{rel_key}:{fsha}\n".encode("utf-8"))
    for miss in sorted(missing_imports):
        h.update(f"missing:{miss}\n".encode("utf-8"))
    return h.hexdigest(), tuple(dep_paths), tuple(missing_imports)


def compute_transitive_module_proof_closure(
    source_path: Path,
    layout: ProjectLayout,
    *,
    dep_zs_paths: Sequence[Path] = (),
) -> Tuple[Optional[str], Tuple[str, ...], List[Tuple[int, str]]]:
    """Computes the transitive proof closure hash across `source_path`'s own `proofs/<Mod>.lean`
    AND every imported `.zs` dependency's `proofs/<Dep>.lean` (plus all transitive Lean helpers).
    """
    resolved_src = source_path.resolve()
    mod_name = to_lean_module_name(resolved_src.stem)
    primary_proof = layout.proofs_dir / f"{mod_name}.lean"

    if not dep_zs_paths:
        if not primary_proof.is_file():
            return None, (), []
        return compute_transitive_proof_closure(primary_proof, layout)

    all_zs = [resolved_src] + [p.resolve() for p in dep_zs_paths]
    per_mod_shas: List[Tuple[str, Optional[str]]] = []
    merged_dep_mods: List[str] = []
    merged_forbidden: List[Tuple[int, str]] = []
    any_proof_exists = False

    for zp in all_zs:
        mname = to_lean_module_name(zp.stem)
        pf = layout.proofs_dir / f"{mname}.lean"
        if pf.is_file():
            any_proof_exists = True
            psha, dmods, dforb = compute_transitive_proof_closure(pf, layout)
            per_mod_shas.append((mname, psha))
            for dm in dmods:
                if dm not in merged_dep_mods:
                    merged_dep_mods.append(dm)
            if zp != resolved_src:
                # Also scan the imported `.zs` module's primary proof file for forbidden tokens!
                _ns, _ov, _thms, pforb = _inspect_authored_proof_file(pf, set())
                merged_forbidden.extend(pforb)
            merged_forbidden.extend(dforb)
        else:
            per_mod_shas.append((mname, None))

    if not any_proof_exists:
        return None, (), []

    if len(per_mod_shas) == 1 and per_mod_shas[0][1] is not None:
        return per_mod_shas[0][1], tuple(merged_dep_mods), merged_forbidden

    h = hashlib.sha256()
    for mname, psha in sorted(per_mod_shas, key=lambda kv: kv[0]):
        h.update(f"proof:{mname}:{psha or 'none'}\n".encode("utf-8"))
    return h.hexdigest(), tuple(merged_dep_mods), merged_forbidden


def quarantine_if_dirty(
    source_path: Path,
    *,
    source_text_override: Optional[str] = None,
    force_quarantine: bool = False,
    workspace_hint: Optional[Path] = None,
) -> bool:
    """Checks `source_path` (or `source_text_override`), all transitively imported `.zs` files,
    and optional `proofs/<Module>.lean` (including all transitive proof & imported-module proof
    dependencies) against `build/manifest.json`.
    If hashes differ or `force_quarantine=True`, immediately unlinks `build/c/<stem>.c`
    and `build/rs/<stem>.rs` and marks the module unverified.
    """
    resolved_src = source_path.resolve()
    layout = resolve_project_layout(resolved_src, workspace_hint=workspace_hint)
    stem = resolved_src.stem
    mod_name = to_lean_module_name(stem)
    manifest = load_manifest(layout.manifest_path)
    entry = manifest.get("modules", {}).get(mod_name)

    if source_text_override is not None or resolved_src.is_file():
        src_sha, dep_zs_paths, _ = compute_transitive_zs_closure(
            resolved_src,
            layout,
            source_text_override=source_text_override,
        )
    else:
        src_sha = ""
        dep_zs_paths = ()

    proof_sha, _, _ = compute_transitive_module_proof_closure(
        resolved_src,
        layout,
        dep_zs_paths=dep_zs_paths,
    )
    comp_hash = compute_compiler_hash()
    rel_src = _rel_posix(resolved_src, layout.project_root)

    dirty = (
        force_quarantine
        or entry is None
        or not entry.get("verified", False)
        or entry.get("compiler_hash") != comp_hash
        or entry.get("source_path") != rel_src
        or entry.get("source_sha256") != src_sha
        or entry.get("proof_sha256") != proof_sha
    )

    if not dirty and entry is not None:
        # Also verify emitted `.c` / `.rs` on disk match expected stem paths and were not hand-edited!
        for tkey in ("c", "rs"):
            tinfo = entry.get("emitted_targets", {}).get(tkey)
            if tinfo:
                expected_rel = _expected_target_rel_path(tkey, stem).as_posix()
                tpath = layout.project_root / tinfo["path"]
                if (
                    tinfo.get("path") != expected_rel
                    or (tpath.is_file() and sha256_file(tpath) != tinfo.get("sha256"))
                ):
                    dirty = True
                    break

    if not dirty:
        return False

    stems_to_unlink: List[str] = [stem]
    if isinstance(entry, dict) and entry.get("source_path"):
        prev_stem = Path(str(entry["source_path"])).stem
        if prev_stem and prev_stem not in stems_to_unlink:
            stems_to_unlink.append(prev_stem)

    unlink_errors: List[str] = []
    unlinked = False
    for st in stems_to_unlink:
        try:
            unlinked = _unlink_verified_outputs(layout, st) or unlinked
        except QuarantineError as exc:
            unlink_errors.append(str(exc))

    if entry is not None and (entry.get("verified") or unlinked or unlink_errors):
        entry["verified"] = False
        entry["status"] = "quarantined"
        entry["emitted_targets"] = {
            k: v for k, v in entry.get("emitted_targets", {}).items() if k not in ("c", "rs")
        }
        save_manifest(layout.manifest_path, manifest)

    if unlink_errors:
        raise QuarantineError("\n".join(unlink_errors))
    return True


def _inspect_authored_proof_file(
    proof_path: Path,
    known_ob_ids: Set[str],
) -> Tuple[Tuple[str, ...], List[str], List[str], List[Tuple[int, str]]]:
    """Extracts `(namespaces, custom_override_ob_ids, authored_theorem_names, forbidden_tokens)`
    from `proofs/<Module>.lean`.
    """
    raw = proof_path.read_text(encoding="utf-8")
    clean = strip_lean_comments(raw)

    forbidden: List[Tuple[int, str]] = []
    for line_no, line in enumerate(clean.splitlines(), start=1):
        for bad in ("sorry", "sorryAx", "admit", "axiom"):
            if re.search(rf"\b{bad}\b", line):
                forbidden.append((line_no, bad))

    namespaces = tuple(dict.fromkeys(re.findall(r"(?m)^\s*namespace\s+([A-Za-z0-9_.]+)", clean)))

    custom_overrides: List[str] = []
    authored_theorems: List[str] = []
    for m in re.finditer(
        r"(?m)^\s*(?:@\[[^\]]+\]\s*)*(?P<priv>private\s+)?(?:(?:public|protected|noncomputable)\s+)*(?:theorem|lemma)\s+(?P<name>[A-Za-z0-9_']+)\b",
        clean,
    ):
        tname = m.group("name")
        if tname.endswith("_proof") and tname[: -len("_proof")] in known_ob_ids:
            ob_id = tname[: -len("_proof")]
            if ob_id not in custom_overrides:
                custom_overrides.append(ob_id)
        elif not m.group("priv"):
            if tname not in authored_theorems:
                authored_theorems.append(tname)

    return namespaces, custom_overrides, authored_theorems, forbidden


def _map_gate_errors_to_obligations(gate_text: str, gate_path: Path, lake_output: str) -> List[str]:
    """Maps Lean compiler error line numbers in `Gate/<Module>Gate.lean` back to obligation IDs."""
    # Index line intervals of `theorem <ob_id>_gate` inside `gate_text`
    lines = gate_text.splitlines()
    ob_ranges: List[Tuple[int, int, str]] = []
    cur_ob: Optional[str] = None
    cur_start = 1
    for idx, line in enumerate(lines, start=1):
        m = re.match(r"^\s*theorem\s+([A-Za-z0-9_]+_ob_\d+)_gate\b", line)
        if m:
            if cur_ob is not None:
                ob_ranges.append((cur_start, idx - 1, cur_ob))
            cur_ob = m.group(1)
            cur_start = max(1, idx - 2)
        elif re.match(r"^\s*theorem\s+verified_module\b", line):
            if cur_ob is not None:
                ob_ranges.append((cur_start, idx - 1, cur_ob))
                cur_ob = None
    if cur_ob is not None:
        ob_ranges.append((cur_start, len(lines), cur_ob))

    failed: List[str] = []
    gate_fname = gate_path.name
    for m in re.finditer(rf"{re.escape(gate_fname)}:(\d+):(\d+):\s*error:", lake_output):
        err_line = int(m.group(1))
        for lo, hi, ob_id in ob_ranges:
            if lo <= err_line <= hi and ob_id not in failed:
                failed.append(ob_id)

    # Also match custom proof override errors in `proofs/<Module>.lean` mentioning `<ob_id>_proof`
    for m in re.finditer(r"\b([A-Za-z0-9_]+_ob_\d+)_proof\b", lake_output):
        ob_id = m.group(1)
        if ob_id not in failed:
            failed.append(ob_id)
    return failed


def _rel_posix(path: Path, root: Path) -> str:
    try:
        return path.resolve().relative_to(root.resolve()).as_posix()
    except ValueError:
        return path.resolve().as_posix()


def discover_default_sources(root_dir: Path) -> List[Path]:
    """Discovers `.zs` modules when `zsc build` is invoked without explicit file arguments."""
    resolved = root_dir.resolve()
    if _is_zensin_repo_root(resolved):
        sources = [
            p
            for p in sorted((resolved / "examples").glob("*.zs"))
            if p.name != "cve_wraparound_demo.zs"
        ]
        dogfood = resolved / "editors" / "vscode-zensin" / "lsp_tokens.zs"
        if dogfood.is_file():
            sources.append(dogfood)
        return sources

    src_dir = resolved / "src"
    if src_dir.is_dir():
        found = sorted(src_dir.rglob("*.zs"))
        if found:
            return found
    ex_dir = resolved / "examples"
    if ex_dir.is_dir():
        found = sorted(ex_dir.rglob("*.zs"))
        if found:
            return found
    return sorted(resolved.glob("*.zs"))


def _normalize_platform_path_str(raw_path: str, *, is_windows: Optional[bool] = None) -> str:
    """Normalizes path separators and drive-letter casing ONLY on Windows (`is_windows=True`).
    On POSIX (`is_windows=False`), literal backslashes are valid filename characters and are
    preserved verbatim without conflating `a\\b.zs` and `a/b.zs`.
    """
    win = (os.name == "nt") if is_windows is None else is_windows
    if not win:
        return raw_path
    rp = raw_path.replace("\\", "/")
    if len(rp) >= 3 and rp[1:3] == ":/" and "a" <= rp[0] <= "z":
        return rp[0].upper() + rp[1:]
    return rp


def _canonical_source_id(p: Path) -> str:
    """Case-preserving physical file identity (`os.path.realpath` / `GetFinalPathNameByHandleW`).
    Never lowercases file or directory components and only normalizes `\\` separators on Windows.
    """
    return _normalize_platform_path_str(str(p.resolve()))


def expand_source_inputs(inputs: Sequence[Path], cwd: Path) -> List[Path]:
    if not inputs:
        return discover_default_sources(cwd)
    out: List[Path] = []
    seen: Set[str] = set()
    for p in inputs:
        rp = p.resolve()
        if rp.is_dir():
            cands = discover_default_sources(rp)
            if not cands:
                cands = sorted(rp.rglob("*.zs"))
            for c in cands:
                rc = c.resolve()
                cid = _canonical_source_id(rc)
                if cid not in seen:
                    seen.add(cid)
                    out.append(rc)
        else:
            cid = _canonical_source_id(rp)
            if cid not in seen:
                seen.add(cid)
                out.append(rp)
    return out


def _format_audit_markdown(
    res: ModuleBuildResult,
    base_summary_text: str,
    rel_source: str,
) -> str:
    status_badge = (
        "PASSED — LEAN 4 KERNEL VERIFIED"
        if res.verified
        else "LOCKED / QUARANTINED — FAILED PROOF GATE"
    )
    lines: List[str] = [
        f"# Zensin Audit Surface Certificate: `{rel_source}`",
        "",
        f"- **Module:** `{res.module_name}` (`{res.gate_module}`)",
        f"- **Source SHA-256:** `{res.source_sha256}`",
        f"- **Authored Proof File:** `{res.proof_path.as_posix() if res.proof_path else '(none — 100% auto-discharged)'}`",
        f"- **Gate Verdict:** **{status_badge}**",
        f"- **Obligations Discharged:** `{res.obligations_total}` (`{len(res.custom_overrides)}` custom override(s))",
        f"- **Authored Domain Theorems:** `{', '.join(res.authored_theorems) if res.authored_theorems else '(none)'}`",
        f"- **Verified Kernel Axioms (`Zensin.AxiomAudit`):** `{', '.join(res.verified_axioms) if res.verified_axioms else '(pure kernel term — 0 axioms)'}`",
        "",
        "## Compiler Audit Surface",
        "",
        "```text",
        base_summary_text.rstrip(),
        "```",
        "",
    ]
    return "\n".join(lines)


def build_project(
    sources: Sequence[Path],
    *,
    targets: Tuple[str, ...] = ("c", "rs", "py", "audit"),
    line_directives: bool = True,
    ffi_c_rust: bool = False,
    force: bool = False,
    workspace_hint: Optional[Path] = None,
) -> BuildSummary:
    """Builds one or more `.zs` (or `.zsg`) modules, automatically partitioning sources across
    distinct `ProjectLayout` workspaces so mixed-project invocations never share or cross-pollute
    a single `build/` directory.
    """
    if not sources:
        raise ValueError("No `.zs` source files found to build.")

    all_resolved = [p.resolve() for p in sources]
    groups: Dict[Path, Tuple[ProjectLayout, List[Path], Set[str]]] = {}
    for sp in all_resolved:
        sp_layout = resolve_project_layout(sp, workspace_hint=workspace_hint)
        root_key = sp_layout.project_root
        if root_key not in groups:
            groups[root_key] = (sp_layout, [], set())
        cid = _canonical_source_id(sp)
        if cid not in groups[root_key][2]:
            groups[root_key][2].add(cid)
            groups[root_key][1].append(sp)

    results_by_cid: Dict[str, ModuleBuildResult] = {}
    ordered_layouts: List[ProjectLayout] = []
    for _root_key, (grp_layout, grp_sources, _grp_cids) in groups.items():
        ordered_layouts.append(grp_layout)
        grp_results = _build_single_layout_group(
            grp_layout,
            grp_sources,
            targets=targets,
            line_directives=line_directives,
            ffi_c_rust=ffi_c_rust,
            force=force,
        )
        for sp, mres in zip(grp_sources, grp_results):
            results_by_cid[_canonical_source_id(sp)] = mres

    ordered_results = [results_by_cid[_canonical_source_id(sp)] for sp in all_resolved]
    return BuildSummary(
        layout=ordered_layouts[0],
        results=ordered_results,
        layouts=tuple(ordered_layouts),
    )


def _quarantine_colliding_sources_in_manifest(
    layout: ProjectLayout,
    manifest: Dict[str, Any],
    colliding_paths: Sequence[Path],
) -> None:
    """Unlinks native outputs AND invalidates `manifest.json` entries (`verified = False`,
    `status = "quarantined"`, `emitted_targets = {}`) for all colliding source files before
    raising a collision error, ensuring `manifest.json` never retains `verified: true` for
    deleted artifacts.
    """
    stems_to_unlink: List[str] = []
    target_mod_lowers = {to_lean_module_name(cp.stem).lower() for cp in colliding_paths}
    target_stem_lowers = {cp.stem.lower() for cp in colliding_paths}
    for cp in colliding_paths:
        if cp.stem not in stems_to_unlink:
            stems_to_unlink.append(cp.stem)

    manifest_dirty = False
    modules_map = manifest.setdefault("modules", {})
    for existing_mod, existing_entry in list(modules_map.items()):
        if not isinstance(existing_entry, dict):
            continue
        rec_src = str(existing_entry.get("source_path") or "")
        rec_stem = Path(rec_src).stem if rec_src else ""
        if (
            existing_mod.lower() in target_mod_lowers
            or (rec_stem and rec_stem.lower() in target_stem_lowers)
        ):
            if rec_stem and rec_stem not in stems_to_unlink:
                stems_to_unlink.append(rec_stem)
            if (
                existing_entry.get("verified")
                or existing_entry.get("status") != "quarantined"
                or existing_entry.get("emitted_targets")
            ):
                existing_entry["verified"] = False
                existing_entry["status"] = "quarantined"
                existing_entry["emitted_targets"] = {}
                manifest_dirty = True

    unlink_errors: List[str] = []
    for st in stems_to_unlink:
        try:
            _unlink_verified_outputs(layout, st)
        except QuarantineError as exc:
            unlink_errors.append(str(exc))

    if manifest_dirty or layout.manifest_path.is_file():
        save_manifest(layout.manifest_path, manifest)

    if unlink_errors:
        raise QuarantineError("\n".join(unlink_errors))


def _build_single_layout_group(
    layout: ProjectLayout,
    resolved_sources: Sequence[Path],
    *,
    targets: Tuple[str, ...] = ("c", "rs", "py", "audit"),
    line_directives: bool = True,
    ffi_c_rust: bool = False,
    force: bool = False,
) -> List[ModuleBuildResult]:
    """Builds modules belonging to a single resolved `ProjectLayout`."""
    ensure_lake_workspace(layout)

    manifest = load_manifest(layout.manifest_path)
    comp_hash = compute_compiler_hash()
    toolchain_str = _load_runtime_asset("lean-toolchain").strip()
    target_set = set(targets)

    # Invalidate & quarantine ANY module in `manifest.json` built with an older `compiler_hash`,
    # even during partial `zsc build <single_file.zs>` invocations!
    stale_compiler_invalidated = False
    stale_unlink_errors: List[str] = []
    for existing_mod, existing_entry in list(manifest.get("modules", {}).items()):
        if isinstance(existing_entry, dict) and existing_entry.get("compiler_hash") != comp_hash:
            src_rel = existing_entry.get("source_path") or existing_mod
            existing_stem = Path(src_rel).stem
            if existing_entry.get("verified") or existing_entry.get("emitted_targets"):
                existing_entry["verified"] = False
                existing_entry["status"] = "quarantined"
                existing_entry["emitted_targets"] = {}
                stale_compiler_invalidated = True
            try:
                _unlink_verified_outputs(layout, existing_stem)
            except QuarantineError as qexc:
                stale_unlink_errors.append(str(qexc))
                stale_compiler_invalidated = True
    if stale_compiler_invalidated:
        save_manifest(layout.manifest_path, manifest)
    if stale_unlink_errors:
        raise QuarantineError("\n".join(stale_unlink_errors))

    # Detect duplicate module names or case-insensitive stem/module collisions within the same project build
    seen_mods: Dict[str, Path] = {}
    seen_mods_lower: Dict[str, Tuple[str, Path]] = {}
    seen_stems: Dict[str, Path] = {}
    for sp in resolved_sources:
        sp_cid = _canonical_source_id(sp)
        mname = to_lean_module_name(sp.stem)
        if mname in seen_mods and _canonical_source_id(seen_mods[mname]) != sp_cid:
            _quarantine_colliding_sources_in_manifest(layout, manifest, [seen_mods[mname], sp])
            raise ValueError(
                f"Module name collision '{mname}' between '{seen_mods[mname]}' and '{sp}'."
            )
        low_stem = sp.stem.lower()
        if low_stem in seen_stems and _canonical_source_id(seen_stems[low_stem]) != sp_cid:
            _quarantine_colliding_sources_in_manifest(layout, manifest, [seen_stems[low_stem], sp])
            raise ValueError(
                f"Output stem collision '{sp.stem}' between '{seen_stems[low_stem]}' and '{sp}'."
            )
        low_mod = mname.lower()
        if low_mod in seen_mods_lower and _canonical_source_id(seen_mods_lower[low_mod][1]) != sp_cid:
            prev_mod, prev_sp = seen_mods_lower[low_mod]
            _quarantine_colliding_sources_in_manifest(layout, manifest, [prev_sp, sp])
            raise ValueError(
                f"Case-insensitive module name collision ('{prev_mod}' vs '{mname}') between '{prev_sp}' and '{sp}'."
            )
        seen_mods[mname] = sp
        seen_mods_lower[low_mod] = (mname, sp)
        seen_stems[low_stem] = sp

    results_by_mod: Dict[str, ModuleBuildResult] = {}
    dirty_queue: List[Tuple[ModuleBuildResult, str, str]] = []  # (res, staged_zs_path, rel_src)

    for sp in resolved_sources:
        stem = sp.stem
        mod_name = to_lean_module_name(stem)
        gate_mod = f"Gate.{mod_name}Gate"
        gen_lean_path = layout.gen_dir / f"{mod_name}.lean"
        gate_lean_path = layout.gate_dir / f"{mod_name}Gate.lean"
        proof_cand = layout.proofs_dir / f"{mod_name}.lean"
        has_proof = proof_cand.is_file()
        proof_path = proof_cand if has_proof else None
        rel_src = _rel_posix(sp, layout.project_root)
        prev = manifest.get("modules", {}).get(mod_name)

        if not sp.is_file():
            manifest.setdefault("modules", {})[mod_name] = {
                "source_path": rel_src,
                "source_sha256": "",
                "proof_path": _rel_posix(proof_cand, layout.project_root) if has_proof else None,
                "proof_sha256": None,
                "gate_module": gate_mod,
                "verified": False,
                "status": "quarantined",
                "emitted_targets": {},
            }
            save_manifest(layout.manifest_path, manifest)
            _unlink_verified_outputs(layout, stem)
            if isinstance(prev, dict) and prev.get("source_path"):
                prev_stem = Path(str(prev["source_path"])).stem
                if prev_stem and prev_stem != stem:
                    _unlink_verified_outputs(layout, prev_stem)
            results_by_mod[mod_name] = ModuleBuildResult(
                module_name=mod_name,
                stem=stem,
                source_path=sp,
                source_sha256="",
                proof_path=proof_path,
                proof_sha256=None,
                gen_lean_path=gen_lean_path,
                gate_lean_path=gate_lean_path,
                gate_module=gate_mod,
                verified=False,
                quarantined=True,
                error_message=f"Source file not found: {sp}",
            )
            continue

        raw_src = sp.read_text(encoding="utf-8")
        src_sha, dep_zs_paths, _missing_zs = compute_transitive_zs_closure(sp, layout)

        # Also validate every transitively imported `.zs` file against module-name & stem collisions!
        for dep_sp in dep_zs_paths:
            dep_cid = _canonical_source_id(dep_sp)
            dmname = to_lean_module_name(dep_sp.stem)
            if dmname in seen_mods and _canonical_source_id(seen_mods[dmname]) != dep_cid:
                _quarantine_colliding_sources_in_manifest(layout, manifest, [seen_mods[dmname], dep_sp, sp])
                raise ValueError(
                    f"Module name collision '{dmname}' between '{seen_mods[dmname]}' and '{dep_sp}'."
                )
            dlow_stem = dep_sp.stem.lower()
            if dlow_stem in seen_stems and _canonical_source_id(seen_stems[dlow_stem]) != dep_cid:
                _quarantine_colliding_sources_in_manifest(layout, manifest, [seen_stems[dlow_stem], dep_sp, sp])
                raise ValueError(
                    f"Output stem collision '{dep_sp.stem}' between '{seen_stems[dlow_stem]}' and '{dep_sp}'."
                )
            dlow_mod = dmname.lower()
            if dlow_mod in seen_mods_lower and _canonical_source_id(seen_mods_lower[dlow_mod][1]) != dep_cid:
                prev_mod, prev_sp = seen_mods_lower[dlow_mod]
                _quarantine_colliding_sources_in_manifest(layout, manifest, [prev_sp, dep_sp, sp])
                raise ValueError(
                    f"Case-insensitive module name collision ('{prev_mod}' vs '{dmname}') between '{prev_sp}' and '{dep_sp}'."
                )
            seen_mods[dmname] = dep_sp
            seen_mods_lower[dlow_mod] = (dmname, dep_sp)
            seen_stems[dlow_stem] = dep_sp

        proof_sha, proof_dep_mods, proof_dep_forbidden = compute_transitive_module_proof_closure(
            sp,
            layout,
            dep_zs_paths=dep_zs_paths,
        )

        # 1. Check cache hit BEFORE touching outputs (strictly binding source_path, transitive .zs & proof closures, compiler_hash & ABI flags!)
        is_cached = (
            not force
            and prev is not None
            and prev.get("verified") is True
            and prev.get("compiler_hash") == comp_hash
            and prev.get("source_path") == rel_src
            and prev.get("source_sha256") == src_sha
            and prev.get("proof_sha256") == proof_sha
            and prev.get("line_directives") == line_directives
            and prev.get("ffi_c_rust") == ffi_c_rust
            and gen_lean_path.is_file()
            and gate_lean_path.is_file()
            and _gate_olean_exists(layout, mod_name)
            and all(
                _gate_olean_exists(layout, to_lean_module_name(dp.stem))
                for dp in dep_zs_paths
            )
        )
        if is_cached and prev is not None:
            emitted_prev = prev.get("emitted_targets", {})
            cached_paths: Dict[str, Path] = {}
            for tk in target_set:
                tinfo = emitted_prev.get(tk)
                expected_rel = _expected_target_rel_path(tk, stem).as_posix()
                if not tinfo or tinfo.get("path") != expected_rel:
                    is_cached = False
                    break
                tp = layout.project_root / tinfo["path"]
                if not tp.is_file() or sha256_file(tp) != tinfo.get("sha256"):
                    is_cached = False
                    break
                cached_paths[tk] = tp
            if is_cached:
                results_by_mod[mod_name] = ModuleBuildResult(
                    module_name=mod_name,
                    stem=stem,
                    source_path=sp,
                    source_sha256=src_sha,
                    proof_path=proof_path,
                    proof_sha256=proof_sha,
                    gen_lean_path=gen_lean_path,
                    gate_lean_path=gate_lean_path,
                    gate_module=gate_mod,
                    verified=True,
                    cache_hit=True,
                    obligations_total=int(prev.get("obligations_total", 0)),
                    custom_overrides=list(prev.get("custom_overrides", [])),
                    authored_theorems=list(prev.get("authored_theorems", [])),
                    verified_axioms=list(prev.get("verified_axioms", [])),
                    emitted_targets=cached_paths,
                )
                continue

        # 2. HARD QUARANTINE: persist quarantined manifest entry FIRST, then delete `build/c/<stem>.c`
        #    and `build/rs/<stem>.rs` (plus any previous stem recorded under `mod_name` on rename/collision!)
        manifest.setdefault("modules", {})[mod_name] = {
            "source_path": rel_src,
            "source_sha256": src_sha,
            "proof_path": _rel_posix(proof_cand, layout.project_root) if has_proof else None,
            "proof_sha256": proof_sha,
            "gate_module": gate_mod,
            "verified": False,
            "status": "quarantined",
            "emitted_targets": {},
        }
        save_manifest(layout.manifest_path, manifest)

        was_unlinked = _unlink_verified_outputs(layout, stem)
        if isinstance(prev, dict) and prev.get("source_path"):
            prev_stem = Path(str(prev["source_path"])).stem
            if prev_stem and prev_stem != stem:
                was_unlinked = _unlink_verified_outputs(layout, prev_stem) or was_unlinked

        # 3. Stage `.zs` input for Lean-hosted `lake exe zensin build` (expanding `.zsg` macros if needed)
        stage_input_path = sp
        if sp.suffix.lower() == ".zsg":
            try:
                zs_text = grow_source(raw_src)
            except GrowError as exc:
                results_by_mod[mod_name] = ModuleBuildResult(
                    module_name=mod_name,
                    stem=stem,
                    source_path=sp,
                    source_sha256=src_sha,
                    proof_path=proof_path,
                    proof_sha256=proof_sha,
                    gen_lean_path=gen_lean_path,
                    gate_lean_path=gate_lean_path,
                    gate_module=gate_mod,
                    verified=False,
                    quarantined=True,
                    error_message=str(exc),
                )
                continue
            stage_dir = layout.build_dir / "lean" / ".zsg_stage"
            stage_dir.mkdir(parents=True, exist_ok=True)
            stage_input_path = stage_dir / f"{stem}.zs"
            _write_if_changed(stage_input_path, zs_text)

        res = ModuleBuildResult(
            module_name=mod_name,
            stem=stem,
            source_path=sp,
            source_sha256=src_sha,
            proof_path=proof_path,
            proof_sha256=proof_sha,
            gen_lean_path=gen_lean_path,
            gate_lean_path=gate_lean_path,
            gate_module=gate_mod,
            verified=False,
            quarantined=was_unlinked,
            forbidden_tokens=list(proof_dep_forbidden),
        )
        results_by_mod[mod_name] = res
        dirty_queue.append((res, str(stage_input_path), rel_src))

    # 4. Delegate entire TCB build (parse -> sema -> Gen/Gate -> Lean 4 kernel -> C11 emit)
    #    directly to the Lean 4 `zensin` binary (`lake exe zensin build`)!
    if dirty_queue:
        current_proof_roots = (
            sorted(p.stem for p in layout.proofs_dir.glob("*.lean"))
            if layout.proofs_dir.is_dir()
            else []
        )
        need_reconfig = manifest.get("proof_roots") != current_proof_roots
        manifest["proof_roots"] = current_proof_roots
        if need_reconfig:
            import shutil

            for cfg_dir in (
                layout.lake_workspace_dir / ".lake" / "config",
                layout.lake_dir / "config",
            ):
                if cfg_dir.is_dir():
                    shutil.rmtree(cfg_dir, ignore_errors=True)

        toolchain = find_lean_toolchain()
        if toolchain is None:
            for res, _, _ in dirty_queue:
                res.error_message = "Lean 4 kernel (lake/lean) not found on PATH or ~/.elan/bin."
        else:
            lake_bin, _ = toolchain
            zensin_exe, exe_err = ensure_zensin_exe(lake_bin, layout)
            if zensin_exe is None:
                for res, _, _ in dirty_queue:
                    res.quarantined = True
                    res.error_message = (
                        f"Could not prepare the Lean compiler for {res.gate_module}:\n{exe_err}"
                    )
            else:
                json_out_path = layout.build_dir / "lean" / f".zensin_build_{os.getpid()}.json"
                if json_out_path.is_file():
                    try:
                        json_out_path.unlink()
                    except OSError:
                        pass

                cmd: List[str] = [str(zensin_exe), "build"]
                for _, st_path, rel_lbl in dirty_queue:
                    cmd.append(st_path)
                    cmd.extend(["--source-label", rel_lbl])
                cmd.extend(
                    [
                        "--project-root",
                        str(layout.project_root),
                        "--workspace",
                        str(layout.lake_workspace_dir),
                        "--build-dir",
                        str(layout.build_dir),
                        "--proofs-dir",
                        str(layout.proofs_dir),
                        "--lake",
                        str(lake_bin),
                        "--json-out",
                        str(json_out_path),
                    ]
                )
                if not line_directives:
                    cmd.append("--no-line-directives")
                if "c" not in target_set:
                    cmd.append("--no-emit-c")
                if need_reconfig:
                    cmd.append("--reconfigure")

                try:
                    proc = subprocess.run(
                        cmd,
                        cwd=str(layout.lake_workspace_dir),
                        capture_output=True,
                        text=True,
                        encoding="utf-8",
                        errors="replace",
                        timeout=300,
                    )
                    cli_out = ((proc.stdout or "") + "\n" + (proc.stderr or "")).strip()
                except (subprocess.TimeoutExpired, OSError) as exc:
                    cli_out = f"Failed to execute Lean 4 `zensin` compiler: {exc}"

                lean_results: Dict[str, Dict[str, Any]] = {}
                if json_out_path.is_file():
                    try:
                        payload = json.loads(json_out_path.read_text(encoding="utf-8"))
                        for item in payload.get("results", []):
                            if isinstance(item, dict) and "module_name" in item:
                                lean_results[str(item["module_name"])] = item
                    except (OSError, json.JSONDecodeError):
                        pass
                    finally:
                        try:
                            json_out_path.unlink()
                        except OSError:
                            pass

                for res, st_path, rel_lbl in dirty_queue:
                    item = lean_results.get(res.module_name)
                    if item is None:
                        _unlink_verified_outputs(layout, res.stem)
                        res.verified = False
                        res.quarantined = True
                        res.error_message = (
                            f"Lean 4 `zensin` compiler did not return verdict for {res.module_name}:\n{cli_out}"
                        )
                        continue

                    res.obligations_total = int(item.get("obligations_total", 0))
                    res.custom_overrides = list(item.get("custom_overrides", []))
                    res.authored_theorems = list(item.get("authored_theorems", []))
                    res.verified_axioms = list(item.get("verified_axioms", []))
                    res.unauthorized_axioms = list(item.get("unauthorized_axioms", []))
                    raw_forb = item.get("forbidden_tokens", [])
                    res.forbidden_tokens = [
                        (int(pair[0]), str(pair[1]))
                        for pair in raw_forb
                        if isinstance(pair, list) and len(pair) == 2
                    ]
                    res.failed_obligations = list(item.get("failed_obligations", []))

                    if not bool(item.get("verified", False)):
                        _unlink_verified_outputs(layout, res.stem)
                        res.verified = False
                        res.quarantined = bool(item.get("quarantined", True))
                        res.error_message = str(item.get("error_message") or cli_out)
                        continue

                    res.verified = True
                    res.quarantined = False
                    emitted_manifest: Dict[str, Dict[str, str]] = {}
                    emitted_paths: Dict[str, Path] = {}

                    # `"c"` was already emitted directly by Lean 4 (`Zensin.CompileC.emitVerifiedC11`)!
                    if "c" in target_set:
                        c_path = layout.build_dir / "c" / f"{res.stem}.c"
                        if not c_path.is_file():
                            _unlink_verified_outputs(layout, res.stem)
                            res.verified = False
                            res.quarantined = True
                            res.error_message = f"Lean 4 `zensin` verified {res.gate_module} but `{c_path}` was missing."
                            continue
                        emitted_paths["c"] = c_path
                        emitted_manifest["c"] = {
                            "path": _rel_posix(c_path, layout.project_root),
                            "sha256": sha256_file(c_path),
                        }

                    # Non-TCB auxiliary differential / simulation / audit targets (`rs`, `py`, `audit`)
                    need_aux = bool(target_set & {"rs", "py", "audit"})
                    if need_aux:
                        aux_src = Path(st_path).read_text(encoding="utf-8")
                        aux_checked = analyze(
                            parse(aux_src),
                            source_path=res.source_path,
                            project_root=layout.project_root,
                            source_label=rel_lbl,
                        )
                        res.checked = aux_checked

                        if "rs" in target_set:
                            rs_code = emit_rust(aux_checked, extern_c_abi=ffi_c_rust)
                            rs_path = layout.build_dir / "rs" / f"{res.stem}.rs"
                            _write_if_changed(rs_path, rs_code)
                            emitted_paths["rs"] = rs_path
                            emitted_manifest["rs"] = {
                                "path": _rel_posix(rs_path, layout.project_root),
                                "sha256": sha256_file(rs_path),
                            }

                        if "py" in target_set:
                            py_code = emit_python(aux_checked)
                            py_path = layout.build_dir / "py" / f"{res.stem}.py"
                            _write_if_changed(py_path, py_code)
                            emitted_paths["py"] = py_path
                            emitted_manifest["py"] = {
                                "path": _rel_posix(py_path, layout.project_root),
                                "sha256": sha256_file(py_path),
                            }

                        if "audit" in target_set:
                            base_rep = generate_audit_report(aux_checked, rel_lbl, proof_file=None)
                            audit_md = _format_audit_markdown(res, base_rep.summary_text, rel_lbl)
                            audit_path = layout.build_dir / "audit" / f"{res.stem}.audit.md"
                            _write_if_changed(audit_path, audit_md)
                            emitted_paths["audit"] = audit_path
                            emitted_manifest["audit"] = {
                                "path": _rel_posix(audit_path, layout.project_root),
                                "sha256": sha256_file(audit_path),
                            }

                    res.emitted_targets = emitted_paths
                    manifest.setdefault("modules", {})[res.module_name] = {
                        "tcb_engine": "lean4-zensin",
                        "compiler_hash": comp_hash,
                        "source_path": rel_lbl,
                        "source_sha256": res.source_sha256,
                        "proof_path": (
                            _rel_posix(res.proof_path, layout.project_root) if res.proof_path else None
                        ),
                        "proof_sha256": res.proof_sha256,
                        "gen_lean_sha256": sha256_file(res.gen_lean_path),
                        "gate_module": res.gate_module,
                        "obligations_total": res.obligations_total,
                        "custom_overrides": res.custom_overrides,
                        "authored_theorems": res.authored_theorems,
                        "verified": True,
                        "status": "verified",
                        "line_directives": line_directives,
                        "ffi_c_rust": ffi_c_rust,
                        "verified_axioms": res.verified_axioms,
                        "emitted_targets": emitted_manifest,
                    }

        manifest["tcb_engine"] = "lean4-zensin"
        manifest["compiler_hash"] = comp_hash
        manifest["lean_toolchain"] = toolchain_str
        save_manifest(layout.manifest_path, manifest)

    return [results_by_mod[to_lean_module_name(sp.stem)] for sp in resolved_sources]


def _invoke_lake_build(
    lake_bin: Path,
    lake_workspace_dir: Path,
    targets: Sequence[str],
    *,
    reconfigure: bool = False,
) -> Tuple[bool, str]:
    cmd = [str(lake_bin), "build"]
    if reconfigure:
        cmd.append("-R")
    cmd.extend(targets)
    try:
        proc = subprocess.run(
            cmd,
            cwd=str(lake_workspace_dir),
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            timeout=300,
        )
    except subprocess.TimeoutExpired:
        return False, "Lean 4 kernel `lake build` timed out (300s)."
    except OSError as exc:
        return False, f"Failed to execute Lean 4 kernel: {exc}"
    combined = ((proc.stdout or "") + "\n" + (proc.stderr or "")).strip()
    return proc.returncode == 0, combined


def build_single_module(
    source_path: Path,
    *,
    targets: Tuple[str, ...] = ("c", "rs", "py", "audit"),
    line_directives: bool = True,
    ffi_c_rust: bool = False,
    force: bool = False,
    workspace_hint: Optional[Path] = None,
) -> ModuleBuildResult:
    summary = build_project(
        [source_path],
        targets=targets,
        line_directives=line_directives,
        ffi_c_rust=ffi_c_rust,
        force=force,
        workspace_hint=workspace_hint,
    )
    return summary.results[0]


def verify_in_memory_module(
    source_path: Path,
    source_text: str,
    checked: CheckedProgram,
    *,
    workspace_hint: Optional[Path] = None,
) -> ModuleBuildResult:
    """Verifies an unsaved in-memory editor buffer (`source_text` / `checked`) directly in the
    Lean 4 kernel via `lake env lean --stdin` WITHOUT trusting stale on-disk `.zs` contents
    and WITHOUT unlocking `build/c/` or marking `build/manifest.json` verified on disk.
    """
    resolved_src = source_path.resolve()
    layout = resolve_project_layout(resolved_src, workspace_hint=workspace_hint)
    ensure_lake_workspace(layout)
    if resolved_src.is_file():
        quarantine_if_dirty(
            resolved_src,
            source_text_override=source_text,
            workspace_hint=workspace_hint,
        )

    stem = resolved_src.stem
    mod_name = to_lean_module_name(stem)
    gate_mod = f"__LiveGate_{mod_name}"
    spec_mod = f"__LiveGen_{mod_name}"
    gen_lean_path = layout.gen_dir / f"{mod_name}.lean"
    gate_lean_path = layout.gate_dir / f"{mod_name}Gate.lean"
    proof_cand = layout.proofs_dir / f"{mod_name}.lean"
    has_proof = proof_cand.is_file()
    src_sha, dep_zs_paths, _ = compute_transitive_zs_closure(
        resolved_src,
        layout,
        source_text_override=source_text,
    )
    proof_sha, proof_dep_mods, proof_dep_forbidden = compute_transitive_module_proof_closure(
        resolved_src,
        layout,
        dep_zs_paths=dep_zs_paths,
    )

    all_obs = [ob for c in checked.fn_contracts.values() for ob in c.obligations]
    known_ob_ids = {ob.id for ob in all_obs}

    authored_ns: Tuple[str, ...] = ()
    custom_overrides: List[str] = []
    authored_theorems: List[str] = []
    forbidden_tokens: List[Tuple[int, str]] = []
    if has_proof:
        authored_ns, custom_overrides, authored_theorems, forbidden_tokens = (
            _inspect_authored_proof_file(proof_cand, known_ob_ids)
        )
        forbidden_tokens.extend(proof_dep_forbidden)

    res = ModuleBuildResult(
        module_name=mod_name,
        stem=stem,
        source_path=resolved_src,
        source_sha256=src_sha,
        proof_path=proof_cand if has_proof else None,
        proof_sha256=proof_sha,
        gen_lean_path=gen_lean_path,
        gate_lean_path=gate_lean_path,
        gate_module=gate_mod,
        verified=False,
        quarantined=True,
        obligations_total=len(all_obs),
        custom_overrides=custom_overrides,
        authored_theorems=authored_theorems,
        forbidden_tokens=forbidden_tokens,
        checked=checked,
    )

    toolchain = find_lean_toolchain()
    if toolchain is None:
        res.error_message = "Lean 4 kernel (lake/lean) not found on PATH or ~/.elan/bin."
        return res
    lake_bin, lean_bin = toolchain

    rel_src = _rel_posix(resolved_src, layout.project_root)
    zensin_exe, exe_err = ensure_zensin_exe(lake_bin, layout)
    if zensin_exe is None:
        res.error_message = f"Lean 4 dependency build failed:\n{exe_err}"
        return res

    # Reconfigure Lake if new `.lean` modules were added to `proofs/` (e.g. a custom helper library)
    manifest = load_manifest(layout.manifest_path)
    current_proof_roots = (
        sorted(p.stem for p in layout.proofs_dir.glob("*.lean"))
        if layout.proofs_dir.is_dir()
        else []
    )
    need_reconfig = bool(proof_dep_mods) and (manifest.get("proof_roots") != current_proof_roots)
    if need_reconfig:
        import shutil

        for cfg_dir in (
            layout.lake_workspace_dir / ".lake" / "config",
            layout.lake_dir / "config",
        ):
            if cfg_dir.is_dir():
                shutil.rmtree(cfg_dir, ignore_errors=True)
        manifest["proof_roots"] = current_proof_roots
        save_manifest(layout.manifest_path, manifest)

    live_dir = layout.build_dir / "lean"
    live_dir.mkdir(parents=True, exist_ok=True)
    tmp_buf = live_dir / f".unsaved_{mod_name}_{os.getpid()}.zs"
    json_out_path = live_dir / f".unsaved_verdict_{mod_name}_{os.getpid()}.json"
    zs_input = grow_source(source_text) if resolved_src.suffix.lower() == ".zsg" else source_text

    try:
        _write_if_changed(tmp_buf, zs_input)
        cmd = [
            str(zensin_exe),
            "verify-stdin",
            "--input-file",
            str(tmp_buf),
            "--source-label",
            rel_src,
            "--module",
            mod_name,
            "--project-root",
            str(layout.project_root),
            "--workspace",
            str(layout.lake_workspace_dir),
            "--build-dir",
            str(layout.build_dir),
            "--proofs-dir",
            str(layout.proofs_dir),
            "--lake",
            str(lake_bin),
            "--lean",
            str(lean_bin),
            "--json-out",
            str(json_out_path),
        ]
        if need_reconfig:
            cmd.append("--reconfigure")

        proc = subprocess.run(
            cmd,
            cwd=str(layout.lake_workspace_dir),
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            timeout=180,
        )
        cli_out = ((proc.stdout or "") + "\n" + (proc.stderr or "")).strip()

        item: Optional[Dict[str, Any]] = None
        if json_out_path.is_file():
            payload = json.loads(json_out_path.read_text(encoding="utf-8"))
            items = payload.get("results", [])
            if items and isinstance(items[0], dict):
                item = items[0]
    except (subprocess.TimeoutExpired, OSError, json.JSONDecodeError) as exc:
        res.error_message = f"Lean 4 in-memory verification failed: {exc}"
        return res
    finally:
        for fp in (tmp_buf, json_out_path):
            try:
                if fp.is_file():
                    fp.unlink()
            except OSError:
                pass

    if item is None:
        res.error_message = f"Lean 4 `zensin verify-stdin` failed:\n{cli_out}"
        return res

    res.unauthorized_axioms = list(item.get("unauthorized_axioms", []))
    res.failed_obligations = list(item.get("failed_obligations", []))
    if not bool(item.get("verified", False)) or forbidden_tokens:
        if any(t in ("sorry", "sorryAx") for _, t in forbidden_tokens) and "sorryAx" not in res.unauthorized_axioms:
            res.unauthorized_axioms.append("sorryAx")
        res.error_message = str(item.get("error_message") or cli_out)
        return res

    res.verified = True
    res.verified_axioms = list(item.get("verified_axioms", []))
    return res
