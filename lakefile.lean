import Lake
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

def proofRoots : Array Lean.Name := run_io (scanLeanStems "proofs")

/-- Proof suites for `rattle_port/zsrc`. Lean module names are global, so a stem that
    also appears in `proofs/` would let one library's file shadow the other's. -/
def rattlePortProofRoots : Array Lean.Name := run_io do
  let roots ← scanLeanStems ("rattle_port" / "proofs")
  for r in roots do
    if proofRoots.contains r then
      throw <| IO.userError
        s!"rattle_port/proofs/{r}.lean has the same module name as proofs/{r}.lean; prefix it with Rattle"
  return roots

package «zensin» where
  buildDir := "build/lean/.lake"
  leanOptions := #[
    ⟨`autoImplicit, false⟩
  ]

@[default_target]
lean_lib «Zensin» where
  srcDir := "lean"

lean_lib «Gen» where
  srcDir := "build/lean"
  roots := #[]
  globs := #[.submodules `Gen]

lean_lib «Proofs» where
  srcDir := "proofs"
  roots := proofRoots

lean_lib «RattlePortProofs» where
  srcDir := "rattle_port/proofs"
  roots := rattlePortProofRoots

/-- Specifications of formats and algorithms, written from public standards. -/
lean_lib «Specs» where
  srcDir := "specs"
  roots := #[`Deflate]

/-- Runs the DEFLATE specification on standard input; used by tests/test_deflate_spec.py. -/
lean_exe «deflate-spec» where
  srcDir := "specs"
  root := `Deflate.Cli

lean_lib «Gate» where
  srcDir := "build/lean"
  roots := #[]
  globs := #[.submodules `Gate]

lean_exe «zensin» where
  srcDir := "lean"
  root := `Zensin.Main
