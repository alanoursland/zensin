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

lean_lib «Gate» where
  srcDir := "build/lean"
  roots := #[]
  globs := #[.submodules `Gate]

lean_exe «zensin» where
  srcDir := "lean"
  root := `Zensin.Main
