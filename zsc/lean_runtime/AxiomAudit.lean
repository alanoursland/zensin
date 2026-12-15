/- Semantic Lean 4 Kernel Axiom & LRAT Certificate Verifier (`Zensin.AxiomAudit`).

   Eliminates name-based / regex trust in `#print axioms`:
   1. Collects the full transitive axiom closure via `Lean.collectAxioms` (including
      any constants referenced inside axiom type signatures).
   2. Strictly rejects `sorryAx` and any `unsafe` axiom.
   3. Permits only Lean 4's three foundational axioms (`propext`, `Quot.sound`,
      `Classical.choice`) plus genuine `Std.Tactic.BVDecide` reflection certificates
      whose kernel `ConstantInfo` type is literally
        `@Eq Bool (Std.Tactic.BVDecide.Reflect.verifyBVExpr expr cert) Bool.true`
      AND for which independently executing `verifyBVExpr expr cert` evaluates to `true`.
      A spoofed axiom with a matching `_native.bv_decide.ax_*` name (even injected via
      `addDecl` in a metaprogram) is deterministically rejected. -/

import Lean
import Std.Tactic.BVDecide

namespace Zensin.AxiomAudit

open Lean Meta

def foundationalAxioms : List Name :=
  [``propext, ``Quot.sound, ``Classical.choice]

/-- Semantically verifies every transitive axiom of `target` in the Lean 4 kernel environment.
    When `allowBVDecide = false`, only `{propext, Quot.sound, Classical.choice}` are permitted. -/
def verifyConstantAxioms (target : Name) (allowBVDecide : Bool := true) : MetaM (Array Name) := do
  let env ← getEnv
  if (env.find? target).isNone then
    throwError s!"Unknown target constant '{target}'"

  let initial ← Lean.collectAxioms target
  let mut queue : Array Name := initial
  let mut seen : Std.HashSet Name := {}
  let mut ordered : Array Name := #[]

  let mut idx : Nat := 0
  while h : idx < queue.size do
    let ax := queue[idx]
    idx := idx + 1
    if seen.contains ax then
      continue
    seen := seen.insert ax
    ordered := ordered.push ax

    if ax == ``sorryAx then
      throwError s!"FORBIDDEN AXIOM 'sorryAx' detected in transitive closure of '{target}'"

    if foundationalAxioms.contains ax then
      continue

    if !allowBVDecide then
      throwError s!"UNAUTHORIZED AXIOM '{ax}' in pure foundational theorem '{target}'"

    let some (.axiomInfo axVal) := env.find? ax
      | throwError s!"UNAUTHORIZED NON-AXIOM LEAF '{ax}' in '{target}'"

    if axVal.isUnsafe then
      throwError s!"FORBIDDEN UNSAFE AXIOM '{ax}' in '{target}'"

    -- Also audit every constant referenced inside `axVal.type` (e.g. `_expr_def`, `_cert_def`)
    -- so `sorryAx` or custom axioms cannot hide inside certificate definitions!
    for usedConst in axVal.type.getUsedConstants do
      let subAxs ← Lean.collectAxioms usedConst
      for subAx in subAxs do
        if !seen.contains subAx then
          queue := queue.push subAx

    -- Semantic kernel type check: must be `@Eq Bool (Std.Tactic.BVDecide.Reflect.verifyBVExpr e c) Bool.true`
    let some (eqTy, lhs, rhs) := axVal.type.eq?
      | throwError s!"UNAUTHORIZED AXIOM '{ax}' (type is not an equality): {axVal.type}"
    if !eqTy.isConstOf ``Bool || !rhs.isConstOf ``Bool.true then
      throwError s!"UNAUTHORIZED AXIOM '{ax}' (not a `Bool = true` certificate): {axVal.type}"
    if !lhs.getAppFn.isConstOf ``Std.Tactic.BVDecide.Reflect.verifyBVExpr || lhs.getAppNumArgs != 2 then
      throwError s!"UNAUTHORIZED AXIOM '{ax}' (LHS is not `Std.Tactic.BVDecide.Reflect.verifyBVExpr e c`): {lhs}"

    -- Independently execute the LRAT certificate checker on `(e, c)` to defeat forged `verifyBVExpr` axioms!
    let certOk ← unsafe evalExpr Bool (mkConst ``Bool) lhs
    if !certOk then
      throwError s!"FORGED BV_DECIDE CERTIFICATE REJECTED: '{ax}' evaluated to `false`!"

  return ordered

/-- Semantically verifies every constant declared in an imported module `modName` (e.g. an authored
    `proofs/<Module>.lean` file), ensuring zero `sorryAx`, zero custom `axiom` declarations, and
    verified LRAT certificates across all architectural theorems and helper lemmas. -/
def verifyModuleAxioms (modName : Name) (allowBVDecide : Bool := true) : MetaM (Array Name) := do
  let env ← getEnv
  let some modIdx := env.getModuleIdx? modName
    | throwError s!"Imported proof module '{modName}' not found in Lean environment"
  let modData := env.header.moduleData[modIdx.toNat]!
  let mut allAxioms : Array Name := #[]
  let mut seen : Std.HashSet Name := {}
  for cname in modData.constNames do
    if (env.find? cname).isNone then
      continue
    let axs ← verifyConstantAxioms cname allowBVDecide
    for ax in axs do
      if !seen.contains ax then
        seen := seen.insert ax
        allAxioms := allAxioms.push ax
  return allAxioms

/-- Semantically verifies every constant declared in the current module being compiled
    (`env.constants.map₂`), catching `sorryAx`, unsafe declarations, or custom/spoofed axioms
    inside `private theorem`s, `def`s, helper lemmas, or metaprogram `Lean.addDecl` blocks
    (including during `--stdin` unsaved-buffer verification). -/
def verifyCurrentModuleAxioms (allowBVDecide : Bool := true) : MetaM (Array Name) := do
  let env ← getEnv
  let localNames : Array Name :=
    env.constants.map₂.foldl (init := #[]) fun acc cname _ => acc.push cname
  let mut allAxioms : Array Name := #[]
  let mut seen : Std.HashSet Name := {}
  for cname in localNames do
    if (env.find? cname).isNone then
      continue
    let axs ← verifyConstantAxioms cname allowBVDecide
    for ax in axs do
      if !seen.contains ax then
        seen := seen.insert ax
        allAxioms := allAxioms.push ax
  return allAxioms

private def isSystemOrGeneratedRoot (modName : Name) : Bool :=
  match modName.getRoot with
  | .str .anonymous root =>
      root == "Init" || root == "Std" || root == "Lean" ||
      root == "Lake" || root == "Zensin" || root == "Gen" || root == "Gate"
  | _ => true

/-- Entry point invoked by `zsc audit` / `zsc emit-c` / `zsc emit-rs` via `#eval`. -/
def cliAuditTarget (target : Name) (allowBVDecide : Bool := true) : MetaM Unit := do
  let axs ← verifyConstantAxioms target allowBVDecide
  let rendered := String.intercalate ", " (axs.toList.map toString)
  IO.println s!"ZENSIN_AXIOM_AUDIT_OK {target}: [{rendered}]"

/-- Compile-time gate invoked inside `build/lean/Gate/<Module>Gate.lean` (and in-memory
    verification) to verify `verified_module`, EVERY declaration in the current module
    (`env.constants.map₂`), every declaration in `authoredProofMod?`, AND every declaration
    in EVERY non-stdlib / non-Zensin transitive module loaded in `env.header.moduleNames`. -/
def cliAuditGate (verifiedSuite : Name) (authoredProofMod? : Option Name := none) (allowBVDecide : Bool := true) : MetaM Unit := do
  let suiteAxs ← verifyConstantAxioms verifiedSuite allowBVDecide
  let mut merged : Array Name := suiteAxs
  let mut seen : Std.HashSet Name := {}
  for ax in suiteAxs do
    seen := seen.insert ax
  let localAxs ← verifyCurrentModuleAxioms allowBVDecide
  for ax in localAxs do
    if !seen.contains ax then
      seen := seen.insert ax
      merged := merged.push ax
  if let some modName := authoredProofMod? then
    let modAxs ← verifyModuleAxioms modName allowBVDecide
    for ax in modAxs do
      if !seen.contains ax then
        seen := seen.insert ax
        merged := merged.push ax
  let env ← getEnv
  for impMod in env.header.moduleNames do
    if !isSystemOrGeneratedRoot impMod && some impMod != authoredProofMod? then
      let depAxs ← verifyModuleAxioms impMod allowBVDecide
      for ax in depAxs do
        if !seen.contains ax then
          seen := seen.insert ax
          merged := merged.push ax
  let rendered := String.intercalate ", " (merged.toList.map toString)
  IO.println s!"ZENSIN_AXIOM_AUDIT_OK {verifiedSuite}: [{rendered}]"

end Zensin.AxiomAudit
