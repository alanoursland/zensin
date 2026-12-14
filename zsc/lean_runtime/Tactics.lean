/- Proof-producing kernel-checked tactic helper for Zensin obligation suites.
   Abstracts `MemState` array projections (`mem.arr idx`) into fresh `BitVec 64`
   variables (preserving congruence on identical reads) so `bv_decide` can
   discharge obligations over stateful functions without uninterpreted-function errors.
   All generated proof terms are verified 100% by the Lean 4 kernel. -/

import Lean
import Std.Tactic.BVDecide

namespace Zensin.Tactics

open Lean Meta Elab Tactic

/-- Finds a concrete `MemState` array read `mem.<arr> <idx>` occurring inside `e`
    for a given `memFVar : FVarId`. Only returns expressions actually present in `e`,
    guaranteeing strict progress and termination when generalized. -/
partial def findMemRead? (memFVar : FVarId) (e : Expr) : Option Expr :=
  match e with
  | .app fn arg =>
    -- Direct projection application: `(mem.field) idx`
    match fn with
    | .proj _ _ (.fvar fv) =>
      if fv == memFVar && !(arg.containsFVar memFVar) then
        some e
      else
        (findMemRead? memFVar fn).orElse (fun _ => findMemRead? memFVar arg)
    -- Named projection constant application: `(MemState.field mem) idx`
    | .app (.const _ _) (.fvar fv) =>
      if fv == memFVar && !(arg.containsFVar memFVar) then
        some e
      else
        (findMemRead? memFVar fn).orElse (fun _ => findMemRead? memFVar arg)
    | _ =>
      (findMemRead? memFVar fn).orElse (fun _ => findMemRead? memFVar arg)
  | .lam _ d b _ =>
    (findMemRead? memFVar d).orElse (fun _ => findMemRead? memFVar b)
  | .forallE _ d b _ =>
    (findMemRead? memFVar d).orElse (fun _ => findMemRead? memFVar b)
  | .letE _ t v b _ =>
    (findMemRead? memFVar t).orElse (fun _ =>
      (findMemRead? memFVar v).orElse (fun _ => findMemRead? memFVar b))
  | .mdata _ inner => findMemRead? memFVar inner
  | .proj _ _ inner => findMemRead? memFVar inner
  | _ => none

/-- Generalizes all `mem.<arr> <idx>` reads across hypotheses and target for every
    local variable whose type ends in `.MemState`, then clears unused `mem` binders. -/
elab "zs_abstract_mem" : tactic => withMainContext do
  let mut mvarId ← getMainGoal
  let lctx ← getLCtx
  let mut memFVars : Array FVarId := #[]
  for decl in lctx do
    if !decl.isImplementationDetail then
      let ty ← instantiateMVars decl.type
      match ty.getAppFn with
      | .const cname _ =>
        if cname.getString! == "MemState" then
          memFVars := memFVars.push decl.fvarId
      | _ => pure ()

  for memFv in memFVars do
    -- Revert all hypotheses mentioning `memFv` so `generalize` abstracts simultaneously across all of them
    let lctxNow ← mvarId.getDecl >>= fun d => pure d.lctx
    let mut toRevert : Array FVarId := #[]
    for decl in lctxNow do
      if !decl.isImplementationDetail && decl.fvarId != memFv then
        let hty ← instantiateMVars decl.type
        if hty.containsFVar memFv then
          toRevert := toRevert.push decl.fvarId
    let (_, mvarRev) ← mvarId.revert toRevert
    mvarId := mvarRev

    -- Bounded loop (max 64 distinct memory reads per obligation)
    for _ in [:64] do
      let tgt ← instantiateMVars (← mvarId.getType)
      match findMemRead? memFv tgt with
      | some readExpr =>
        let (_, mvarGen) ← mvarId.generalize #[{ expr := readExpr, xName? := some `__mem_val }]
        mvarId := mvarGen
      | none => break

    -- Re-introduce generalized variables & reverted hypotheses, then clear `memFv` if unused
    let (_, mvarIntro) ← mvarId.intros
    mvarId := mvarIntro
    mvarId ← mvarId.tryClearMany #[memFv]

  replaceMainGoal [mvarId]

macro "zs_discharge" : tactic =>
  `(tactic| (
    intros
    first
    | assumption
    | (zs_abstract_mem; first | bv_decide | simp_all)))

/-- Resolves an obligation using an authored custom theorem from `proofs/<Module>.lean`
    when any candidate in `customIds` is present in the Lean environment, or falls back
    automatically to `zs_discharge`. When a custom theorem exists, the Lean 4 kernel verifies
    full definitional type equality against the generated obligation `Prop` and tracks its
    transitive axiom closure. -/
elab "zs_discharge_or " customIds:ident+ : tactic => withMainContext do
  let env ← getEnv
  let mut found? : Option (Name × ConstantInfo) := none
  for cid in customIds do
    let cname := cid.getId
    if let some cinfo := env.find? cname then
      found? := some (cname, cinfo)
      break
  match found? with
  | some (cname, cinfo) =>
    let levels ← cinfo.levelParams.mapM fun _ => mkFreshLevelMVar
    let expr := mkConst cname levels
    let goal ← getMainGoal
    let subgoals ← goal.apply expr
    if !subgoals.isEmpty then
      throwError s!"Custom proof override '{cname}' left unsolved subgoals; its type must directly inhabit the obligation Prop."
    replaceMainGoal []
  | none =>
    evalTactic (← `(tactic| zs_discharge))

end Zensin.Tactics
