/- Verified Multi-Function Lowering Pass from `Zs-0` `ModuleIR` to Freestanding C11 in Lean 4.
   Covers:
   - Module constants (`static const`), contiguous global arrays (`mem`), external `extern`
     hardware/ABI prototypes (`ext fn`), pure predicate (`pred`) compile-time inlining & symbol
     erasure, `#`/`@` `MemRef` pointer/dereference lowering, ANF temporaries (`__zs_t{idx}`),
     and direct & indirect (`(*fp)(...)`) inter-procedural calls.

   Proves (`0` `sorry`, pure foundational axioms):
   1. `compileExpr_correct`: Target C11 expression semantics (including `pred` inlining and
      `#`/`@` `MemRef` lenses) preserve `Zs-0` expression evaluation.
   2. `compileStmt_simulation`: Erasing `must(...)` gates (and `ext fn` precondition checks)
      while lowering `must(false)` to `__builtin_unreachable()` simulates `Zs-0` step-for-step
      across arbitrary inter-procedural call chains and loops.
   3. `verified_c_compilation_sound`: Composing `vc_soundness` + `compileStmt_simulation`
      proves end-to-end that any verified `Zs-0` module executes in compiled Freestanding C11
      with ZERO Undefined Behavior (`.ub`) and satisfies its specification. -/

import Zensin.CLowering
import Zensin.VCGen

namespace Zensin

/- =========================================================================
   Target C11 Operational Semantics (`evalCExpr`, `execCStmt`)
   ========================================================================= -/

/-- Target C11 expression evaluation (`none` models C Undefined Behavior). -/
def evalCExpr (cMod : CModule) (s : State) : CExpr → Option Val
  | .u64Lit w => some (.word w)
  | .boolLit b => some (.bool b)
  | .var x =>
      match s.predVars with
      | some pEnv => pEnv x
      | none      => s.frames s.curFrame x
  | .tmp idx =>
      match s.predVars with
      | some _ => none
      | none   => s.temps s.curFrame idx
  | .constVar c => s.consts c
  | .arrayIdx r idxE =>
      match evalCExpr cMod s idxE with
      | some (.word idx) =>
          if idx < s.memCap r then some (.word (s.mem r idx)) else none
      | _ => none
  | .addrOfVar x =>
      match s.predVars with
      | some _ => none
      | none   =>
          if (s.frames s.curFrame x).isSome then
            some (.ref (.frameLocal s.curFrame x))
          else
            none
  | .addrOfArr r idxE =>
      match evalCExpr cMod s idxE with
      | some (.word idx) =>
          if idx < s.memCap r then some (.ref (.memCell r idx)) else none
      | _ => none
  | .fnAddr fnName =>
      if (cMod.findFn fnName).isSome || (cMod.findExtFn fnName).isSome then
        some (.fnRef fnName)
      else
        none
  | .deref ptrE =>
      match evalCExpr cMod s ptrE with
      | some (.ref r) => s.readRef r
      | _ => none
  | .neg64 e =>
      match evalCExpr cMod s e with
      | some (.word w) => some (.word (-w))
      | _ => none
  | .bitNot64 e =>
      match evalCExpr cMod s e with
      | some (.word w) => some (.word (~~~w))
      | _ => none
  | .logNot e =>
      match evalCExpr cMod s e with
      | some (.bool b) => some (.bool (!b))
      | _ => none
  | .shlSafe64 lE rE =>
      match evalCExpr cMod s lE, evalCExpr cMod s rE with
      | some (.word a), some (.word sh) =>
          some (.word (if sh < 64#64 then a <<< sh else 0#64))
      | _, _ => none
  | .shrSafe64 lE rE =>
      match evalCExpr cMod s lE, evalCExpr cMod s rE with
      | some (.word a), some (.word sh) =>
          some (.word (if sh < 64#64 then a >>> sh else 0#64))
      | _, _ => none
  | .binOp .logAnd lE rE =>
      match evalCExpr cMod s lE with
      | some (.bool false) => some (.bool false)
      | some (.bool true)  =>
          match evalCExpr cMod s rE with
          | some (.bool rb) => some (.bool rb)
          | _               => none
      | _ => none
  | .binOp .logOr lE rE =>
      match evalCExpr cMod s lE with
      | some (.bool true)  => some (.bool true)
      | some (.bool false) =>
          match evalCExpr cMod s rE with
          | some (.bool rb) => some (.bool rb)
          | _               => none
      | _ => none
  | .binOp op lE rE =>
      match evalCExpr cMod s lE, evalCExpr cMod s rE with
      | some (.word a), some (.word b) =>
          match op with
          | .add    => some (.word (a + b))
          | .sub    => some (.word (a - b))
          | .mul    => some (.word (a * b))
          | .div    => if b == 0#64 then none else some (.word (a / b))
          | .mod    => if b == 0#64 then none else some (.word (a % b))
          | .bitAnd => some (.word (a &&& b))
          | .bitOr  => some (.word (a ||| b))
          | .bitXor => some (.word (a ^^^ b))
          | .eq     => some (.bool (a == b))
          | .ne     => some (.bool (a != b))
          | .lt     => some (.bool (a < b))
          | .le     => some (.bool (a <= b))
          | _       => none
      | some (.bool a), some (.bool b) =>
          match op with
          | .eq => some (.bool (a == b))
          | .ne => some (.bool (a != b))
          | _   => none
      | _, _ => none
  | .invalidExpr => none

def evalCExprList (cMod : CModule) (s : State) : List CExpr → Option (List Val)
  | [] => some []
  | ce :: ces =>
      match evalCExpr cMod s ce with
      | some v =>
          match evalCExprList cMod s ces with
          | some vs => some (v :: vs)
          | none    => none
      | none => none

def resolveCCallee (cMod : CModule) (s : State) : CCallee → Option String
  | .direct fnName => some fnName
  | .indirect ptrE =>
      match evalCExpr cMod s ptrE with
      | some (.fnRef fnName) => some fnName
      | _ => none

/-- Target C11 execution outcome (`.ub` models C Undefined Behavior, including reaching
    `__builtin_unreachable()`, out-of-bounds array/pointer access, or divide-by-zero). -/
inductive CExecOutcome where
  | next     (s : State)
  | returned (val : Option Val) (s : State)
  | outOfFuel
  | ub

/-- Multi-function Freestanding C11 operational semantics.
    Notice that `ext fn` calls do NOT check `extDecl.preCond` at runtime (zero-cost contract
    erasure): calling an external function directly queries `ext`. -/
def execCStmt (cMod : CModule) (ext : ExtOracle) (fuel : Nat) (s : State) (cst : CStmt) :
    CExecOutcome :=
  match cst with
  | .cSkip => .next s
  | .cLine _ => .next s
  | .cSeq c1 c2 =>
      match execCStmt cMod ext fuel s c1 with
      | .next sMid      => execCStmt cMod ext fuel sMid c2
      | .returned rv s' => .returned rv s'
      | .outOfFuel      => .outOfFuel
      | .ub             => .ub
  | .cDeclAssign x _ e =>
      match evalCExpr cMod s e with
      | some v => .next (s.setVar x v)
      | none   => .ub
  | .cDeclTmp idx _ e =>
      match evalCExpr cMod s e with
      | some v => .next (s.setTmp idx v)
      | none   => .ub
  | .cAssign x e =>
      match evalCExpr cMod s e with
      | some v => .next (s.setVar x v)
      | none   => .ub
  | .cAssignTmp idx e =>
      match evalCExpr cMod s e with
      | some v => .next (s.setTmp idx v)
      | none   => .ub
  | .cArrayStore r idxE valE =>
      match evalCExpr cMod s idxE with
      | some (.word idx) =>
          if idx < s.memCap r then
            match evalCExpr cMod s valE with
            | some (.word w) => .next (s.setMem r idx w)
            | _              => .ub
          else
            .ub
      | _ => .ub
  | .cDerefStore ptrE valE =>
      match evalCExpr cMod s ptrE with
      | some (.ref r) =>
          match evalCExpr cMod s valE with
          | some v =>
              match s.writeRef r v with
              | some s' => .next s'
              | none    => .ub
          | none => .ub
      | _ => .ub
  | .cCall dest callee args =>
      match fuel with
      | 0 => .outOfFuel
      | fuel' + 1 =>
          match resolveCCallee cMod s callee, evalCExprList cMod s args with
          | some fnName, some argVals =>
              match cMod.findFn fnName with
              | some cFn =>
                  if argVals.length == cFn.params.length then
                    let sCall := s.pushCallFrame (cFn.params.map (·.name)) argVals
                    match execCStmt cMod ext fuel' sCall cFn.body with
                    | .returned retVal sAfter =>
                        let sPop := sAfter.popCallFrame s
                        match applyCallDest sPop dest cFn.retType retVal with
                        | some sNext => .next sNext
                        | none       => .ub
                    | .next sAfter =>
                        if cFn.retType.isNone then
                          let sPop := sAfter.popCallFrame s
                          match applyCallDest sPop dest none none with
                          | some sNext => .next sNext
                          | none       => .ub
                        else
                          .ub
                    | .outOfFuel => .outOfFuel
                    | .ub        => .ub
                  else
                    .ub
              | none =>
                  match cMod.findExtFn fnName with
                  | some extDecl =>
                      if argVals.length == extDecl.params.length then
                        match ext extDecl.name argVals s.scrubTemps with
                        | some (retVal, sRawPost) =>
                            let sMerged := mergeExtState s sRawPost
                            match applyCallDest sMerged dest extDecl.retType retVal with
                            | some sNext => .next sNext
                            | none       => .ub
                        | none => .ub
                      else
                        .ub
                  | none => .ub
          | _, _ => .ub
  | .cIf c tBr eBr =>
      match evalCExpr cMod s c with
      | some (.bool true)  => execCStmt cMod ext fuel s tBr
      | some (.bool false) => execCStmt cMod ext fuel s eBr
      | _                  => .ub
  | .cWhile c body =>
      match fuel with
      | 0 => .outOfFuel
      | fuel' + 1 =>
          match evalCExpr cMod s c with
          | some (.bool false) => .next s
          | some (.bool true)  =>
              match execCStmt cMod ext fuel' s body with
              | .next sMid      => execCStmt cMod ext fuel' sMid (.cWhile c body)
              | .returned rv s' => .returned rv s'
              | .outOfFuel      => .outOfFuel
              | .ub             => .ub
          | _ => .ub
  | .cReturn none => .returned none s
  | .cReturn (some e) =>
      match evalCExpr cMod s e with
      | some v => .returned (some v) s
      | none   => .ub
  | .cUnreachable => .ub
termination_by (fuel, sizeOf cst)

/- =========================================================================
   Semantic Preservation & Simulation Proofs
   ========================================================================= -/

private theorem findFn_compileModule_aux (mod : ModuleIR) (fns : List FnIR) (name : String) :
    (fns.map (compileFn mod)).find? (fun cf => cf.name == name) =
    (fns.find? (fun f => f.name == name)).map (compileFn mod) := by
  induction fns with
  | nil => rfl
  | cons f rest ih =>
      simp only [List.map, List.find?]
      have hName : (compileFn mod f).name = f.name := rfl
      rw [hName]
      cases (f.name == name) <;> simp [ih]

theorem findFn_compileModule (mod : ModuleIR) (name : String) :
    (compileModule mod).findFn name = (mod.findFn name).map (compileFn mod) :=
  findFn_compileModule_aux mod mod.fns name

@[simp] theorem findExtFn_compileModule (mod : ModuleIR) (name : String) :
    (compileModule mod).findExtFn name = mod.findExtFn name := rfl

@[simp] private theorem forPred_readRef (s : State) (ps : List String) (vs : List Val) (r : MemRef) :
    (s.forPred ps vs).readRef r = s.readRef r := by
  cases r <;> rfl

private theorem evalCExprList_length (cMod : CModule) (s : State) (ces : List CExpr) (vs : List Val) :
    evalCExprList cMod s ces = some vs → ces.length = vs.length := by
  induction ces generalizing vs with
  | nil =>
      intro h; simp [evalCExprList] at h; subst h; rfl
  | cons ce rest ih =>
      intro h
      simp only [evalCExprList] at h
      cases hH : evalCExpr cMod s ce with
      | none => simp [hH] at h
      | some v =>
          simp only [hH] at h
          cases hT : evalCExprList cMod s rest with
          | none => simp [hT] at h
          | some vsRest =>
              simp [hT] at h
              subst h
              simp [ih vsRest hT]

private theorem bindParamList_evalCExprList
    (cMod : CModule) (s : State)
    (pNames : List String) (cArgs : List CExpr) (vs : List Val)
    (hArgs : evalCExprList cMod s cArgs = some vs) :
    ∀ x val, bindParamList pNames vs x = some val →
      ∃ ce, bindParamList pNames cArgs x = some ce ∧ evalCExpr cMod s ce = some val := by
  induction pNames generalizing cArgs vs with
  | nil =>
      intro x val h; simp [bindParamList] at h
  | cons p ps ih =>
      intro x val h
      cases cArgs with
      | nil =>
          simp [evalCExprList] at hArgs
          subst hArgs
          simp [bindParamList] at h
      | cons ce ces =>
          simp only [evalCExprList] at hArgs
          cases hHead : evalCExpr cMod s ce with
          | none => simp [hHead] at hArgs
          | some v =>
              simp only [hHead] at hArgs
              cases hTail : evalCExprList cMod s ces with
              | none => simp [hTail] at hArgs
              | some vsRest =>
                  simp [hTail] at hArgs
                  subst hArgs
                  simp only [bindParamList] at h ⊢
                  cases hEq : (x == p)
                  · simp [hEq] at h
                    exact ih ces vsRest hTail x val h
                  · simp [hEq] at h
                    subst h
                    exact ⟨ce, rfl, hHead⟩

private theorem evalCExpr_subst
    (cMod : CModule) (s : State) (pNames : List String) (cArgs : List CExpr) (vs : List Val)
    (hArgs : ∀ x val, bindParamList pNames vs x = some val →
             ∃ ce, bindParamList pNames cArgs x = some ce ∧ evalCExpr cMod s ce = some val)
    (ce : CExpr) (v : Val) :
    evalCExpr cMod (s.forPred pNames vs) ce = some v →
    evalCExpr cMod s (substCExpr (bindParamList pNames cArgs) ce) = some v := by
  induction ce generalizing v with
  | u64Lit w =>
      intro h; simpa [evalCExpr, substCExpr] using h
  | boolLit b =>
      intro h; simpa [evalCExpr, substCExpr] using h
  | var x =>
      intro h
      simp only [evalCExpr, State.forPred] at h
      rcases hArgs x v h with ⟨cArg, hBind, hEv⟩
      simp [substCExpr, hBind, hEv]
  | tmp idx =>
      intro h; simp [evalCExpr, State.forPred] at h
  | constVar c =>
      intro h; simpa [evalCExpr, State.forPred, substCExpr] using h
  | arrayIdx r idx ih =>
      intro h
      unfold evalCExpr at h
      cases hI : evalCExpr cMod (s.forPred pNames vs) idx with
      | none => simp [hI] at h
      | some iv =>
          cases iv with
          | word idxW =>
              simp only [hI] at h
              dsimp only [State.forPred] at h
              by_cases hLt : idxW < s.memCap r
              · simp [hLt] at h
                subst h
                have hcI := ih (.word idxW) hI
                simp [substCExpr, evalCExpr, hcI, hLt]
              · simp [hLt] at h
          | _ => simp [hI] at h
  | addrOfVar x =>
      intro h; simp [evalCExpr, State.forPred] at h
  | addrOfArr r idx ih =>
      intro h
      unfold evalCExpr at h
      cases hI : evalCExpr cMod (s.forPred pNames vs) idx with
      | none => simp [hI] at h
      | some iv =>
          cases iv with
          | word idxW =>
              simp only [hI] at h
              dsimp only [State.forPred] at h
              by_cases hLt : idxW < s.memCap r
              · simp [hLt] at h
                subst h
                have hcI := ih (.word idxW) hI
                simp [substCExpr, evalCExpr, hcI, hLt]
              · simp [hLt] at h
          | _ => simp [hI] at h
  | fnAddr fnName =>
      intro h; simpa [evalCExpr, substCExpr] using h
  | deref ptr ih =>
      intro h
      simp only [evalCExpr] at h
      cases hP : evalCExpr cMod (s.forPred pNames vs) ptr with
      | none => simp [hP] at h
      | some pv =>
          cases pv with
          | ref r =>
              simp [hP] at h
              have hcP := ih (.ref r) hP
              simp [substCExpr, evalCExpr, hcP, h]
          | _ => simp [hP] at h
  | neg64 e ih =>
      intro h
      simp only [evalCExpr] at h
      cases hE : evalCExpr cMod (s.forPred pNames vs) e with
      | none => simp [hE] at h
      | some ev =>
          cases ev with
          | word w =>
              simp [hE] at h
              have hcE := ih (.word w) hE
              simp [substCExpr, evalCExpr, hcE, h]
          | _ => simp [hE] at h
  | bitNot64 e ih =>
      intro h
      simp only [evalCExpr] at h
      cases hE : evalCExpr cMod (s.forPred pNames vs) e with
      | none => simp [hE] at h
      | some ev =>
          cases ev with
          | word w =>
              simp [hE] at h
              have hcE := ih (.word w) hE
              simp [substCExpr, evalCExpr, hcE, h]
          | _ => simp [hE] at h
  | logNot e ih =>
      intro h
      simp only [evalCExpr] at h
      cases hE : evalCExpr cMod (s.forPred pNames vs) e with
      | none => simp [hE] at h
      | some ev =>
          cases ev with
          | bool b =>
              simp [hE] at h
              have hcE := ih (.bool b) hE
              simp [substCExpr, evalCExpr, hcE, h]
          | _ => simp [hE] at h
  | shlSafe64 l r ihL ihR =>
      intro h
      simp only [evalCExpr] at h
      cases hL : evalCExpr cMod (s.forPred pNames vs) l with
      | none => simp [hL] at h
      | some lv =>
          cases hR : evalCExpr cMod (s.forPred pNames vs) r with
          | none => simp [hL, hR] at h
          | some rv =>
              cases lv with
              | word a =>
                  cases rv with
                  | word sh =>
                      simp [hL, hR] at h
                      have hcL := ihL (.word a) hL
                      have hcR := ihR (.word sh) hR
                      simp [substCExpr, evalCExpr, hcL, hcR, h]
                  | _ => simp [hL, hR] at h
              | _ => simp [hL, hR] at h
  | shrSafe64 l r ihL ihR =>
      intro h
      simp only [evalCExpr] at h
      cases hL : evalCExpr cMod (s.forPred pNames vs) l with
      | none => simp [hL] at h
      | some lv =>
          cases hR : evalCExpr cMod (s.forPred pNames vs) r with
          | none => simp [hL, hR] at h
          | some rv =>
              cases lv with
              | word a =>
                  cases rv with
                  | word sh =>
                      simp [hL, hR] at h
                      have hcL := ihL (.word a) hL
                      have hcR := ihR (.word sh) hR
                      simp [substCExpr, evalCExpr, hcL, hcR, h]
                  | _ => simp [hL, hR] at h
              | _ => simp [hL, hR] at h
  | binOp op l r ihL ihR =>
      intro h
      cases op with
      | logAnd =>
          simp only [evalCExpr] at h
          cases hL : evalCExpr cMod (s.forPred pNames vs) l with
          | none => simp [hL] at h
          | some lv =>
              cases lv with
              | bool lb =>
                  have hcL := ihL (.bool lb) hL
                  cases lb
                  · simp [hL] at h; subst h; simp [substCExpr, evalCExpr, hcL]
                  · simp only [hL] at h
                    cases hR : evalCExpr cMod (s.forPred pNames vs) r with
                    | none => simp [hR] at h
                    | some rv =>
                        cases rv with
                        | bool rb =>
                            have hcR := ihR (.bool rb) hR
                            simp [hR] at h; subst h; simp [substCExpr, evalCExpr, hcL, hcR]
                        | _ => simp [hR] at h
              | _ => simp [hL] at h
      | logOr =>
          simp only [evalCExpr] at h
          cases hL : evalCExpr cMod (s.forPred pNames vs) l with
          | none => simp [hL] at h
          | some lv =>
              cases lv with
              | bool lb =>
                  have hcL := ihL (.bool lb) hL
                  cases lb
                  · simp only [hL] at h
                    cases hR : evalCExpr cMod (s.forPred pNames vs) r with
                    | none => simp [hR] at h
                    | some rv =>
                        cases rv with
                        | bool rb =>
                            have hcR := ihR (.bool rb) hR
                            simp [hR] at h; subst h; simp [substCExpr, evalCExpr, hcL, hcR]
                        | _ => simp [hR] at h
                  · simp [hL] at h; subst h; simp [substCExpr, evalCExpr, hcL]
              | _ => simp [hL] at h
      | shl | shr =>
          simp only [evalCExpr] at h
          cases hL : evalCExpr cMod (s.forPred pNames vs) l <;>
            cases hR : evalCExpr cMod (s.forPred pNames vs) r <;>
            simp [hL, hR] at h
          case some.some lv rv =>
            cases lv <;> cases rv <;> simp at h
      | add | sub | mul | div | mod | bitAnd | bitOr | bitXor | lt | le =>
          simp only [evalCExpr] at h
          cases hL : evalCExpr cMod (s.forPred pNames vs) l with
          | none => simp [hL] at h
          | some lv =>
              cases hR : evalCExpr cMod (s.forPred pNames vs) r with
              | none => simp [hL, hR] at h
              | some rv =>
                  cases lv with
                  | word a =>
                      cases rv with
                      | word b =>
                          simp [hL, hR] at h
                          have hcL := ihL (.word a) hL
                          have hcR := ihR (.word b) hR
                          simp [substCExpr, evalCExpr, hcL, hcR]
                          exact h
                      | _ => simp [hL, hR] at h
                  | _ => cases rv <;> simp [hL, hR] at h
      | eq | ne =>
          simp only [evalCExpr] at h
          cases hL : evalCExpr cMod (s.forPred pNames vs) l with
          | none => simp [hL] at h
          | some lv =>
              cases hR : evalCExpr cMod (s.forPred pNames vs) r with
              | none => simp [hL, hR] at h
              | some rv =>
                  cases lv with
                  | word a =>
                      cases rv with
                      | word b =>
                          simp [hL, hR] at h
                          have hcL := ihL (.word a) hL
                          have hcR := ihR (.word b) hR
                          simp [substCExpr, evalCExpr, hcL, hcR, h]
                      | _ => simp [hL, hR] at h
                  | bool a =>
                      cases rv with
                      | bool b =>
                          simp [hL, hR] at h
                          have hcL := ihL (.bool a) hL
                          have hcR := ihR (.bool b) hR
                          simp [substCExpr, evalCExpr, hcL, hcR, h]
                      | _ => simp [hL, hR] at h
                  | _ => cases rv <;> simp [hL, hR] at h
  | invalidExpr =>
      intro h; simp [evalCExpr] at h

private theorem compileExprListAux_length (pFuel : Nat) (mod : ModuleIR) (args : List Expr) :
    (compileExprListAux pFuel mod args).length = args.length := by
  induction args with
  | nil => simp [compileExprListAux]
  | cons a as ih => simp [compileExprListAux, ih]

mutual
theorem compileExprAux_correct (pFuel : Nat) (mod : ModuleIR) (s : State) :
    ∀ (e : Expr) (v : Val),
      evalExprAux pFuel mod s e = some v →
      evalCExpr (compileModule mod) s (compileExprAux pFuel mod e) = some v
  | .wordLit w, v => by
      intro h; simpa [evalExprAux, compileExprAux, evalCExpr] using h
  | .boolLit b, v => by
      intro h; simpa [evalExprAux, compileExprAux, evalCExpr] using h
  | .var x, v => by
      intro h
      rw [evalExprAux] at h
      rw [compileExprAux, evalCExpr]
      exact h
  | .tmp idx, v => by
      intro h
      rw [evalExprAux] at h
      rw [compileExprAux, evalCExpr]
      exact h
  | .constVar c, v => by
      intro h; simpa [evalExprAux, compileExprAux, evalCExpr] using h
  | .memLoad r idx, v => by
      intro h
      rw [evalExprAux] at h
      cases hIdx : evalExprAux pFuel mod s idx with
      | none => simp [hIdx] at h
      | some iv =>
          cases iv with
          | word idxW =>
              simp [hIdx] at h
              rcases h with ⟨hLt, rfl⟩
              have hcIdx := compileExprAux_correct pFuel mod s idx (.word idxW) hIdx
              simp [compileExprAux, evalCExpr, hcIdx, hLt]
          | _ => simp [hIdx] at h
  | .refVar x, v => by
      intro h
      rw [evalExprAux] at h
      rw [compileExprAux, evalCExpr]
      exact h
  | .refMem r idx, v => by
      intro h
      rw [evalExprAux] at h
      cases hIdx : evalExprAux pFuel mod s idx with
      | none => simp [hIdx] at h
      | some iv =>
          cases iv with
          | word idxW =>
              simp [hIdx] at h
              rcases h with ⟨hLt, rfl⟩
              have hcIdx := compileExprAux_correct pFuel mod s idx (.word idxW) hIdx
              simp [compileExprAux, evalCExpr, hcIdx, hLt]
          | _ => simp [hIdx] at h
  | .fnRef fnName, v => by
      intro h
      rw [evalExprAux] at h
      simp only [compileExprAux, evalCExpr, findFn_compileModule, findExtFn_compileModule,
        Option.isSome_map]
      exact h
  | .deref ptr, v => by
      intro h
      rw [evalExprAux] at h
      cases hP : evalExprAux pFuel mod s ptr with
      | none => simp [hP] at h
      | some pv =>
          cases pv with
          | ref r =>
              simp [hP] at h
              have hcP := compileExprAux_correct pFuel mod s ptr (.ref r) hP
              simp [compileExprAux, evalCExpr, hcP, h]
          | _ => simp [hP] at h
  | .unary op arg, v => by
      intro h
      unfold evalExprAux at h
      cases op with
      | neg =>
          cases hA : evalExprAux pFuel mod s arg with
          | none => simp [hA] at h
          | some av =>
              cases av with
              | word w =>
                  simp [hA] at h
                  have hcA := compileExprAux_correct pFuel mod s arg (.word w) hA
                  simp [compileExprAux, evalCExpr, hcA, h]
              | _ => simp [hA] at h
      | bitNot =>
          cases hA : evalExprAux pFuel mod s arg with
          | none => simp [hA] at h
          | some av =>
              cases av with
              | word w =>
                  simp [hA] at h
                  have hcA := compileExprAux_correct pFuel mod s arg (.word w) hA
                  simp [compileExprAux, evalCExpr, hcA, h]
              | _ => simp [hA] at h
      | logNot =>
          cases hA : evalExprAux pFuel mod s arg with
          | none => simp [hA] at h
          | some av =>
              cases av with
              | bool b =>
                  simp [hA] at h
                  have hcA := compileExprAux_correct pFuel mod s arg (.bool b) hA
                  simp [compileExprAux, evalCExpr, hcA, h]
              | _ => simp [hA] at h
  | .binary op l r, v => by
      intro h
      cases op with
      | logAnd =>
          simp only [evalExprAux] at h
          cases hL : evalExprAux pFuel mod s l with
          | none => simp [hL] at h
          | some lv =>
              cases lv with
              | bool lb =>
                  have hcL := compileExprAux_correct pFuel mod s l (.bool lb) hL
                  cases lb
                  · simp [hL] at h; subst h; simp [compileExprAux, evalCExpr, hcL]
                  · simp only [hL] at h
                    cases hR : evalExprAux pFuel mod s r with
                    | none => simp [hR] at h
                    | some rv =>
                        cases rv with
                        | bool rb =>
                            have hcR := compileExprAux_correct pFuel mod s r (.bool rb) hR
                            simp [hR] at h; subst h; simp [compileExprAux, evalCExpr, hcL, hcR]
                        | _ => simp [hR] at h
              | _ => simp [hL] at h
      | logOr =>
          simp only [evalExprAux] at h
          cases hL : evalExprAux pFuel mod s l with
          | none => simp [hL] at h
          | some lv =>
              cases lv with
              | bool lb =>
                  have hcL := compileExprAux_correct pFuel mod s l (.bool lb) hL
                  cases lb
                  · simp only [hL] at h
                    cases hR : evalExprAux pFuel mod s r with
                    | none => simp [hR] at h
                    | some rv =>
                        cases rv with
                        | bool rb =>
                            have hcR := compileExprAux_correct pFuel mod s r (.bool rb) hR
                            simp [hR] at h; subst h; simp [compileExprAux, evalCExpr, hcL, hcR]
                        | _ => simp [hR] at h
                  · simp [hL] at h; subst h; simp [compileExprAux, evalCExpr, hcL]
              | _ => simp [hL] at h
      | shl =>
          simp only [evalExprAux] at h
          cases hL : evalExprAux pFuel mod s l with
          | none => simp [hL] at h
          | some lv =>
              cases hR : evalExprAux pFuel mod s r with
              | none => simp [hL, hR] at h
              | some rv =>
                  cases lv with
                  | word a =>
                      cases rv with
                      | word b =>
                          simp [hL, hR] at h
                          rcases h with ⟨hLt, rfl⟩
                          have hcL := compileExprAux_correct pFuel mod s l (.word a) hL
                          have hcR := compileExprAux_correct pFuel mod s r (.word b) hR
                          simp [compileExprAux, evalCExpr, hcL, hcR, hLt]
                      | _ => simp [hL, hR] at h
                  | _ => cases rv <;> simp [hL, hR] at h
      | shr =>
          simp only [evalExprAux] at h
          cases hL : evalExprAux pFuel mod s l with
          | none => simp [hL] at h
          | some lv =>
              cases hR : evalExprAux pFuel mod s r with
              | none => simp [hL, hR] at h
              | some rv =>
                  cases lv with
                  | word a =>
                      cases rv with
                      | word b =>
                          simp [hL, hR] at h
                          rcases h with ⟨hLt, rfl⟩
                          have hcL := compileExprAux_correct pFuel mod s l (.word a) hL
                          have hcR := compileExprAux_correct pFuel mod s r (.word b) hR
                          simp [compileExprAux, evalCExpr, hcL, hcR, hLt]
                      | _ => simp [hL, hR] at h
                  | _ => cases rv <;> simp [hL, hR] at h
      | add | sub | mul | div | mod | bitAnd | bitOr | bitXor | lt | le =>
          simp only [evalExprAux] at h
          cases hL : evalExprAux pFuel mod s l with
          | none => simp [hL] at h
          | some lv =>
              cases hR : evalExprAux pFuel mod s r with
              | none => simp [hL, hR] at h
              | some rv =>
                  cases lv with
                  | word a =>
                      cases rv with
                      | word b =>
                          simp [hL, hR] at h
                          have hcL := compileExprAux_correct pFuel mod s l (.word a) hL
                          have hcR := compileExprAux_correct pFuel mod s r (.word b) hR
                          simp [compileExprAux, evalCExpr, hcL, hcR]
                          exact h
                      | _ => simp [hL, hR] at h
                  | _ => cases rv <;> simp [hL, hR] at h
      | eq | ne =>
          simp only [evalExprAux] at h
          cases hL : evalExprAux pFuel mod s l with
          | none => simp [hL] at h
          | some lv =>
              cases hR : evalExprAux pFuel mod s r with
              | none => simp [hL, hR] at h
              | some rv =>
                  cases lv with
                  | word a =>
                      cases rv with
                      | word b =>
                          simp [hL, hR] at h
                          have hcL := compileExprAux_correct pFuel mod s l (.word a) hL
                          have hcR := compileExprAux_correct pFuel mod s r (.word b) hR
                          simp [compileExprAux, evalCExpr, hcL, hcR, h]
                      | _ => simp [hL, hR] at h
                  | bool a =>
                      cases rv with
                      | bool b =>
                          simp [hL, hR] at h
                          have hcL := compileExprAux_correct pFuel mod s l (.bool a) hL
                          have hcR := compileExprAux_correct pFuel mod s r (.bool b) hR
                          simp [compileExprAux, evalCExpr, hcL, hcR, h]
                      | _ => simp [hL, hR] at h
                  | _ => cases rv <;> simp [hL, hR] at h
  | .predCall pName args, v =>
      match pFuel with
      | 0 => by
          intro h
          rw [evalExprAux] at h
          cases hA : evalExprListAux 0 mod s args <;> simp [hA] at h
      | pFuel' + 1 => by
          intro h
          rw [evalExprAux] at h
          cases hArgs : evalExprListAux (pFuel' + 1) mod s args with
          | none => simp [hArgs] at h
          | some vs =>
              simp only [hArgs] at h
              cases hPred : mod.findPred pName with
              | none => simp [hPred] at h
              | some pDecl =>
                  simp only [hPred] at h
                  by_cases hLen : pDecl.params.length = vs.length
                  · have hLenB : (pDecl.params.length == vs.length) = true := beq_iff_eq.mpr hLen
                    simp only [hLenB, ↓reduceIte] at h
                    have hcArgs := compileExprListAux_correct (pFuel' + 1) mod s args vs hArgs
                    have hCArgsLen : (compileExprListAux (pFuel' + 1) mod args).length = vs.length :=
                      evalCExprList_length (compileModule mod) s _ vs hcArgs
                    have hMapLen := compileExprListAux_length (pFuel' + 1) mod args
                    have hArgsLen : args.length = vs.length := by omega
                    have hLenArgsB : (pDecl.params.length == args.length) = true :=
                      beq_iff_eq.mpr (hLen.trans hArgsLen.symm)
                    cases hBody : evalExprAux pFuel' mod
                        (s.forPred (pDecl.params.map (·.name)) vs) pDecl.body with
                    | none => simp [hBody] at h
                    | some bv =>
                        cases bv with
                        | bool b =>
                            simp [hBody] at h
                            subst h
                            have hcBody :=
                              compileExprAux_correct pFuel' mod
                                (s.forPred (pDecl.params.map (·.name)) vs) pDecl.body (.bool b) hBody
                            have hBind :=
                              bindParamList_evalCExprList (compileModule mod) s
                                (pDecl.params.map (·.name))
                                (compileExprListAux (pFuel' + 1) mod args) vs hcArgs
                            have hUnfold :
                                compileExprAux (pFuel' + 1) mod (.predCall pName args) =
                                substCExpr
                                  (bindParamList (pDecl.params.map (·.name))
                                    (compileExprListAux (pFuel' + 1) mod args))
                                  (compileExprAux pFuel' mod pDecl.body) := by
                              conv => lhs; unfold compileExprAux
                              simp [hPred, hLen, hArgsLen]
                            rw [hUnfold]
                            exact evalCExpr_subst (compileModule mod) s
                              (pDecl.params.map (·.name))
                              (compileExprListAux (pFuel' + 1) mod args) vs hBind _ (.bool b) hcBody
                        | _ => simp [hBody] at h
                  · have hLenB : (pDecl.params.length == vs.length) = false :=
                      beq_false_of_ne hLen
                    simp [hLenB] at h
termination_by e _ => (pFuel, sizeOf e)

theorem compileExprListAux_correct (pFuel : Nat) (mod : ModuleIR) (s : State) :
    ∀ (es : List Expr) (vs : List Val),
      evalExprListAux pFuel mod s es = some vs →
      evalCExprList (compileModule mod) s (compileExprListAux pFuel mod es) = some vs
  | [], vs => by
      intro h
      rw [evalExprListAux] at h
      injection h with hEq
      subst hEq
      rw [compileExprListAux, evalCExprList]
  | e :: rest, vs => by
      intro h
      rw [evalExprListAux] at h
      cases hE : evalExprAux pFuel mod s e with
      | none => simp [hE] at h
      | some v =>
          simp only [hE] at h
          cases hRest : evalExprListAux pFuel mod s rest with
          | none => simp [hRest] at h
          | some vsRest =>
              simp [hRest] at h
              subst h
              have hcE := compileExprAux_correct pFuel mod s e v hE
              have hcRest := compileExprListAux_correct pFuel mod s rest vsRest hRest
              rw [compileExprListAux, evalCExprList]
              simp [hcE, hcRest]
termination_by es _ => (pFuel, sizeOf es)
end

/-- Expression semantic preservation: every non-trapping `Zs-0` expression (including
    compile-time-inlined `pred` calls and `#`/`@` `MemRef` lenses) evaluates to the exact
    same value in compiled Freestanding C11. -/
theorem compileExpr_correct (mod : ModuleIR) (s : State) (e : Expr) (v : Val) :
    evalExpr mod s e = some v →
    evalCExpr (compileModule mod) s (compileExpr mod e) = some v :=
  compileExprAux_correct (mod.preds.length + 1) mod s e v

theorem compileExprList_correct (mod : ModuleIR) (s : State) (es : List Expr) (vs : List Val) :
    evalExprList mod s es = some vs →
    evalCExprList (compileModule mod) s (compileExprList mod es) = some vs :=
  compileExprListAux_correct (mod.preds.length + 1) mod s es vs

theorem compileCallee_correct (mod : ModuleIR) (s : State) (callee : Callee) (fnName : String) :
    resolveCallee mod s callee = some fnName →
    resolveCCallee (compileModule mod) s (compileCallee mod callee) = some fnName := by
  cases callee with
  | direct f =>
      intro h; simpa [resolveCallee, compileCallee, resolveCCallee] using h
  | indirect ptrE =>
      intro h
      simp only [resolveCallee] at h
      cases hP : evalExpr mod s ptrE with
      | none => simp [hP] at h
      | some pv =>
          cases pv with
          | fnRef f =>
              simp [hP] at h
              subst h
              have hcP := compileExpr_correct mod s ptrE (.fnRef f) hP
              simp [compileCallee, resolveCCallee, hcP]
          | _ => simp [hP] at h

/-- Helper relation matching non-failing `Zs-0` outcomes to `CExecOutcome`. -/
def SimulatesOutcome (zOut : ExecOutcome) (cOut : CExecOutcome) : Prop :=
  match zOut with
  | .next s'        => cOut = .next s'
  | .returned rv s' => cOut = .returned rv s'
  | .outOfFuel      => cOut = .outOfFuel
  | .mustFail       => True
  | .trap           => True

private theorem compileMust_sim (mod : ModuleIR) (ext : ExtOracle) (fuel : Nat) (s : State) (c : Expr) :
    SimulatesOutcome
      (execStmt mod ext fuel s (.must c))
      (execCStmt (compileModule mod) ext fuel s (compileStmt mod (.must c))) := by
  by_cases hFalse : c = .boolLit false
  · subst hFalse
    simp [execStmt, evalExpr, evalExprAux, SimulatesOutcome]
  · have hComp : compileStmt mod (.must c) = .cSkip := by
      cases c with
      | boolLit b => cases b <;> simp [compileStmt] at hFalse ⊢
      | _ => simp [compileStmt]
    rw [hComp, execCStmt, execStmt]
    cases evalExpr mod s c with
    | none => simp [SimulatesOutcome]
    | some v =>
        cases v with
        | bool b => cases b <;> simp [SimulatesOutcome]
        | _ => simp [SimulatesOutcome]

/-- Multi-Function Forward Simulation Theorem (`Zs-0` -> Freestanding C11):
    Every `Zs-0` execution (across direct calls, indirect `#fn` function-pointer calls,
    `ext fn` hardware boundaries, `#`/`@` `MemRef` pointer writes, and loops) that does not
    `.mustFail` or `.trap` is simulated step-for-step by the `must`-erased and `pred`-erased
    Freestanding C11 output with identical final state and return value. -/
theorem compileStmt_simulation (mod : ModuleIR) (ext : ExtOracle) :
    ∀ (fuel : Nat) (st : Stmt) (s : State),
      SimulatesOutcome
        (execStmt mod ext fuel s st)
        (execCStmt (compileModule mod) ext fuel s (compileStmt mod st)) := by
  intro fuel
  induction fuel with
  | zero =>
      intro st
      induction st with
      | skip =>
          intro s; simp [execStmt, compileStmt, execCStmt, SimulatesOutcome]
      | srcLine _ =>
          intro s; simp [execStmt, compileStmt, execCStmt, SimulatesOutcome]
      | seq s1 s2 ih1 ih2 =>
          intro s
          have h1 := ih1 s
          rw [execStmt, compileStmt, execCStmt]
          cases hZ1 : execStmt mod ext 0 s s1 <;> simp [hZ1, SimulatesOutcome] at h1 ⊢
          · rw [h1]; exact ih2 _
          · rw [h1]
          · rw [h1]
      | letBind x e ty =>
          intro s
          rw [execStmt, compileStmt, execCStmt]
          cases hE : evalExpr mod s e with
          | none => simp [SimulatesOutcome]
          | some v =>
              have hcE := compileExpr_correct mod s e v hE
              simp [hcE, SimulatesOutcome]
      | letTmp idx e ty =>
          intro s
          rw [execStmt, compileStmt, execCStmt]
          cases hE : evalExpr mod s e with
          | none => simp [SimulatesOutcome]
          | some v =>
              have hcE := compileExpr_correct mod s e v hE
              simp [hcE, SimulatesOutcome]
      | assignVar x e =>
          intro s
          rw [execStmt, compileStmt, execCStmt]
          cases hE : evalExpr mod s e with
          | none => simp [SimulatesOutcome]
          | some v =>
              have hcE := compileExpr_correct mod s e v hE
              simp [hcE, SimulatesOutcome]
      | assignTmp idx e =>
          intro s
          rw [execStmt, compileStmt, execCStmt]
          cases hE : evalExpr mod s e with
          | none => simp [SimulatesOutcome]
          | some v =>
              have hcE := compileExpr_correct mod s e v hE
              simp [hcE, SimulatesOutcome]
      | storeMem r idxE valE =>
          intro s
          rw [execStmt, compileStmt, execCStmt]
          cases hI : evalExpr mod s idxE with
          | none => simp [SimulatesOutcome]
          | some iv =>
              cases iv with
              | word idx =>
                  have hcI := compileExpr_correct mod s idxE (.word idx) hI
                  simp only [hcI]
                  by_cases hLt : idx < s.memCap r
                  · simp only [hLt, ↓reduceIte]
                    cases hV : evalExpr mod s valE with
                    | none => simp [SimulatesOutcome]
                    | some vv =>
                        cases vv with
                        | word w =>
                            have hcV := compileExpr_correct mod s valE (.word w) hV
                            simp [hcV, SimulatesOutcome]
                        | _ => simp [SimulatesOutcome]
                  · simp [hLt, SimulatesOutcome]
              | _ => simp [SimulatesOutcome]
      | storeDeref ptrE valE =>
          intro s
          rw [execStmt, compileStmt, execCStmt]
          cases hP : evalExpr mod s ptrE with
          | none => simp [SimulatesOutcome]
          | some pv =>
              cases pv with
              | ref r =>
                  have hcP := compileExpr_correct mod s ptrE (.ref r) hP
                  simp only [hcP]
                  cases hV : evalExpr mod s valE with
                  | none => simp [SimulatesOutcome]
                  | some v =>
                      have hcV := compileExpr_correct mod s valE v hV
                      simp only [hcV]
                      cases s.writeRef r v <;> simp [SimulatesOutcome]
              | _ => simp [SimulatesOutcome]
      | callStmt dest callee args =>
          intro s; simp [execStmt, compileStmt, execCStmt, SimulatesOutcome]
      | must c =>
          intro s; exact compileMust_sim mod ext 0 s c
      | ite c tBr eBr ihT ihE =>
          intro s
          rw [execStmt, compileStmt, execCStmt]
          cases hC : evalExpr mod s c with
          | none => simp [SimulatesOutcome]
          | some cv =>
              cases cv with
              | bool b =>
                  have hcC := compileExpr_correct mod s c (.bool b) hC
                  cases b <;> simp [hcC]
                  · exact ihE s
                  · exact ihT s
              | _ => simp [SimulatesOutcome]
      | whileLoop c body _ihB =>
          intro s; simp [execStmt, compileStmt, execCStmt, SimulatesOutcome]
      | ret optE =>
          intro s
          cases optE with
          | none => simp [execStmt, compileStmt, execCStmt, SimulatesOutcome]
          | some e =>
              rw [execStmt, compileStmt, execCStmt]
              cases hE : evalExpr mod s e with
              | none => simp [SimulatesOutcome]
              | some v =>
                  have hcE := compileExpr_correct mod s e v hE
                  simp [hcE, SimulatesOutcome]
  | succ fuel' ihFuel =>
      intro st
      induction st with
      | skip =>
          intro s; simp [execStmt, compileStmt, execCStmt, SimulatesOutcome]
      | srcLine _ =>
          intro s; simp [execStmt, compileStmt, execCStmt, SimulatesOutcome]
      | seq s1 s2 ih1 ih2 =>
          intro s
          have h1 := ih1 s
          rw [execStmt, compileStmt, execCStmt]
          cases hZ1 : execStmt mod ext (fuel' + 1) s s1 <;> simp [hZ1, SimulatesOutcome] at h1 ⊢
          · rw [h1]; exact ih2 _
          · rw [h1]
          · rw [h1]
      | letBind x e ty =>
          intro s
          rw [execStmt, compileStmt, execCStmt]
          cases hE : evalExpr mod s e with
          | none => simp [SimulatesOutcome]
          | some v =>
              have hcE := compileExpr_correct mod s e v hE
              simp [hcE, SimulatesOutcome]
      | letTmp idx e ty =>
          intro s
          rw [execStmt, compileStmt, execCStmt]
          cases hE : evalExpr mod s e with
          | none => simp [SimulatesOutcome]
          | some v =>
              have hcE := compileExpr_correct mod s e v hE
              simp [hcE, SimulatesOutcome]
      | assignVar x e =>
          intro s
          rw [execStmt, compileStmt, execCStmt]
          cases hE : evalExpr mod s e with
          | none => simp [SimulatesOutcome]
          | some v =>
              have hcE := compileExpr_correct mod s e v hE
              simp [hcE, SimulatesOutcome]
      | assignTmp idx e =>
          intro s
          rw [execStmt, compileStmt, execCStmt]
          cases hE : evalExpr mod s e with
          | none => simp [SimulatesOutcome]
          | some v =>
              have hcE := compileExpr_correct mod s e v hE
              simp [hcE, SimulatesOutcome]
      | storeMem r idxE valE =>
          intro s
          rw [execStmt, compileStmt, execCStmt]
          cases hI : evalExpr mod s idxE with
          | none => simp [SimulatesOutcome]
          | some iv =>
              cases iv with
              | word idx =>
                  have hcI := compileExpr_correct mod s idxE (.word idx) hI
                  simp only [hcI]
                  by_cases hLt : idx < s.memCap r
                  · simp only [hLt, ↓reduceIte]
                    cases hV : evalExpr mod s valE with
                    | none => simp [SimulatesOutcome]
                    | some vv =>
                        cases vv with
                        | word w =>
                            have hcV := compileExpr_correct mod s valE (.word w) hV
                            simp [hcV, SimulatesOutcome]
                        | _ => simp [SimulatesOutcome]
                  · simp [hLt, SimulatesOutcome]
              | _ => simp [SimulatesOutcome]
      | storeDeref ptrE valE =>
          intro s
          rw [execStmt, compileStmt, execCStmt]
          cases hP : evalExpr mod s ptrE with
          | none => simp [SimulatesOutcome]
          | some pv =>
              cases pv with
              | ref r =>
                  have hcP := compileExpr_correct mod s ptrE (.ref r) hP
                  simp only [hcP]
                  cases hV : evalExpr mod s valE with
                  | none => simp [SimulatesOutcome]
                  | some v =>
                      have hcV := compileExpr_correct mod s valE v hV
                      simp only [hcV]
                      cases s.writeRef r v <;> simp [SimulatesOutcome]
              | _ => simp [SimulatesOutcome]
      | callStmt dest callee args =>
          intro s
          rw [execStmt, compileStmt, execCStmt]
          cases hCal : resolveCallee mod s callee with
          | none => simp [SimulatesOutcome]
          | some fnName =>
              cases hArgs : evalExprList mod s args with
              | none => simp [SimulatesOutcome]
              | some argVals =>
                  have hcCal := compileCallee_correct mod s callee fnName hCal
                  have hcArgs := compileExprList_correct mod s args argVals hArgs
                  simp only [hcCal, hcArgs]
                  cases hFn : mod.findFn fnName with
                  | some fnDecl =>
                      simp only [findFn_compileModule, hFn, Option.map]
                      by_cases hLen : (argVals.length == fnDecl.params.length) = true
                      · simp only [compileFn, hLen, ↓reduceIte]
                        have hBodySim :=
                          ihFuel fnDecl.body (s.pushCallFrame (fnDecl.params.map (·.name)) argVals)
                        cases hZB : execStmt mod ext fuel'
                            (s.pushCallFrame (fnDecl.params.map (·.name)) argVals) fnDecl.body with
                        | next sAfter =>
                            simp only [hZB, SimulatesOutcome] at hBodySim
                            rw [hBodySim]
                            dsimp only
                            by_cases hVoid : fnDecl.retType.isNone = true
                            · simp only [hVoid, ↓reduceIte]
                              cases applyCallDest (sAfter.popCallFrame s) dest none none <;>
                                simp [SimulatesOutcome]
                            · simp [hVoid, SimulatesOutcome]
                        | returned retVal sAfter =>
                            simp only [hZB, SimulatesOutcome] at hBodySim
                            rw [hBodySim]
                            dsimp only
                            cases applyCallDest (sAfter.popCallFrame s) dest fnDecl.retType retVal <;>
                              simp [SimulatesOutcome]
                        | mustFail =>
                            simp [SimulatesOutcome]
                        | trap =>
                            simp [SimulatesOutcome]
                        | outOfFuel =>
                            simp only [hZB, SimulatesOutcome] at hBodySim
                            rw [hBodySim]
                            simp [SimulatesOutcome]
                      · simp [hLen, SimulatesOutcome]
                  | none =>
                      simp only [findFn_compileModule, hFn, Option.map, findExtFn_compileModule]
                      cases hExt : mod.findExtFn fnName with
                      | none => simp [SimulatesOutcome]
                      | some extDecl =>
                          by_cases hLen : (argVals.length == extDecl.params.length) = true
                          · simp only [hLen, ↓reduceIte]
                            cases hPre : evalExtPre mod extDecl argVals s with
                            | none => simp [SimulatesOutcome]
                            | some bPre =>
                                cases bPre
                                · simp [SimulatesOutcome]
                                · cases hOracle : ext extDecl.name argVals s.scrubTemps with
                                  | none => simp [SimulatesOutcome]
                                  | some pair =>
                                      rcases pair with ⟨retVal, sRawPost⟩
                                      dsimp only
                                      cases applyCallDest (mergeExtState s sRawPost) dest extDecl.retType retVal <;>
                                        simp [SimulatesOutcome]
                          · simp [hLen, SimulatesOutcome]
      | must c =>
          intro s; exact compileMust_sim mod ext (fuel' + 1) s c
      | ite c tBr eBr ihT ihE =>
          intro s
          rw [execStmt, compileStmt, execCStmt]
          cases hC : evalExpr mod s c with
          | none => simp [SimulatesOutcome]
          | some cv =>
              cases cv with
              | bool b =>
                  have hcC := compileExpr_correct mod s c (.bool b) hC
                  cases b <;> simp [hcC]
                  · exact ihE s
                  · exact ihT s
              | _ => simp [SimulatesOutcome]
      | whileLoop c body _ihB =>
          intro s
          rw [execStmt, compileStmt, execCStmt]
          cases hC : evalExpr mod s c with
          | none => simp [SimulatesOutcome]
          | some cv =>
              cases cv with
              | bool b =>
                  have hcC := compileExpr_correct mod s c (.bool b) hC
                  cases b
                  · simp [hcC, SimulatesOutcome]
                  · simp only [hcC]
                    have hBody := ihFuel body s
                    cases hZB : execStmt mod ext fuel' s body <;>
                      simp [hZB, SimulatesOutcome] at hBody ⊢
                    · rw [hBody]
                      exact ihFuel (.whileLoop c body) _
                    · rw [hBody]
                    · rw [hBody]
              | _ => simp [SimulatesOutcome]
      | ret optE =>
          intro s
          cases optE with
          | none => simp [execStmt, compileStmt, execCStmt, SimulatesOutcome]
          | some e =>
              rw [execStmt, compileStmt, execCStmt]
              cases hE : evalExpr mod s e with
              | none => simp [SimulatesOutcome]
              | some v =>
                  have hcE := compileExpr_correct mod s e v hE
                  simp [hcE, SimulatesOutcome]

/-- Target C11 outcome safety predicate: `.ub` is impossible and specifications `Q`/`R` hold! -/
def SafeCOutcome (cOut : CExecOutcome) (Q : State → Prop) (R : Option Val → State → Prop) : Prop :=
  match cOut with
  | .next s'        => Q s'
  | .returned rv s' => R rv s'
  | .outOfFuel      => True
  | .ub             => False

/-- END-TO-END PROVING COMPILER THEOREM (`Zs-0` ModuleIR -> `must`-Erased Freestanding C11):
    For any verified `Zs-0` module (`ModuleVerified mod specs`), conforming external ABI
    (`ExtConforms mod ext`), and statement `st` whose VC `wpStmt mod specs st Q R s` holds,
    executing the `must`-erased and `pred`-erased Freestanding C11 code `compileStmt mod st`
    inside `compileModule mod`:
    1. NEVER triggers C Undefined Behavior (`.ub` is mathematically unreachable).
    2. Satisfies postcondition `Q` on normal completion and `R` on return! -/
theorem verified_c_compilation_sound
    (mod : ModuleIR) (specs : FnSpecEnv) (ext : ExtOracle)
    (hMod : ModuleVerified mod specs)
    (hExt : ExtConforms mod ext)
    (fuel : Nat) (st : Stmt) (s : State)
    (Q : State → Prop) (R : Option Val → State → Prop)
    (hWP : wpStmt mod specs st Q R s) :
    SafeCOutcome (execCStmt (compileModule mod) ext fuel s (compileStmt mod st)) Q R := by
  have hSafeZ := vc_soundness mod specs ext hMod hExt fuel st s Q R hWP
  have hSim := compileStmt_simulation mod ext fuel st s
  cases hZ : execStmt mod ext fuel s st <;>
    simp [hZ, SafeOutcome] at hSafeZ <;>
    simp [hZ, SimulatesOutcome] at hSim
  · rw [hSim]; simp [SafeCOutcome, hSafeZ]
  · rw [hSim]; simp [SafeCOutcome, hSafeZ]
  · rw [hSim]; simp [SafeCOutcome]

/-- COMPOSITIONAL MULTI-FILE PROVING COMPILER THEOREM (`import` -> Freestanding C11, `0` `sorry`):
    When an imported dependency `dep` has already been verified standalone (`ModuleVerified dep specs`)
    and an importing module `app` verifies ONLY its own local functions in `dep.link app`
    (`LocalFnsVerified (dep.link app) specs app`), compiling the linked multi-module program
    `compileModule (dep.link app)` to `must`-erased and `pred`-erased Freestanding C11 guarantees:
    1. Zero C Undefined Behavior (`.ub` is mathematically unreachable across all cross-module calls).
    2. Exact postcondition preservation (`Q` on fallthrough, `R` on return). -/
theorem compositional_c_compilation_sound
    (dep app : ModuleIR) (specs : FnSpecEnv) (ext : ExtOracle)
    (hNoShadow : ∀ fn ∈ app.fns, dep.findExtFn fn.name = none)
    (hClosed : ExtPostsClosed dep)
    (hDep : ModuleVerified dep specs)
    (hAppLocal : LocalFnsVerified (dep.link app) specs app)
    (hExt : ExtConforms (dep.link app) ext)
    (fuel : Nat) (st : Stmt) (s : State)
    (Q : State → Prop) (R : Option Val → State → Prop)
    (hWP : wpStmt (dep.link app) specs st Q R s) :
    SafeCOutcome
      (execCStmt (compileModule (dep.link app)) ext fuel s (compileStmt (dep.link app) st))
      Q R :=
  verified_c_compilation_sound
    (dep.link app) specs ext
    (compositional_module_verified dep app specs hNoShadow hClosed hDep hAppLocal)
    hExt fuel st s Q R hWP

/- =========================================================================
   ANF Left-to-Right Call Sequencing Semantics & Soundness Proof
   ========================================================================= -/

/-- Agreement on all user-visible state components (allowing compiler-internal ANF
    temporaries `temps` to differ). -/
structure SameUserState (s1 s2 : State) : Prop where
  curFrame : s1.curFrame = s2.curFrame
  frames   : s1.frames = s2.frames
  mem      : s1.mem = s2.mem
  memCap   : s1.memCap = s2.memCap
  consts   : s1.consts = s2.consts
  predVars : s1.predVars = s2.predVars

theorem SameUserState.refl (s : State) : SameUserState s s :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem SameUserState.trans {s1 s2 s3 : State}
    (h12 : SameUserState s1 s2) (h23 : SameUserState s2 s3) : SameUserState s1 s3 :=
  ⟨h12.curFrame.trans h23.curFrame,
   h12.frames.trans h23.frames,
   h12.mem.trans h23.mem,
   h12.memCap.trans h23.memCap,
   h12.consts.trans h23.consts,
   h12.predVars.trans h23.predVars⟩

theorem SameUserState.setTmp_right {s1 s2 : State} (h : SameUserState s1 s2) (idx : Nat) (v : Val) :
    SameUserState s1 (s2.setTmp idx v) :=
  ⟨h.curFrame, h.frames, h.mem, h.memCap, h.consts, h.predVars⟩

theorem SameUserState.pushCallFrame_eq {s1 s2 : State} (h : SameUserState s1 s2)
    (ps : List String) (vs : List Val) :
    s1.pushCallFrame ps vs = s2.pushCallFrame ps vs := by
  cases s1; cases s2
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  rfl

theorem SameUserState.scrubTemps_eq {s1 s2 : State} (h : SameUserState s1 s2) :
    s1.scrubTemps = s2.scrubTemps := by
  cases s1; cases s2
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  rfl

theorem SameUserState.readRef_eq {s1 s2 : State} (h : SameUserState s1 s2) (r : MemRef) :
    s1.readRef r = s2.readRef r := by
  cases s1; cases s2
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  rfl

theorem SameUserState.popCallFrame_congr {s1 s2 : State} (h : SameUserState s1 s2) (sAfter : State) :
    SameUserState (sAfter.popCallFrame s1) (sAfter.popCallFrame s2) := by
  cases s1; cases s2
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem SameUserState.mergeExtState_congr {s1 s2 : State} (h : SameUserState s1 s2) (sRaw : State) :
    SameUserState (mergeExtState s1 sRaw) (mergeExtState s2 sRaw) := by
  cases s1; cases s2
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Pure operator value evaluator for eager binary operators (`op ≠ .logAnd` and `op ≠ .logOr`). -/
def evalBinOpVals (op : BinOp) (vL vR : Val) : Option Val :=
  match vL, vR with
  | .word a, .word b =>
      match op with
      | .add    => some (.word (a + b))
      | .sub    => some (.word (a - b))
      | .mul    => some (.word (a * b))
      | .div    => if b == 0#64 then none else some (.word (a / b))
      | .mod    => if b == 0#64 then none else some (.word (a % b))
      | .bitAnd => some (.word (a &&& b))
      | .bitOr  => some (.word (a ||| b))
      | .bitXor => some (.word (a ^^^ b))
      | .shl    => if b < 64#64 then some (.word (a <<< b)) else none
      | .shr    => if b < 64#64 then some (.word (a >>> b)) else none
      | .eq     => some (.bool (a == b))
      | .ne     => some (.bool (a != b))
      | .lt     => some (.bool (a < b))
      | .le     => some (.bool (a <= b))
      | _       => none
  | .bool a, .bool b =>
      match op with
      | .eq => some (.bool (a == b))
      | .ne => some (.bool (a != b))
      | _   => none
  | _, _ => none

/-- Executes a single resolved call `(fnName, argVals)` returning `some (v, sPost)` for
    value-returning calls inside `SurfaceExpr.call`. -/
def execSurfaceCallVal (mod : ModuleIR) (ext : ExtOracle) (fuel : Nat) (s : State)
    (retTy : PhysType) (fnName : String) (argVals : List Val) : Option (Val × State) :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
      match mod.findFn fnName with
      | some fnDecl =>
          if argVals.length == fnDecl.params.length then
            let sCall := s.pushCallFrame (fnDecl.params.map (·.name)) argVals
            match execStmt mod ext fuel' sCall fnDecl.body with
            | .returned (some v) sAfter =>
                if fnDecl.retType.isSome then
                  some (v, sAfter.popCallFrame s)
                else
                  none
            | _ => none
          else
            none
      | none =>
          match mod.findExtFn fnName with
          | some extDecl =>
              if argVals.length == extDecl.params.length then
                match evalExtPre mod extDecl argVals s with
                | some true =>
                    match ext extDecl.name argVals s.scrubTemps with
                    | some (some v, sRawPost) =>
                        if extDecl.retType.isSome then
                          let _ := retTy
                          some (v, mergeExtState s sRawPost)
                        else
                          none
                    | _ => none
                | _ => none
              else
                none
          | none => none

mutual
/-- Reference left-to-right operational semantics for `SurfaceExpr` with nested stateful calls. -/
def evalSurfaceExpr (mod : ModuleIR) (ext : ExtOracle) (fuel : Nat) (s : State) :
    SurfaceExpr → Option (Val × State)
  | .wordLit w => some (.word w, s)
  | .boolLit b => some (.bool b, s)
  | .var x _ =>
      match s.frames s.curFrame x with
      | some v => some (v, s)
      | none   => none
  | .constVar c _ =>
      match s.consts c with
      | some v => some (v, s)
      | none   => none
  | .memLoad r idx _ =>
      match evalSurfaceExpr mod ext fuel s idx with
      | some (.word i, s1) =>
          if i < s1.memCap r then some (.word (s1.mem r i), s1) else none
      | _ => none
  | .refVar x _ =>
      if (s.frames s.curFrame x).isSome then
        some (.ref (.frameLocal s.curFrame x), s)
      else
        none
  | .refMem r idx _ =>
      match evalSurfaceExpr mod ext fuel s idx with
      | some (.word i, s1) =>
          if i < s1.memCap r then some (.ref (.memCell r i), s1) else none
      | _ => none
  | .fnRef f _ _ =>
      if (mod.findFn f).isSome || (mod.findExtFn f).isSome then
        some (.fnRef f, s)
      else
        none
  | .deref ptr _ =>
      match evalSurfaceExpr mod ext fuel s ptr with
      | some (.ref r, s1) =>
          match s1.readRef r with
          | some v => some (v, s1)
          | none   => none
      | _ => none
  | .unary op arg =>
      match evalSurfaceExpr mod ext fuel s arg with
      | some (vA, s1) =>
          match op, vA with
          | .neg,    .word w => some (.word (-w), s1)
          | .bitNot, .word w => some (.word (~~~w), s1)
          | .logNot, .bool b => some (.bool (!b), s1)
          | _,       _       => none
      | none => none
  | .binary .logAnd lhs rhs =>
      match evalSurfaceExpr mod ext fuel s lhs with
      | some (.bool false, s1) => some (.bool false, s1)
      | some (.bool true, s1)  =>
          match evalSurfaceExpr mod ext fuel s1 rhs with
          | some (.bool rb, s2) => some (.bool rb, s2)
          | _                   => none
      | _ => none
  | .binary .logOr lhs rhs =>
      match evalSurfaceExpr mod ext fuel s lhs with
      | some (.bool true, s1)  => some (.bool true, s1)
      | some (.bool false, s1) =>
          match evalSurfaceExpr mod ext fuel s1 rhs with
          | some (.bool rb, s2) => some (.bool rb, s2)
          | _                   => none
      | _ => none
  | .binary op lhs rhs =>
      match evalSurfaceExpr mod ext fuel s lhs with
      | some (vL, s1) =>
          match evalSurfaceExpr mod ext fuel s1 rhs with
          | some (vR, s2) =>
              match evalBinOpVals op vL vR with
              | some vRes => some (vRes, s2)
              | none      => none
          | none => none
      | none => none
  | .predCall pName args =>
      match evalSurfaceExprList mod ext fuel s args with
      | some (vs, s1) =>
          match mod.findPred pName with
          | some pDecl =>
              if pDecl.params.length == vs.length then
                match evalExprAux mod.preds.length mod
                    (s1.forPred (pDecl.params.map (·.name)) vs) pDecl.body with
                | some (.bool b) => some (.bool b, s1)
                | _ => none
              else
                none
          | none => none
      | none => none
  | .call retTy callee args =>
      match evalSurfaceCallee mod ext fuel s callee with
      | some (fnName, s1) =>
          match evalSurfaceExprList mod ext fuel s1 args with
          | some (argVals, s2) =>
              execSurfaceCallVal mod ext fuel s2 retTy fnName argVals
          | none => none
      | none => none
termination_by se => sizeOf se

def evalSurfaceCallee (mod : ModuleIR) (ext : ExtOracle) (fuel : Nat) (s : State) :
    SurfaceCallee → Option (String × State)
  | .direct fnName => some (fnName, s)
  | .indirect ptr _ =>
      match evalSurfaceExpr mod ext fuel s ptr with
      | some (.fnRef fnName, s1) => some (fnName, s1)
      | _ => none
termination_by sc => sizeOf sc

def evalSurfaceExprList (mod : ModuleIR) (ext : ExtOracle) (fuel : Nat) (s : State) :
    List SurfaceExpr → Option (List Val × State)
  | [] => some ([], s)
  | a :: as =>
      match evalSurfaceExpr mod ext fuel s a with
      | some (v, s1) =>
          match evalSurfaceExprList mod ext fuel s1 as with
          | some (vs, s2) => some (v :: vs, s2)
          | none => none
      | none => none
termination_by as => sizeOf as
end

mutual
theorem anfExpr_ctr_le : ∀ (ctr : Nat) (se : SurfaceExpr), ctr ≤ (anfExpr ctr se).2.2
  | ctr, .wordLit _ => by simp [anfExpr]
  | ctr, .boolLit _ => by simp [anfExpr]
  | ctr, .var _ _ => by simp [anfExpr]
  | ctr, .constVar _ _ => by simp [anfExpr]
  | ctr, .memLoad _ idx _ => by
      have h1 := anfExpr_ctr_le ctr idx
      unfold anfExpr; dsimp only; omega
  | ctr, .refVar _ _ => by simp [anfExpr]
  | ctr, .refMem _ idx _ => by
      have h1 := anfExpr_ctr_le ctr idx
      unfold anfExpr; dsimp only; omega
  | ctr, .fnRef _ _ _ => by simp [anfExpr]
  | ctr, .deref ptr _ => by
      have h1 := anfExpr_ctr_le ctr ptr
      unfold anfExpr; dsimp only; omega
  | ctr, .unary _ arg => by
      have h1 := anfExpr_ctr_le ctr arg
      unfold anfExpr; dsimp only; omega
  | ctr, .binary op lhs rhs => by
      cases op <;> (
        have h1 := anfExpr_ctr_le ctr lhs
        have h2 := anfExpr_ctr_le ((anfExpr ctr lhs).2.2 + 1) rhs
        unfold anfExpr; dsimp only; omega)
  | ctr, .predCall _ args => by
      have h1 := anfExprList_ctr_le ctr args
      unfold anfExpr; dsimp only; omega
  | ctr, .call _ callee args => by
      have h1 := anfCallee_ctr_le ctr callee
      have h2 := anfExprList_ctr_le (anfCallee ctr callee).2.2 args
      unfold anfExpr; dsimp only; omega
termination_by _ se => sizeOf se

theorem anfCallee_ctr_le : ∀ (ctr : Nat) (sc : SurfaceCallee), ctr ≤ (anfCallee ctr sc).2.2
  | ctr, .direct _ => by simp [anfCallee]
  | ctr, .indirect ptr _ => by
      have h1 := anfExpr_ctr_le ctr ptr
      unfold anfCallee; dsimp only; omega
termination_by _ sc => sizeOf sc

theorem anfExprList_ctr_le : ∀ (ctr : Nat) (ses : List SurfaceExpr), ctr ≤ (anfExprList ctr ses).2.2
  | ctr, [] => by simp [anfExprList]
  | ctr, a :: as => by
      have h1 := anfExpr_ctr_le ctr a
      have h2 := anfExprList_ctr_le ((anfExpr ctr a).2.2 + 1) as
      unfold anfExprList; dsimp only; omega
termination_by _ as => sizeOf as
end

mutual
private theorem evalExprAux_pred_sameUser (pFuel : Nat) (mod : ModuleIR) :
    ∀ (s1 s2 : State) (pEnv : String → Option Val) (e : Expr),
      s1.predVars = some pEnv →
      SameUserState s1 s2 →
      evalExprAux pFuel mod s1 e = evalExprAux pFuel mod s2 e
  | s1, s2, pEnv, .wordLit _, _, _ => by simp [evalExprAux]
  | s1, s2, pEnv, .boolLit _, _, _ => by simp [evalExprAux]
  | s1, s2, pEnv, .var x, hP1, hSame => by
      have hP2 : s2.predVars = some pEnv := hSame.predVars.symm.trans hP1
      simp [evalExprAux, hP1, hP2]
  | s1, s2, pEnv, .tmp idx, hP1, hSame => by
      have hP2 : s2.predVars = some pEnv := hSame.predVars.symm.trans hP1
      simp [evalExprAux, hP1, hP2]
  | s1, s2, pEnv, .constVar c, _, hSame => by
      simp [evalExprAux, hSame.consts]
  | s1, s2, pEnv, .memLoad r idx, hP1, hSame => by
      have ih := evalExprAux_pred_sameUser pFuel mod s1 s2 pEnv idx hP1 hSame
      simp [evalExprAux, ih, hSame.memCap, hSame.mem]
  | s1, s2, pEnv, .refVar x, hP1, hSame => by
      have hP2 : s2.predVars = some pEnv := hSame.predVars.symm.trans hP1
      simp [evalExprAux, hP1, hP2]
  | s1, s2, pEnv, .refMem r idx, hP1, hSame => by
      have ih := evalExprAux_pred_sameUser pFuel mod s1 s2 pEnv idx hP1 hSame
      simp [evalExprAux, ih, hSame.memCap]
  | s1, s2, pEnv, .fnRef f, _, _ => by simp [evalExprAux]
  | s1, s2, pEnv, .deref ptr, hP1, hSame => by
      have ih := evalExprAux_pred_sameUser pFuel mod s1 s2 pEnv ptr hP1 hSame
      rw [evalExprAux, evalExprAux, ih]
      cases evalExprAux pFuel mod s2 ptr with
      | none => rfl
      | some v => cases v <;> simp [hSame.readRef_eq]
  | s1, s2, pEnv, .unary op arg, hP1, hSame => by
      have ih := evalExprAux_pred_sameUser pFuel mod s1 s2 pEnv arg hP1 hSame
      unfold evalExprAux
      rw [ih]
  | s1, s2, pEnv, .binary op l r, hP1, hSame => by
      have ihL := evalExprAux_pred_sameUser pFuel mod s1 s2 pEnv l hP1 hSame
      have ihR := evalExprAux_pred_sameUser pFuel mod s1 s2 pEnv r hP1 hSame
      cases op <;> simp [evalExprAux, ihL, ihR]
  | s1, s2, pEnv, .predCall pName args, hP1, hSame =>
      match pFuel with
      | 0 => by
          have ihA := evalExprListAux_pred_sameUser 0 mod s1 s2 pEnv args hP1 hSame
          unfold evalExprAux
          rw [ihA]
      | pFuel' + 1 => by
          have ihA := evalExprListAux_pred_sameUser (pFuel' + 1) mod s1 s2 pEnv args hP1 hSame
          unfold evalExprAux
          rw [ihA]
          cases evalExprListAux (pFuel' + 1) mod s2 args with
          | none => rfl
          | some vs =>
              cases mod.findPred pName with
              | none => rfl
              | some pDecl =>
                  dsimp only
                  by_cases hL : (pDecl.params.length == vs.length) = true
                  · simp only [hL, ↓reduceIte]
                    have hSamePred : SameUserState
                        (s1.forPred (pDecl.params.map (·.name)) vs)
                        (s2.forPred (pDecl.params.map (·.name)) vs) :=
                      ⟨hSame.curFrame, hSame.frames, hSame.mem, hSame.memCap, hSame.consts, rfl⟩
                    have ihB := evalExprAux_pred_sameUser pFuel' mod
                      (s1.forPred (pDecl.params.map (·.name)) vs)
                      (s2.forPred (pDecl.params.map (·.name)) vs)
                      (bindParamList (pDecl.params.map (·.name)) vs)
                      pDecl.body rfl hSamePred
                    rw [ihB]
                  · simp [hL]
termination_by _ _ _ e => (pFuel, sizeOf e)

private theorem evalExprListAux_pred_sameUser (pFuel : Nat) (mod : ModuleIR) :
    ∀ (s1 s2 : State) (pEnv : String → Option Val) (es : List Expr),
      s1.predVars = some pEnv →
      SameUserState s1 s2 →
      evalExprListAux pFuel mod s1 es = evalExprListAux pFuel mod s2 es
  | _, _, _, [], _, _ => by simp [evalExprListAux]
  | s1, s2, pEnv, e :: rest, hP1, hSame => by
      have ihH := evalExprAux_pred_sameUser pFuel mod s1 s2 pEnv e hP1 hSame
      have ihT := evalExprListAux_pred_sameUser pFuel mod s1 s2 pEnv rest hP1 hSame
      simp [evalExprListAux, ihH, ihT]
termination_by _ _ _ es => (pFuel, sizeOf es)
end

private theorem evalExpr_binOpVals (mod : ModuleIR) (s : State) (op : BinOp)
    (eL eR : Expr) (vL vR : Val)
    (hNotAnd : op ≠ .logAnd) (hNotOr : op ≠ .logOr)
    (hL : evalExpr mod s eL = some vL) (hR : evalExpr mod s eR = some vR) :
    evalExpr mod s (.binary op eL eR) = evalBinOpVals op vL vR := by
  simp only [evalExpr] at hL hR ⊢
  cases op <;> try contradiction
  all_goals
    cases vL <;> cases vR <;> simp [evalExprAux, hL, hR, evalBinOpVals]

mutual
/-- ANF Left-to-Right Call Sequencing Soundness Theorem (`0` `sorry`):
    Lowering any `SurfaceExpr` (with arbitrary nested stateful calls, short-circuit `&&`/`||`,
    `#`/`@` pointer accesses, and `pred` calls) via `anfExpr` produces an ANF Core `Stmt` +
    pure `Expr` that executes in `execStmt` to the exact same value and user-visible `State`
    as direct left-to-right surface evaluation `evalSurfaceExpr`, while preserving all earlier
    ANF temporaries (`< ctr`). -/
theorem anfExpr_sound (mod : ModuleIR) (ext : ExtOracle) (fuel : Nat) :
    ∀ (ctr : Nat) (se : SurfaceExpr) (sSurf sANF : State) (v : Val) (sSurf' : State),
      sSurf.predVars = none →
      SameUserState sSurf sANF →
      evalSurfaceExpr mod ext fuel sSurf se = some (v, sSurf') →
      ∃ sANF',
        execStmt mod ext fuel sANF (anfExpr ctr se).1 = .next sANF' ∧
        evalExpr mod sANF' (anfExpr ctr se).2.1 = some v ∧
        sANF'.predVars = none ∧
        SameUserState sSurf' sANF' ∧
        (∀ k, k < ctr → sANF'.temps sANF'.curFrame k = sANF.temps sANF.curFrame k)
  | ctr, .wordLit w, sSurf, sANF, v, sSurf', hPV, hSame, hEv => by
      simp [evalSurfaceExpr] at hEv
      rcases hEv with ⟨rfl, rfl⟩
      refine ⟨sANF, by simp [anfExpr, execStmt], by simp [anfExpr, evalExpr, evalExprAux],
        hSame.predVars.symm.trans hPV, hSame, fun _ _ => rfl⟩
  | ctr, .boolLit b, sSurf, sANF, v, sSurf', hPV, hSame, hEv => by
      simp [evalSurfaceExpr] at hEv
      rcases hEv with ⟨rfl, rfl⟩
      refine ⟨sANF, by simp [anfExpr, execStmt], by simp [anfExpr, evalExpr, evalExprAux],
        hSame.predVars.symm.trans hPV, hSame, fun _ _ => rfl⟩
  | ctr, .var x _, sSurf, sANF, v, sSurf', hPV, hSame, hEv => by
      simp only [evalSurfaceExpr] at hEv
      cases hLookup : sSurf.frames sSurf.curFrame x with
      | none => simp [hLookup] at hEv
      | some vx =>
          simp [hLookup] at hEv
          rcases hEv with ⟨rfl, rfl⟩
          have hPV2 : sANF.predVars = none := hSame.predVars.symm.trans hPV
          have hL2 : sANF.frames sANF.curFrame x = some vx := by
            rw [← hSame.frames, ← hSame.curFrame]; exact hLookup
          refine ⟨sANF, by simp [anfExpr, execStmt], ?_, hPV2, hSame, fun _ _ => rfl⟩
          simp [anfExpr, evalExpr, evalExprAux, hPV2, hL2]
  | ctr, .constVar c _, sSurf, sANF, v, sSurf', hPV, hSame, hEv => by
      simp only [evalSurfaceExpr] at hEv
      cases hC : sSurf.consts c with
      | none => simp [hC] at hEv
      | some vc =>
          simp [hC] at hEv
          rcases hEv with ⟨rfl, rfl⟩
          have hPV2 : sANF.predVars = none := hSame.predVars.symm.trans hPV
          refine ⟨sANF, by simp [anfExpr, execStmt], ?_, hPV2, hSame, fun _ _ => rfl⟩
          simp [anfExpr, evalExpr, evalExprAux, ← hSame.consts, hC]
  | ctr, .memLoad r idx _, sSurf, sANF, v, sSurf', hPV, hSame, hEv => by
      unfold evalSurfaceExpr at hEv
      cases hI : evalSurfaceExpr mod ext fuel sSurf idx with
      | none => simp [hI] at hEv
      | some pair =>
          rcases pair with ⟨iv, s1⟩
          cases iv with
          | word i =>
              simp only [hI] at hEv
              by_cases hLt : i < s1.memCap r
              · simp [hLt] at hEv
                rcases hEv with ⟨rfl, rfl⟩
                rcases anfExpr_sound mod ext fuel ctr idx sSurf sANF (.word i) s1 hPV hSame hI with
                  ⟨sA1, hEx1, hEv1, hPV1, hSame1, hPres1⟩
                have hLe1 := anfExpr_ctr_le ctr idx
                let ctr1 := (anfExpr ctr idx).2.2
                have hLoad : evalExpr mod sA1 (.memLoad r (anfExpr ctr idx).2.1) =
                    some (.word (s1.mem r i)) := by
                  simp only [evalExpr] at hEv1 ⊢
                  rw [evalExprAux]
                  simp [hEv1, ← hSame1.memCap, ← hSame1.mem, hLt]
                refine ⟨sA1.setTmp ctr1 (.word (s1.mem r i)), ?_, ?_, hPV1,
                  hSame1.setTmp_right ctr1 _, ?_⟩
                · unfold anfExpr; dsimp only [ctr1]
                  rw [execStmt]; simp [hEx1, execStmt, hLoad]
                · unfold anfExpr; dsimp only [ctr1]
                  simp [evalExpr, evalExprAux, State.setTmp, hPV1]
                · intro k hk
                  have hNe : k ≠ ctr1 := by omega
                  simp [State.setTmp, hNe, hPres1 k hk]
              · simp [hLt] at hEv
          | _ => simp [hI] at hEv
  | ctr, .refVar x _, sSurf, sANF, v, sSurf', hPV, hSame, hEv => by
      simp only [evalSurfaceExpr] at hEv
      by_cases hSome : (sSurf.frames sSurf.curFrame x).isSome = true
      · simp [hSome] at hEv
        rcases hEv with ⟨rfl, rfl⟩
        have hPV2 : sANF.predVars = none := hSame.predVars.symm.trans hPV
        have hSome2 : (sANF.frames sANF.curFrame x).isSome = true := by
          rw [← hSame.frames, ← hSame.curFrame]; exact hSome
        refine ⟨sANF, by simp [anfExpr, execStmt], ?_, hPV2, hSame, fun _ _ => rfl⟩
        simp [anfExpr, evalExpr, evalExprAux, hPV2, hSome2, hSame.curFrame]
      · simp [hSome] at hEv
  | ctr, .refMem r idx _, sSurf, sANF, v, sSurf', hPV, hSame, hEv => by
      unfold evalSurfaceExpr at hEv
      cases hI : evalSurfaceExpr mod ext fuel sSurf idx with
      | none => simp [hI] at hEv
      | some pair =>
          rcases pair with ⟨iv, s1⟩
          cases iv with
          | word i =>
              simp only [hI] at hEv
              by_cases hLt : i < s1.memCap r
              · simp [hLt] at hEv
                rcases hEv with ⟨rfl, rfl⟩
                rcases anfExpr_sound mod ext fuel ctr idx sSurf sANF (.word i) s1 hPV hSame hI with
                  ⟨sA1, hEx1, hEv1, hPV1, hSame1, hPres1⟩
                have hLe1 := anfExpr_ctr_le ctr idx
                let ctr1 := (anfExpr ctr idx).2.2
                have hRef : evalExpr mod sA1 (.refMem r (anfExpr ctr idx).2.1) =
                    some (.ref (.memCell r i)) := by
                  simp only [evalExpr] at hEv1 ⊢
                  rw [evalExprAux]
                  simp [hEv1, ← hSame1.memCap, hLt]
                refine ⟨sA1.setTmp ctr1 (.ref (.memCell r i)), ?_, ?_, hPV1,
                  hSame1.setTmp_right ctr1 _, ?_⟩
                · unfold anfExpr; dsimp only [ctr1]
                  rw [execStmt]; simp [hEx1, execStmt, hRef]
                · unfold anfExpr; dsimp only [ctr1]
                  simp [evalExpr, evalExprAux, State.setTmp, hPV1]
                · intro k hk
                  have hNe : k ≠ ctr1 := by omega
                  simp [State.setTmp, hNe, hPres1 k hk]
              · simp [hLt] at hEv
          | _ => simp [hI] at hEv
  | ctr, .fnRef f _ _, sSurf, sANF, v, sSurf', hPV, hSame, hEv => by
      simp only [evalSurfaceExpr] at hEv
      by_cases hF : ((mod.findFn f).isSome || (mod.findExtFn f).isSome) = true
      · simp [hF] at hEv
        rcases hEv with ⟨rfl, rfl⟩
        refine ⟨sANF, by simp [anfExpr, execStmt], ?_, hSame.predVars.symm.trans hPV,
          hSame, fun _ _ => rfl⟩
        simp [anfExpr, evalExpr, evalExprAux, hF]
      · simp [hF] at hEv
  | ctr, .deref ptr _, sSurf, sANF, v, sSurf', hPV, hSame, hEv => by
      unfold evalSurfaceExpr at hEv
      cases hP : evalSurfaceExpr mod ext fuel sSurf ptr with
      | none => simp [hP] at hEv
      | some pair =>
          rcases pair with ⟨pv, s1⟩
          cases pv with
          | ref r =>
              simp only [hP] at hEv
              cases hRd : s1.readRef r with
              | none => simp [hRd] at hEv
              | some rv =>
                  simp [hRd] at hEv
                  rcases hEv with ⟨rfl, rfl⟩
                  rcases anfExpr_sound mod ext fuel ctr ptr sSurf sANF (.ref r) s1 hPV hSame hP with
                    ⟨sA1, hEx1, hEv1, hPV1, hSame1, hPres1⟩
                  have hLe1 := anfExpr_ctr_le ctr ptr
                  let ctr1 := (anfExpr ctr ptr).2.2
                  have hDeref : evalExpr mod sA1 (.deref (anfExpr ctr ptr).2.1) = some rv := by
                    simp only [evalExpr] at hEv1 ⊢
                    rw [evalExprAux]
                    simp [hEv1, ← hSame1.readRef_eq, hRd]
                  refine ⟨sA1.setTmp ctr1 rv, ?_, ?_, hPV1, hSame1.setTmp_right ctr1 _, ?_⟩
                  · unfold anfExpr; dsimp only [ctr1]
                    rw [execStmt]; simp [hEx1, execStmt, hDeref]
                  · unfold anfExpr; dsimp only [ctr1]
                    simp [evalExpr, evalExprAux, State.setTmp, hPV1]
                  · intro k hk
                    have hNe : k ≠ ctr1 := by omega
                    simp [State.setTmp, hNe, hPres1 k hk]
          | _ => simp [hP] at hEv
  | ctr, .unary op arg, sSurf, sANF, v, sSurf', hPV, hSame, hEv => by
      unfold evalSurfaceExpr at hEv
      cases hA : evalSurfaceExpr mod ext fuel sSurf arg with
      | none => simp [hA] at hEv
      | some pair =>
          rcases pair with ⟨vA, s1⟩
          simp only [hA] at hEv
          rcases anfExpr_sound mod ext fuel ctr arg sSurf sANF vA s1 hPV hSame hA with
            ⟨sA1, hEx1, hEv1, hPV1, hSame1, hPres1⟩
          have hLe1 := anfExpr_ctr_le ctr arg
          let ctr1 := (anfExpr ctr arg).2.2
          have hUn : evalExpr mod sA1 (.unary op (anfExpr ctr arg).2.1) = some v ∧ s1 = sSurf' := by
            simp only [evalExpr] at hEv1 ⊢
            unfold evalExprAux
            rw [hEv1]
            cases op <;> cases vA <;> simp at hEv ⊢ <;> exact hEv
          rcases hUn with ⟨hUnEv, rfl⟩
          refine ⟨sA1.setTmp ctr1 v, ?_, ?_, hPV1, hSame1.setTmp_right ctr1 _, ?_⟩
          · unfold anfExpr; dsimp only [ctr1]
            rw [execStmt]; simp [hEx1, execStmt, hUnEv]
          · unfold anfExpr; dsimp only [ctr1]
            simp [evalExpr, evalExprAux, State.setTmp, hPV1]
          · intro k hk
            have hNe : k ≠ ctr1 := by omega
            simp [State.setTmp, hNe, hPres1 k hk]
  | ctr, .binary op lhs rhs, sSurf, sANF, v, sSurf', hPV, hSame, hEv => by
      by_cases hNotAnd : op = .logAnd
      · subst hNotAnd
        unfold evalSurfaceExpr at hEv
        cases hL : evalSurfaceExpr mod ext fuel sSurf lhs with
        | none => simp [hL] at hEv
        | some pairL =>
            rcases pairL with ⟨vL, s1⟩
            cases vL with
            | bool lb =>
                simp only [hL] at hEv
                rcases anfExpr_sound mod ext fuel ctr lhs sSurf sANF (.bool lb) s1 hPV hSame hL with
                  ⟨sA1, hEx1, hEv1, hPV1, hSame1, hPres1⟩
                have hLe1 := anfExpr_ctr_le ctr lhs
                let tRes := (anfExpr ctr lhs).2.2
                cases lb
                · simp at hEv
                  rcases hEv with ⟨rfl, rfl⟩
                  refine ⟨sA1.setTmp tRes (.bool false), ?_, ?_, hPV1,
                    hSame1.setTmp_right tRes _, ?_⟩
                  · unfold anfExpr; dsimp only [tRes]
                    rw [execStmt]; simp only [hEx1]
                    rw [execStmt]; rw [execStmt]; simp only [hEv1]
                    rw [execStmt]; simp [evalExpr, evalExprAux, State.setTmp, hPV1, execStmt]
                  · unfold anfExpr; dsimp only [tRes]
                    simp [evalExpr, evalExprAux, State.setTmp, hPV1]
                  · intro k hk
                    have hNe : k ≠ tRes := by omega
                    simp [State.setTmp, hNe, hPres1 k hk]
                · cases hR : evalSurfaceExpr mod ext fuel s1 rhs with
                  | none => simp [hR] at hEv
                  | some pairR =>
                      rcases pairR with ⟨vR, s2⟩
                      cases vR with
                      | bool rb =>
                          simp [hR] at hEv
                          rcases hEv with ⟨rfl, rfl⟩
                          rcases anfExpr_sound mod ext fuel (tRes + 1) rhs s1
                              (sA1.setTmp tRes (.bool true)) (.bool rb) s2
                              (hSame1.predVars.trans hPV1) (hSame1.setTmp_right tRes _) hR with
                            ⟨sA2, hEx2, hEv2, hPV2, hSame2, hPres2⟩
                          refine ⟨sA2.setTmp tRes (.bool rb), ?_, ?_, hPV2,
                            hSame2.setTmp_right tRes _, ?_⟩
                          · unfold anfExpr; dsimp only [tRes] at hEx2 hEv2 ⊢
                            rw [execStmt]; simp only [hEx1]
                            rw [execStmt]; rw [execStmt]; simp only [hEv1]
                            rw [execStmt]
                            have hCondT : evalExpr mod (sA1.setTmp (anfExpr ctr lhs).2.2 (.bool true))
                                (.tmp (anfExpr ctr lhs).2.2) = some (.bool true) := by
                              simp [evalExpr, evalExprAux, State.setTmp, hPV1]
                            simp only [hCondT]
                            rw [execStmt]; simp [hEx2, execStmt, hEv2]
                          · unfold anfExpr; dsimp only [tRes]
                            simp [evalExpr, evalExprAux, State.setTmp, hPV2]
                          · intro k hk
                            have hNe : k ≠ tRes := by omega
                            have hK2 := hPres2 k (by omega)
                            simp [State.setTmp, hNe, hK2, hPres1 k hk]
                      | _ => simp [hR] at hEv
            | _ => simp [hL] at hEv
      · by_cases hNotOr : op = .logOr
        · subst hNotOr
          unfold evalSurfaceExpr at hEv
          cases hL : evalSurfaceExpr mod ext fuel sSurf lhs with
          | none => simp [hL] at hEv
          | some pairL =>
              rcases pairL with ⟨vL, s1⟩
              cases vL with
              | bool lb =>
                  simp only [hL] at hEv
                  rcases anfExpr_sound mod ext fuel ctr lhs sSurf sANF (.bool lb) s1 hPV hSame hL with
                    ⟨sA1, hEx1, hEv1, hPV1, hSame1, hPres1⟩
                  have hLe1 := anfExpr_ctr_le ctr lhs
                  let tRes := (anfExpr ctr lhs).2.2
                  cases lb
                  · cases hR : evalSurfaceExpr mod ext fuel s1 rhs with
                    | none => simp [hR] at hEv
                    | some pairR =>
                        rcases pairR with ⟨vR, s2⟩
                        cases vR with
                        | bool rb =>
                            simp [hR] at hEv
                            rcases hEv with ⟨rfl, rfl⟩
                            rcases anfExpr_sound mod ext fuel (tRes + 1) rhs s1
                                (sA1.setTmp tRes (.bool false)) (.bool rb) s2
                                (hSame1.predVars.trans hPV1) (hSame1.setTmp_right tRes _) hR with
                              ⟨sA2, hEx2, hEv2, hPV2, hSame2, hPres2⟩
                            refine ⟨sA2.setTmp tRes (.bool rb), ?_, ?_, hPV2,
                              hSame2.setTmp_right tRes _, ?_⟩
                            · unfold anfExpr; dsimp only [tRes] at hEx2 hEv2 ⊢
                              rw [execStmt]; simp only [hEx1]
                              rw [execStmt]; rw [execStmt]; simp only [hEv1]
                              rw [execStmt]
                              have hCondF : evalExpr mod (sA1.setTmp (anfExpr ctr lhs).2.2 (.bool false))
                                  (.tmp (anfExpr ctr lhs).2.2) = some (.bool false) := by
                                simp [evalExpr, evalExprAux, State.setTmp, hPV1]
                              simp only [hCondF]
                              rw [execStmt]; simp [hEx2, execStmt, hEv2]
                            · unfold anfExpr; dsimp only [tRes]
                              simp [evalExpr, evalExprAux, State.setTmp, hPV2]
                            · intro k hk
                              have hNe : k ≠ tRes := by omega
                              have hK2 := hPres2 k (by omega)
                              simp [State.setTmp, hNe, hK2, hPres1 k hk]
                        | _ => simp [hR] at hEv
                  · simp at hEv
                    rcases hEv with ⟨rfl, rfl⟩
                    refine ⟨sA1.setTmp tRes (.bool true), ?_, ?_, hPV1,
                      hSame1.setTmp_right tRes _, ?_⟩
                    · unfold anfExpr; dsimp only [tRes]
                      rw [execStmt]; simp only [hEx1]
                      rw [execStmt]; rw [execStmt]; simp only [hEv1]
                      rw [execStmt]; simp [evalExpr, evalExprAux, State.setTmp, hPV1, execStmt]
                    · unfold anfExpr; dsimp only [tRes]
                      simp [evalExpr, evalExprAux, State.setTmp, hPV1]
                    · intro k hk
                      have hNe : k ≠ tRes := by omega
                      simp [State.setTmp, hNe, hPres1 k hk]
              | _ => simp [hL] at hEv
        · have hBody :
              evalSurfaceExpr mod ext fuel sSurf (.binary op lhs rhs) =
              match evalSurfaceExpr mod ext fuel sSurf lhs with
              | some (vL, s1) =>
                  match evalSurfaceExpr mod ext fuel s1 rhs with
                  | some (vR, s2) =>
                      match evalBinOpVals op vL vR with
                      | some vRes => some (vRes, s2)
                      | none      => none
                  | none => none
              | none => none := by
            cases op <;> try contradiction
            all_goals simp [evalSurfaceExpr]
          have hAnfEq :
              anfExpr ctr (.binary op lhs rhs) =
              (let lTy := lhs.physType
               let resTy := (SurfaceExpr.binary op lhs rhs).physType
               let resL := anfExpr ctr lhs
               let tL := resL.2.2
               let resR := anfExpr (tL + 1) rhs
               let tRes := resR.2.2
               (Stmt.seq resL.1
                  (.seq (.letTmp tL resL.2.1 lTy)
                    (.seq resR.1 (.letTmp tRes (.binary op (.tmp tL) resR.2.1) resTy))),
                Expr.tmp tRes,
                tRes + 1)) := by
            cases op <;> try contradiction
            all_goals simp [anfExpr]
          rw [hBody] at hEv
          cases hL : evalSurfaceExpr mod ext fuel sSurf lhs with
          | none => simp [hL] at hEv
          | some pairL =>
              rcases pairL with ⟨vL, s1⟩
              simp only [hL] at hEv
              cases hR : evalSurfaceExpr mod ext fuel s1 rhs with
              | none => simp [hR] at hEv
              | some pairR =>
                  rcases pairR with ⟨vR, s2⟩
                  simp only [hR] at hEv
                  cases hOp : evalBinOpVals op vL vR with
                  | none => simp [hOp] at hEv
                  | some vRes =>
                      simp [hOp] at hEv
                      rcases hEv with ⟨rfl, rfl⟩
                      rcases anfExpr_sound mod ext fuel ctr lhs sSurf sANF vL s1 hPV hSame hL with
                        ⟨sA1, hEx1, hEv1, hPV1, hSame1, hPres1⟩
                      have hLe1 := anfExpr_ctr_le ctr lhs
                      let tL := (anfExpr ctr lhs).2.2
                      rcases anfExpr_sound mod ext fuel (tL + 1) rhs s1
                          (sA1.setTmp tL vL) vR s2
                          (hSame1.predVars.trans hPV1) (hSame1.setTmp_right tL vL) hR with
                        ⟨sA2, hEx2, hEv2, hPV2, hSame2, hPres2⟩
                      have hLe2 := anfExpr_ctr_le (tL + 1) rhs
                      let tRes := (anfExpr (tL + 1) rhs).2.2
                      have hTmpTL : evalExpr mod sA2 (.tmp tL) = some vL := by
                        have hP := hPres2 tL (by omega)
                        simp [evalExpr, evalExprAux, hPV2, hP, State.setTmp]
                      have hBinEv :
                          evalExpr mod sA2 (.binary op (.tmp tL) (anfExpr (tL + 1) rhs).2.1) =
                          some vRes := by
                        rw [evalExpr_binOpVals mod sA2 op (.tmp tL) _ vL vR hNotAnd hNotOr hTmpTL hEv2]
                        exact hOp
                      refine ⟨sA2.setTmp tRes vRes, ?_, ?_, hPV2, hSame2.setTmp_right tRes vRes, ?_⟩
                      · rw [hAnfEq]; dsimp only [tL, tRes] at hEx2 hBinEv ⊢
                        rw [execStmt]; simp only [hEx1]
                        rw [execStmt]; rw [execStmt]; simp only [hEv1]
                        rw [execStmt]; simp only [hEx2]
                        rw [execStmt]; simp [hBinEv]
                      · rw [hAnfEq]; dsimp only [tL, tRes]
                        simp [evalExpr, evalExprAux, State.setTmp, hPV2]
                      · intro k hk
                        have hNeRes : k ≠ tRes := by omega
                        have hNeTL  : k ≠ tL   := by omega
                        have hK2 := hPres2 k (by omega)
                        simp [State.setTmp, hNeRes, hK2, hNeTL, hPres1 k hk]
  | ctr, .predCall pName args, sSurf, sANF, v, sSurf', hPV, hSame, hEv => by
      unfold evalSurfaceExpr at hEv
      cases hArgs : evalSurfaceExprList mod ext fuel sSurf args with
      | none => simp [hArgs] at hEv
      | some pairA =>
          rcases pairA with ⟨vs, s1⟩
          simp only [hArgs] at hEv
          cases hPred : mod.findPred pName with
          | none => simp [hPred] at hEv
          | some pDecl =>
              simp only [hPred] at hEv
              by_cases hLen : (pDecl.params.length == vs.length) = true
              · simp only [hLen, ↓reduceIte] at hEv
                cases hBody : evalExprAux mod.preds.length mod
                    (s1.forPred (pDecl.params.map (·.name)) vs) pDecl.body with
                | none => simp [hBody] at hEv
                | some bv =>
                    cases bv with
                    | bool b =>
                        simp [hBody] at hEv
                        rcases hEv with ⟨rfl, rfl⟩
                        rcases anfExprList_sound mod ext fuel ctr args sSurf sANF vs s1 hPV hSame hArgs with
                          ⟨sA1, hExA, hEvA, hPV1, hSame1, hPres1⟩
                        have hLe1 := anfExprList_ctr_le ctr args
                        let tRes := (anfExprList ctr args).2.2
                        have hSamePred : SameUserState
                            (s1.forPred (pDecl.params.map (·.name)) vs)
                            (sA1.forPred (pDecl.params.map (·.name)) vs) :=
                          ⟨hSame1.curFrame, hSame1.frames, hSame1.mem, hSame1.memCap, hSame1.consts, rfl⟩
                        have hBodyA : evalExprAux mod.preds.length mod
                            (sA1.forPred (pDecl.params.map (·.name)) vs) pDecl.body = some (.bool b) := by
                          rw [← evalExprAux_pred_sameUser mod.preds.length mod _ _
                            (bindParamList (pDecl.params.map (·.name)) vs) pDecl.body rfl hSamePred]
                          exact hBody
                        have hPredEv :
                            evalExpr mod sA1 (.predCall pName (anfExprList ctr args).2.1) =
                            some (.bool b) := by
                          simp only [evalExprList] at hEvA
                          simp only [evalExpr]
                          unfold evalExprAux
                          rw [hEvA, hPred]
                          dsimp only
                          simp [hLen, hBodyA]
                        refine ⟨sA1.setTmp tRes (.bool b), ?_, ?_, hPV1,
                          hSame1.setTmp_right tRes _, ?_⟩
                        · unfold anfExpr; dsimp only [tRes]
                          rw [execStmt]; simp [hExA, execStmt, hPredEv]
                        · unfold anfExpr; dsimp only [tRes]
                          simp [evalExpr, evalExprAux, State.setTmp, hPV1]
                        · intro k hk
                          have hNe : k ≠ tRes := by omega
                          simp [State.setTmp, hNe, hPres1 k hk]
                    | _ => simp [hBody] at hEv
              · simp [hLen] at hEv
  | ctr, .call retTy callee args, sSurf, sANF, v, sSurf', hPV, hSame, hEv => by
      unfold evalSurfaceExpr at hEv
      cases hCal : evalSurfaceCallee mod ext fuel sSurf callee with
      | none => simp [hCal] at hEv
      | some pairC =>
          rcases pairC with ⟨fnName, s1⟩
          simp only [hCal] at hEv
          cases hArgs : evalSurfaceExprList mod ext fuel s1 args with
          | none => simp [hArgs] at hEv
          | some pairA =>
              rcases pairA with ⟨argVals, s2⟩
              simp only [hArgs] at hEv
              rcases anfCallee_sound mod ext fuel ctr callee sSurf sANF fnName s1 hPV hSame hCal with
                ⟨sA1, hExC, hResC, hPV1, hSame1, hPres1⟩
              have hLe1 := anfCallee_ctr_le ctr callee
              let ctr1 := (anfCallee ctr callee).2.2
              rcases anfExprList_sound mod ext fuel ctr1 args s1 sA1 argVals s2
                  (hSame1.predVars.trans hPV1) hSame1 hArgs with
                ⟨sA2, hExA, hEvA, hPV2, hSame2, hPres2⟩
              have hLe2 := anfExprList_ctr_le ctr1 args
              let tRet := (anfExprList ctr1 args).2.2
              have hResC2 : resolveCallee mod sA2 (anfCallee ctr callee).2.1 = some fnName := by
                cases callee with
                | direct f =>
                    simpa [anfCallee, resolveCallee] using hResC
                | indirect ptr ptrTy =>
                    unfold anfCallee at hResC ⊢; dsimp only at hResC ⊢
                    let tPtr := (anfExpr ctr ptr).2.2
                    have hLtPtr : tPtr < ctr1 := by
                      dsimp [ctr1]; unfold anfCallee; dsimp only; omega
                    have hPresPtr := hPres2 tPtr hLtPtr
                    simp only [resolveCallee, evalExpr, evalExprAux, hPV1, hPV2] at hResC ⊢
                    rw [hPresPtr]
                    exact hResC
              cases fuel with
              | zero => simp [execSurfaceCallVal] at hEv
              | succ fuel' =>
                  simp only [execSurfaceCallVal] at hEv
                  cases hFn : mod.findFn fnName with
                  | some fnDecl =>
                      simp only [hFn] at hEv
                      by_cases hLen : (argVals.length == fnDecl.params.length) = true
                      · simp only [hLen, ↓reduceIte] at hEv
                        rw [hSame2.pushCallFrame_eq] at hEv
                        cases hBody : execStmt mod ext fuel'
                            (sA2.pushCallFrame (fnDecl.params.map (·.name)) argVals) fnDecl.body with
                        | returned rv sAfter =>
                            cases rv with
                            | none => simp [hBody] at hEv
                            | some vRet =>
                                simp only [hBody] at hEv
                                by_cases hSome : fnDecl.retType.isSome = true
                                · simp [hSome] at hEv
                                  rcases hEv with ⟨rfl, rfl⟩
                                  refine ⟨(sAfter.popCallFrame sA2).setTmp tRet vRet, ?_, ?_,
                                    rfl, (hSame2.popCallFrame_congr sAfter).setTmp_right tRet vRet, ?_⟩
                                  · unfold anfExpr; dsimp only [ctr1, tRet] at hExA hEvA ⊢
                                    rw [execStmt]; simp only [hExC]
                                    rw [execStmt]; simp only [hExA]
                                    rw [execStmt]
                                    simp [hResC2, hEvA, hFn, hLen, hBody, applyCallDest, hSome]
                                  · unfold anfExpr; dsimp only [ctr1, tRet]
                                    simp [evalExpr, evalExprAux, State.setTmp, State.popCallFrame]
                                  · intro k hk
                                    have hNe : k ≠ tRet := by omega
                                    simp [State.setTmp, State.popCallFrame, hNe,
                                      hPres2 k (by omega), hPres1 k hk]
                                · simp [hSome] at hEv
                        | _ => simp [hBody] at hEv
                      · simp [hLen] at hEv
                  | none =>
                      simp only [hFn] at hEv
                      cases hExt : mod.findExtFn fnName with
                      | none => simp [hExt] at hEv
                      | some extDecl =>
                          simp only [hExt] at hEv
                          by_cases hLen : (argVals.length == extDecl.params.length) = true
                          · simp only [hLen, ↓reduceIte] at hEv
                            have hPreEq : evalExtPre mod extDecl argVals s2 =
                                evalExtPre mod extDecl argVals sA2 := by
                              unfold evalExtPre
                              rw [hSame2.memCap]
                              cases extDecl.preCond with
                              | none => rfl
                              | some preE => dsimp only; rw [hSame2.pushCallFrame_eq]
                            rw [hPreEq, hSame2.scrubTemps_eq] at hEv
                            cases hPre : evalExtPre mod extDecl argVals sA2 with
                            | none => simp [hPre] at hEv
                            | some bPre =>
                                cases bPre
                                · simp [hPre] at hEv
                                · simp only [hPre] at hEv
                                  cases hOr : ext extDecl.name argVals sA2.scrubTemps with
                                  | none => simp [hOr] at hEv
                                  | some pairO =>
                                      rcases pairO with ⟨rv, sRaw⟩
                                      cases rv with
                                      | none => simp [hOr] at hEv
                                      | some vRet =>
                                          simp only [hOr] at hEv
                                          by_cases hSome : extDecl.retType.isSome = true
                                          · simp [hSome] at hEv
                                            rcases hEv with ⟨rfl, rfl⟩
                                            refine ⟨(mergeExtState sA2 sRaw).setTmp tRet vRet, ?_, ?_,
                                              hPV2,
                                              (hSame2.mergeExtState_congr sRaw).setTmp_right tRet vRet, ?_⟩
                                            · unfold anfExpr; dsimp only [ctr1, tRet] at hExA hEvA ⊢
                                              rw [execStmt]; simp only [hExC]
                                              rw [execStmt]; simp only [hExA]
                                              rw [execStmt]
                                              simp [hResC2, hEvA, hFn, hExt, hLen, hPre, hOr,
                                                applyCallDest, hSome]
                                            · unfold anfExpr; dsimp only [ctr1, tRet]
                                              simp [evalExpr, evalExprAux, State.setTmp,
                                                mergeExtState, hPV2]
                                            · intro k hk
                                              have hNe : k ≠ tRet := by omega
                                              simp [State.setTmp, mergeExtState, hNe,
                                                hPres2 k (by omega), hPres1 k hk]
                                          · simp [hSome] at hEv
                          · simp [hLen] at hEv
termination_by _ se _ _ _ _ => sizeOf se

theorem anfCallee_sound (mod : ModuleIR) (ext : ExtOracle) (fuel : Nat) :
    ∀ (ctr : Nat) (sc : SurfaceCallee) (sSurf sANF : State) (fnName : String) (sSurf' : State),
      sSurf.predVars = none →
      SameUserState sSurf sANF →
      evalSurfaceCallee mod ext fuel sSurf sc = some (fnName, sSurf') →
      ∃ sANF',
        execStmt mod ext fuel sANF (anfCallee ctr sc).1 = .next sANF' ∧
        resolveCallee mod sANF' (anfCallee ctr sc).2.1 = some fnName ∧
        sANF'.predVars = none ∧
        SameUserState sSurf' sANF' ∧
        (∀ k, k < ctr → sANF'.temps sANF'.curFrame k = sANF.temps sANF.curFrame k)
  | ctr, .direct fn, sSurf, sANF, fnName, sSurf', hPV, hSame, hEv => by
      simp [evalSurfaceCallee] at hEv
      rcases hEv with ⟨rfl, rfl⟩
      refine ⟨sANF, by simp [anfCallee, execStmt], by simp [anfCallee, resolveCallee],
        hSame.predVars.symm.trans hPV, hSame, fun _ _ => rfl⟩
  | ctr, .indirect ptr ptrTy, sSurf, sANF, fnName, sSurf', hPV, hSame, hEv => by
      unfold evalSurfaceCallee at hEv
      cases hP : evalSurfaceExpr mod ext fuel sSurf ptr with
      | none => simp [hP] at hEv
      | some pair =>
          rcases pair with ⟨pv, s1⟩
          cases pv with
          | fnRef f =>
              simp [hP] at hEv
              rcases hEv with ⟨rfl, rfl⟩
              rcases anfExpr_sound mod ext fuel ctr ptr sSurf sANF (.fnRef f) s1 hPV hSame hP with
                ⟨sA1, hEx1, hEv1, hPV1, hSame1, hPres1⟩
              have hLe1 := anfExpr_ctr_le ctr ptr
              let tPtr := (anfExpr ctr ptr).2.2
              refine ⟨sA1.setTmp tPtr (.fnRef f), ?_, ?_, hPV1,
                hSame1.setTmp_right tPtr _, ?_⟩
              · unfold anfCallee; dsimp only [tPtr]
                rw [execStmt]; simp [hEx1, execStmt, hEv1]
              · unfold anfCallee; dsimp only [tPtr]
                simp [resolveCallee, evalExpr, evalExprAux, State.setTmp, hPV1]
              · intro k hk
                have hNe : k ≠ tPtr := by omega
                simp [State.setTmp, hNe, hPres1 k hk]
          | _ => simp [hP] at hEv
termination_by _ sc _ _ _ _ => sizeOf sc

theorem anfExprList_sound (mod : ModuleIR) (ext : ExtOracle) (fuel : Nat) :
    ∀ (ctr : Nat) (ses : List SurfaceExpr) (sSurf sANF : State) (vs : List Val) (sSurf' : State),
      sSurf.predVars = none →
      SameUserState sSurf sANF →
      evalSurfaceExprList mod ext fuel sSurf ses = some (vs, sSurf') →
      ∃ sANF',
        execStmt mod ext fuel sANF (anfExprList ctr ses).1 = .next sANF' ∧
        evalExprList mod sANF' (anfExprList ctr ses).2.1 = some vs ∧
        sANF'.predVars = none ∧
        SameUserState sSurf' sANF' ∧
        (∀ k, k < ctr → sANF'.temps sANF'.curFrame k = sANF.temps sANF.curFrame k)
  | ctr, [], sSurf, sANF, vs, sSurf', hPV, hSame, hEv => by
      simp [evalSurfaceExprList] at hEv
      rcases hEv with ⟨rfl, rfl⟩
      refine ⟨sANF, by simp [anfExprList, execStmt], by simp [anfExprList, evalExprList, evalExprListAux],
        hSame.predVars.symm.trans hPV, hSame, fun _ _ => rfl⟩
  | ctr, a :: as, sSurf, sANF, vs, sSurf', hPV, hSame, hEv => by
      unfold evalSurfaceExprList at hEv
      cases hA : evalSurfaceExpr mod ext fuel sSurf a with
      | none => simp [hA] at hEv
      | some pairA =>
          rcases pairA with ⟨vA, s1⟩
          simp only [hA] at hEv
          cases hRest : evalSurfaceExprList mod ext fuel s1 as with
          | none => simp [hRest] at hEv
          | some pairRest =>
              rcases pairRest with ⟨vsRest, s2⟩
              simp [hRest] at hEv
              rcases hEv with ⟨rfl, rfl⟩
              rcases anfExpr_sound mod ext fuel ctr a sSurf sANF vA s1 hPV hSame hA with
                ⟨sA1, hEx1, hEv1, hPV1, hSame1, hPres1⟩
              have hLe1 := anfExpr_ctr_le ctr a
              let tA := (anfExpr ctr a).2.2
              rcases anfExprList_sound mod ext fuel (tA + 1) as s1 (sA1.setTmp tA vA) vsRest s2
                  (hSame1.predVars.trans hPV1) (hSame1.setTmp_right tA vA) hRest with
                ⟨sA2, hEx2, hEv2, hPV2, hSame2, hPres2⟩
              have hTmpTA : evalExprAux (mod.preds.length + 1) mod sA2 (.tmp tA) = some vA := by
                have hP := hPres2 tA (by omega)
                simp [evalExprAux, hPV2, hP, State.setTmp]
              refine ⟨sA2, ?_, ?_, hPV2, hSame2, ?_⟩
              · unfold anfExprList; dsimp only [tA] at hEx2 ⊢
                rw [execStmt]; simp only [hEx1]
                rw [execStmt]; simp only [execStmt, hEv1]
                exact hEx2
              · unfold anfExprList; dsimp only [tA] at hEv2 hTmpTA ⊢
                simp only [evalExprList] at hEv2 ⊢
                rw [evalExprListAux]
                simp [hTmpTA, hEv2]
              · intro k hk
                have hNe : k ≠ tA := by omega
                have hK2 := hPres2 k (by omega)
                simp [hK2, State.setTmp, hNe, hPres1 k hk]
termination_by _ as _ _ _ _ => sizeOf as
end

/-- End-to-End ANF Left-to-Right Call Lowering to Freestanding C11 Theorem:
    Compiling any `SurfaceExpr` through `anfExpr` -> `compileStmt` / `compileExpr` executes
    in Freestanding C11 (`execCStmt`) in strict deterministic left-to-right `Zs-0` evaluation
    order with zero C Undefined Behavior and identical user-visible final state. -/
theorem anf_c_left_to_right_sound
    (mod : ModuleIR) (ext : ExtOracle) (fuel ctr : Nat)
    (se : SurfaceExpr) (sSurf sANF : State) (v : Val) (sSurf' : State)
    (hPV : sSurf.predVars = none)
    (hSame : SameUserState sSurf sANF)
    (hEv : evalSurfaceExpr mod ext fuel sSurf se = some (v, sSurf')) :
    ∃ sC',
      execCStmt (compileModule mod) ext fuel sANF (compileStmt mod (anfExpr ctr se).1) = .next sC' ∧
      evalCExpr (compileModule mod) sC' (compileExpr mod (anfExpr ctr se).2.1) = some v ∧
      SameUserState sSurf' sC' := by
  rcases anfExpr_sound mod ext fuel ctr se sSurf sANF v sSurf' hPV hSame hEv with
    ⟨sANF', hExANF, hEvANF, _, hSame', _⟩
  have hSim := compileStmt_simulation mod ext fuel (anfExpr ctr se).1 sANF
  rw [hExANF, SimulatesOutcome] at hSim
  have hcEv := compileExpr_correct mod sANF' (anfExpr ctr se).2.1 v hEvANF
  exact ⟨sANF', hSim, hcEv, hSame'⟩

/- =========================================================================
   Extended Compiler-Core Theorems:
   - Total Valid-Expression Compilation (`compileExpr_never_invalid_on_eval`)
   - Zero-Cost `must` Proof Erasure (`compileMust_erases_when_not_false`)
   - Call-Free Surface Lowering Soundness (`lowerPureSurfaceExpr_sound`)
   - Optimizing ANF Lowerer Soundness (`anfExprOpt_sound` & `anfExprOpt_c_left_to_right_sound`)
   ========================================================================= -/

/-- Total Valid-Expression Compilation Theorem: any `Zs-0` expression `e` that evaluates to
    `some v` in `evalExpr` NEVER lowers to `.invalidExpr` in `compileExpr` (in particular,
    every acyclic `pred` call expands cleanly within `mod.preds.length + 1` fuel). -/
theorem compileExpr_never_invalid_on_eval (mod : ModuleIR) (s : State) (e : Expr) (v : Val)
    (hEv : evalExpr mod s e = some v) :
    compileExpr mod e ≠ .invalidExpr := by
  intro hInv
  have hc := compileExpr_correct mod s e v hEv
  rw [hInv] at hc
  simp [evalCExpr] at hc

/-- Zero-Cost Proof Erasure Theorem: every non-contradictory `must(c)` assertion (`c ≠ false`)
    compiles to `.cSkip` (zero runtime instructions in Freestanding C11). -/
theorem compileMust_erases_when_not_false (mod : ModuleIR) (c : Expr)
    (hNotFalse : c ≠ .boolLit false) :
    compileStmt mod (.must c) = .cSkip := by
  cases c with
  | boolLit b => cases b <;> simp [compileStmt] at hNotFalse ⊢
  | _ => simp [compileStmt]

mutual
/-- Call-Free Direct Lowering Soundness Theorem (`0` `sorry`):
    When `se.hasCall = false`, `evalSurfaceExpr` is observationally pure (`sSurf' = sSurf`)
    and `lowerPureSurfaceExpr se` evaluates directly in `evalExpr` to the exact same value
    without allocating any intermediate ANF temporary slots. -/
theorem lowerPureSurfaceExpr_sound (mod : ModuleIR) (ext : ExtOracle) (fuel : Nat) :
    ∀ (se : SurfaceExpr) (sSurf sANF : State) (v : Val) (sSurf' : State),
      se.hasCall = false →
      sSurf.predVars = none →
      SameUserState sSurf sANF →
      evalSurfaceExpr mod ext fuel sSurf se = some (v, sSurf') →
      sSurf' = sSurf ∧ evalExpr mod sANF (lowerPureSurfaceExpr se) = some v
  | .wordLit w, sSurf, sANF, v, sSurf', _, _, _, hEv => by
      simp [evalSurfaceExpr] at hEv
      rcases hEv with ⟨rfl, rfl⟩
      exact ⟨rfl, by simp [lowerPureSurfaceExpr, evalExpr, evalExprAux]⟩
  | .boolLit b, sSurf, sANF, v, sSurf', _, _, _, hEv => by
      simp [evalSurfaceExpr] at hEv
      rcases hEv with ⟨rfl, rfl⟩
      exact ⟨rfl, by simp [lowerPureSurfaceExpr, evalExpr, evalExprAux]⟩
  | .var x _, sSurf, sANF, v, sSurf', _, hPV, hSame, hEv => by
      simp only [evalSurfaceExpr] at hEv
      cases hL : sSurf.frames sSurf.curFrame x with
      | none => simp [hL] at hEv
      | some vx =>
          simp [hL] at hEv
          rcases hEv with ⟨rfl, rfl⟩
          have hPV2 : sANF.predVars = none := hSame.predVars.symm.trans hPV
          have hL2 : sANF.frames sANF.curFrame x = some vx := by
            rw [← hSame.frames, ← hSame.curFrame]; exact hL
          exact ⟨rfl, by simp [lowerPureSurfaceExpr, evalExpr, evalExprAux, hPV2, hL2]⟩
  | .constVar c _, sSurf, sANF, v, sSurf', _, _, hSame, hEv => by
      simp only [evalSurfaceExpr] at hEv
      cases hC : sSurf.consts c with
      | none => simp [hC] at hEv
      | some vc =>
          simp [hC] at hEv
          rcases hEv with ⟨rfl, rfl⟩
          exact ⟨rfl, by simp [lowerPureSurfaceExpr, evalExpr, evalExprAux, ← hSame.consts, hC]⟩
  | .memLoad r idx _, sSurf, sANF, v, sSurf', hPure, hPV, hSame, hEv => by
      simp only [SurfaceExpr.hasCall] at hPure
      unfold evalSurfaceExpr at hEv
      cases hI : evalSurfaceExpr mod ext fuel sSurf idx with
      | none => simp [hI] at hEv
      | some pair =>
          rcases pair with ⟨iv, s1⟩
          cases iv with
          | word i =>
              simp only [hI] at hEv
              by_cases hLt : i < s1.memCap r
              · simp [hLt] at hEv
                rcases hEv with ⟨rfl, rfl⟩
                rcases lowerPureSurfaceExpr_sound mod ext fuel idx sSurf sANF (.word i) s1
                    hPure hPV hSame hI with ⟨rfl, hEvI⟩
                refine ⟨rfl, ?_⟩
                simp only [lowerPureSurfaceExpr, evalExpr] at hEvI ⊢
                rw [evalExprAux]
                simp [hEvI, ← hSame.memCap, ← hSame.mem, hLt]
              · simp [hLt] at hEv
          | _ => simp [hI] at hEv
  | .refVar x _, sSurf, sANF, v, sSurf', _, hPV, hSame, hEv => by
      simp only [evalSurfaceExpr] at hEv
      by_cases hSome : (sSurf.frames sSurf.curFrame x).isSome = true
      · simp [hSome] at hEv
        rcases hEv with ⟨rfl, rfl⟩
        have hPV2 : sANF.predVars = none := hSame.predVars.symm.trans hPV
        have hSome2 : (sANF.frames sANF.curFrame x).isSome = true := by
          rw [← hSame.frames, ← hSame.curFrame]; exact hSome
        exact ⟨rfl, by simp [lowerPureSurfaceExpr, evalExpr, evalExprAux, hPV2, hSome2, hSame.curFrame]⟩
      · simp [hSome] at hEv
  | .refMem r idx _, sSurf, sANF, v, sSurf', hPure, hPV, hSame, hEv => by
      simp only [SurfaceExpr.hasCall] at hPure
      unfold evalSurfaceExpr at hEv
      cases hI : evalSurfaceExpr mod ext fuel sSurf idx with
      | none => simp [hI] at hEv
      | some pair =>
          rcases pair with ⟨iv, s1⟩
          cases iv with
          | word i =>
              simp only [hI] at hEv
              by_cases hLt : i < s1.memCap r
              · simp [hLt] at hEv
                rcases hEv with ⟨rfl, rfl⟩
                rcases lowerPureSurfaceExpr_sound mod ext fuel idx sSurf sANF (.word i) s1
                    hPure hPV hSame hI with ⟨rfl, hEvI⟩
                refine ⟨rfl, ?_⟩
                simp only [lowerPureSurfaceExpr, evalExpr] at hEvI ⊢
                rw [evalExprAux]
                simp [hEvI, ← hSame.memCap, hLt]
              · simp [hLt] at hEv
          | _ => simp [hI] at hEv
  | .fnRef f _ _, sSurf, sANF, v, sSurf', _, _, _, hEv => by
      simp only [evalSurfaceExpr] at hEv
      by_cases hF : ((mod.findFn f).isSome || (mod.findExtFn f).isSome) = true
      · simp [hF] at hEv
        rcases hEv with ⟨rfl, rfl⟩
        exact ⟨rfl, by simp [lowerPureSurfaceExpr, evalExpr, evalExprAux, hF]⟩
      · simp [hF] at hEv
  | .deref ptr _, sSurf, sANF, v, sSurf', hPure, hPV, hSame, hEv => by
      simp only [SurfaceExpr.hasCall] at hPure
      unfold evalSurfaceExpr at hEv
      cases hP : evalSurfaceExpr mod ext fuel sSurf ptr with
      | none => simp [hP] at hEv
      | some pair =>
          rcases pair with ⟨pv, s1⟩
          cases pv with
          | ref r =>
              simp only [hP] at hEv
              cases hRd : s1.readRef r with
              | none => simp [hRd] at hEv
              | some rv =>
                  simp [hRd] at hEv
                  rcases hEv with ⟨rfl, rfl⟩
                  rcases lowerPureSurfaceExpr_sound mod ext fuel ptr sSurf sANF (.ref r) s1
                      hPure hPV hSame hP with ⟨rfl, hEvP⟩
                  refine ⟨rfl, ?_⟩
                  simp only [lowerPureSurfaceExpr, evalExpr] at hEvP ⊢
                  rw [evalExprAux]
                  simp [hEvP, ← hSame.readRef_eq, hRd]
          | _ => simp [hP] at hEv
  | .unary op arg, sSurf, sANF, v, sSurf', hPure, hPV, hSame, hEv => by
      simp only [SurfaceExpr.hasCall] at hPure
      unfold evalSurfaceExpr at hEv
      cases hA : evalSurfaceExpr mod ext fuel sSurf arg with
      | none => simp [hA] at hEv
      | some pair =>
          rcases pair with ⟨vA, s1⟩
          simp only [hA] at hEv
          rcases lowerPureSurfaceExpr_sound mod ext fuel arg sSurf sANF vA s1
              hPure hPV hSame hA with ⟨hS1, hEvA⟩
          subst s1
          simp only [lowerPureSurfaceExpr, evalExpr] at hEvA ⊢
          unfold evalExprAux
          rw [hEvA]
          cases op <;> cases vA <;> simp at hEv ⊢
          · exact ⟨hEv.2.symm, hEv.1⟩
          · exact ⟨hEv.2.symm, hEv.1⟩
          · exact ⟨hEv.2.symm, hEv.1⟩
  | .binary op lhs rhs, sSurf, sANF, v, sSurf', hPure, hPV, hSame, hEv => by
      simp only [SurfaceExpr.hasCall, Bool.or_eq_false_iff] at hPure
      rcases hPure with ⟨hPureL, hPureR⟩
      by_cases hAnd : op = .logAnd
      · subst hAnd
        unfold evalSurfaceExpr at hEv
        cases hL : evalSurfaceExpr mod ext fuel sSurf lhs with
        | none => simp [hL] at hEv
        | some pairL =>
            rcases pairL with ⟨vL, s1⟩
            cases vL with
            | bool lb =>
                simp only [hL] at hEv
                rcases lowerPureSurfaceExpr_sound mod ext fuel lhs sSurf sANF (.bool lb) s1
                    hPureL hPV hSame hL with ⟨hS1, hEvL⟩
                subst s1
                cases lb
                · simp at hEv
                  rcases hEv with ⟨rfl, rfl⟩
                  refine ⟨rfl, ?_⟩
                  simp only [lowerPureSurfaceExpr, evalExpr] at hEvL ⊢
                  simp [evalExprAux, hEvL]
                · cases hR : evalSurfaceExpr mod ext fuel sSurf rhs with
                  | none => simp [hR] at hEv
                  | some pairR =>
                      rcases pairR with ⟨vR, s2⟩
                      cases vR with
                      | bool rb =>
                          simp [hR] at hEv
                          rcases hEv with ⟨rfl, rfl⟩
                          rcases lowerPureSurfaceExpr_sound mod ext fuel rhs sSurf sANF (.bool rb) s2
                              hPureR hPV hSame hR with ⟨hS2, hEvR⟩
                          subst s2
                          refine ⟨rfl, ?_⟩
                          simp only [lowerPureSurfaceExpr, evalExpr] at hEvL hEvR ⊢
                          simp [evalExprAux, hEvL, hEvR]
                      | _ => simp [hR] at hEv
            | _ => simp [hL] at hEv
      · by_cases hOr : op = .logOr
        · subst hOr
          unfold evalSurfaceExpr at hEv
          cases hL : evalSurfaceExpr mod ext fuel sSurf lhs with
          | none => simp [hL] at hEv
          | some pairL =>
              rcases pairL with ⟨vL, s1⟩
              cases vL with
              | bool lb =>
                  simp only [hL] at hEv
                  rcases lowerPureSurfaceExpr_sound mod ext fuel lhs sSurf sANF (.bool lb) s1
                      hPureL hPV hSame hL with ⟨hS1, hEvL⟩
                  subst s1
                  cases lb
                  · cases hR : evalSurfaceExpr mod ext fuel sSurf rhs with
                    | none => simp [hR] at hEv
                    | some pairR =>
                        rcases pairR with ⟨vR, s2⟩
                        cases vR with
                        | bool rb =>
                            simp [hR] at hEv
                            rcases hEv with ⟨rfl, rfl⟩
                            rcases lowerPureSurfaceExpr_sound mod ext fuel rhs sSurf sANF (.bool rb) s2
                                hPureR hPV hSame hR with ⟨hS2, hEvR⟩
                            subst s2
                            refine ⟨rfl, ?_⟩
                            simp only [lowerPureSurfaceExpr, evalExpr] at hEvL hEvR ⊢
                            simp [evalExprAux, hEvL, hEvR]
                        | _ => simp [hR] at hEv
                  · simp at hEv
                    rcases hEv with ⟨rfl, rfl⟩
                    refine ⟨rfl, ?_⟩
                    simp only [lowerPureSurfaceExpr, evalExpr] at hEvL ⊢
                    simp [evalExprAux, hEvL]
              | _ => simp [hL] at hEv
        · have hBody :
              evalSurfaceExpr mod ext fuel sSurf (.binary op lhs rhs) =
              match evalSurfaceExpr mod ext fuel sSurf lhs with
              | some (vL, s1) =>
                  match evalSurfaceExpr mod ext fuel s1 rhs with
                  | some (vR, s2) =>
                      match evalBinOpVals op vL vR with
                      | some vRes => some (vRes, s2)
                      | none      => none
                  | none => none
              | none => none := by
            cases op <;> try contradiction
            all_goals simp [evalSurfaceExpr]
          rw [hBody] at hEv
          cases hL : evalSurfaceExpr mod ext fuel sSurf lhs with
          | none => simp [hL] at hEv
          | some pairL =>
              rcases pairL with ⟨vL, s1⟩
              simp only [hL] at hEv
              rcases lowerPureSurfaceExpr_sound mod ext fuel lhs sSurf sANF vL s1
                  hPureL hPV hSame hL with ⟨hS1, hEvL⟩
              subst s1
              cases hR : evalSurfaceExpr mod ext fuel sSurf rhs with
              | none => simp [hR] at hEv
              | some pairR =>
                  rcases pairR with ⟨vR, s2⟩
                  simp only [hR] at hEv
                  rcases lowerPureSurfaceExpr_sound mod ext fuel rhs sSurf sANF vR s2
                      hPureR hPV hSame hR with ⟨hS2, hEvR⟩
                  subst s2
                  cases hOp : evalBinOpVals op vL vR with
                  | none => simp [hOp] at hEv
                  | some vRes =>
                      simp [hOp] at hEv
                      rcases hEv with ⟨rfl, rfl⟩
                      refine ⟨rfl, ?_⟩
                      simp only [lowerPureSurfaceExpr]
                      rw [evalExpr_binOpVals mod sANF op _ _ vL vR hAnd hOr hEvL hEvR]
                      exact hOp
  | .predCall pName args, sSurf, sANF, v, sSurf', hPure, hPV, hSame, hEv => by
      simp only [SurfaceExpr.hasCall] at hPure
      unfold evalSurfaceExpr at hEv
      cases hArgs : evalSurfaceExprList mod ext fuel sSurf args with
      | none => simp [hArgs] at hEv
      | some pairA =>
          rcases pairA with ⟨vs, s1⟩
          simp only [hArgs] at hEv
          rcases lowerPureSurfaceExprList_sound mod ext fuel args sSurf sANF vs s1
              hPure hPV hSame hArgs with ⟨hS1, hEvA⟩
          subst s1
          cases hPred : mod.findPred pName with
          | none => simp [hPred] at hEv
          | some pDecl =>
              simp only [hPred] at hEv
              by_cases hLen : (pDecl.params.length == vs.length) = true
              · simp only [hLen, ↓reduceIte] at hEv
                cases hBody : evalExprAux mod.preds.length mod
                    (sSurf.forPred (pDecl.params.map (·.name)) vs) pDecl.body with
                | none => simp [hBody] at hEv
                | some bv =>
                    cases bv with
                    | bool b =>
                        simp [hBody] at hEv
                        rcases hEv with ⟨rfl, rfl⟩
                        have hSamePred : SameUserState
                            (sSurf.forPred (pDecl.params.map (·.name)) vs)
                            (sANF.forPred (pDecl.params.map (·.name)) vs) :=
                          ⟨hSame.curFrame, hSame.frames, hSame.mem, hSame.memCap, hSame.consts, rfl⟩
                        have hBodyA : evalExprAux mod.preds.length mod
                            (sANF.forPred (pDecl.params.map (·.name)) vs) pDecl.body = some (.bool b) := by
                          rw [← evalExprAux_pred_sameUser mod.preds.length mod _ _
                            (bindParamList (pDecl.params.map (·.name)) vs) pDecl.body rfl hSamePred]
                          exact hBody
                        refine ⟨rfl, ?_⟩
                        simp only [evalExprList] at hEvA
                        simp only [lowerPureSurfaceExpr, evalExpr]
                        unfold evalExprAux
                        rw [hEvA, hPred]
                        dsimp only
                        simp [hLen, hBodyA]
                    | _ => simp [hBody] at hEv
              · simp [hLen] at hEv
  | .call _ _ _, _, _, _, _, hPure, _, _, _ => by
      simp [SurfaceExpr.hasCall] at hPure
termination_by se _ _ _ _ => sizeOf se

theorem lowerPureSurfaceExprList_sound (mod : ModuleIR) (ext : ExtOracle) (fuel : Nat) :
    ∀ (ses : List SurfaceExpr) (sSurf sANF : State) (vs : List Val) (sSurf' : State),
      SurfaceExpr.listHasCall ses = false →
      sSurf.predVars = none →
      SameUserState sSurf sANF →
      evalSurfaceExprList mod ext fuel sSurf ses = some (vs, sSurf') →
      sSurf' = sSurf ∧ evalExprList mod sANF (lowerPureSurfaceExprList ses) = some vs
  | [], sSurf, sANF, vs, sSurf', _, _, _, hEv => by
      simp [evalSurfaceExprList] at hEv
      rcases hEv with ⟨rfl, rfl⟩
      exact ⟨rfl, by simp [lowerPureSurfaceExprList, evalExprList, evalExprListAux]⟩
  | a :: as, sSurf, sANF, vs, sSurf', hPure, hPV, hSame, hEv => by
      simp only [SurfaceExpr.listHasCall, Bool.or_eq_false_iff] at hPure
      rcases hPure with ⟨hPureA, hPureAs⟩
      unfold evalSurfaceExprList at hEv
      cases hA : evalSurfaceExpr mod ext fuel sSurf a with
      | none => simp [hA] at hEv
      | some pairA =>
          rcases pairA with ⟨vA, s1⟩
          simp only [hA] at hEv
          rcases lowerPureSurfaceExpr_sound mod ext fuel a sSurf sANF vA s1
              hPureA hPV hSame hA with ⟨hS1, hEvA⟩
          subst s1
          cases hAs : evalSurfaceExprList mod ext fuel sSurf as with
          | none => simp [hAs] at hEv
          | some pairAs =>
              rcases pairAs with ⟨vsRest, s2⟩
              simp [hAs] at hEv
              rcases hEv with ⟨rfl, rfl⟩
              rcases lowerPureSurfaceExprList_sound mod ext fuel as sSurf sANF vsRest s2
                  hPureAs hPV hSame hAs with ⟨hS2, hEvAs⟩
              subst s2
              refine ⟨rfl, ?_⟩
              simp only [evalExpr] at hEvA
              simp only [evalExprList] at hEvAs ⊢
              simp [lowerPureSurfaceExprList, evalExprListAux, hEvA, hEvAs]
termination_by as _ _ _ _ => sizeOf as
end

theorem lowerPureSurfaceCallee_sound (mod : ModuleIR) (ext : ExtOracle) (fuel : Nat)
    (sc : SurfaceCallee) (sSurf sANF : State) (fnName : String) (sSurf' : State)
    (hPure : sc.hasCall = false)
    (hPV : sSurf.predVars = none)
    (hSame : SameUserState sSurf sANF)
    (hEv : evalSurfaceCallee mod ext fuel sSurf sc = some (fnName, sSurf')) :
    sSurf' = sSurf ∧ resolveCallee mod sANF (lowerPureSurfaceCallee sc) = some fnName := by
  cases sc with
  | direct f =>
      simp [evalSurfaceCallee] at hEv
      rcases hEv with ⟨rfl, rfl⟩
      exact ⟨rfl, by simp [lowerPureSurfaceCallee, resolveCallee]⟩
  | indirect ptr _ =>
      simp only [SurfaceCallee.hasCall] at hPure
      unfold evalSurfaceCallee at hEv
      cases hP : evalSurfaceExpr mod ext fuel sSurf ptr with
      | none => simp [hP] at hEv
      | some pair =>
          rcases pair with ⟨pv, s1⟩
          cases pv with
          | fnRef f =>
              simp [hP] at hEv
              rcases hEv with ⟨rfl, rfl⟩
              rcases lowerPureSurfaceExpr_sound mod ext fuel ptr sSurf sANF (.fnRef f) s1
                  hPure hPV hSame hP with ⟨rfl, hEvP⟩
              exact ⟨rfl, by simp [lowerPureSurfaceCallee, resolveCallee, hEvP]⟩
          | _ => simp [hP] at hEv

/-- Optimizing ANF Expression Lowerer Soundness Theorem (`0` `sorry`):
    Proves that `Zensin.Sema`'s production expression lowerer `anfExprOpt` (which keeps
    call-free expression trees flat via `lowerPureSurfaceExpr` and hoists nested stateful
    calls left-to-right via `anfExpr`) preserves exact `Zs-0` surface value and state semantics. -/
theorem anfExprOpt_sound (mod : ModuleIR) (ext : ExtOracle) (fuel ctr : Nat)
    (se : SurfaceExpr) (sSurf sANF : State) (v : Val) (sSurf' : State)
    (hPV : sSurf.predVars = none)
    (hSame : SameUserState sSurf sANF)
    (hEv : evalSurfaceExpr mod ext fuel sSurf se = some (v, sSurf')) :
    ∃ sANF',
      execStmt mod ext fuel sANF (anfExprOpt ctr se).1 = .next sANF' ∧
      evalExpr mod sANF' (anfExprOpt ctr se).2.1 = some v ∧
      sANF'.predVars = none ∧
      SameUserState sSurf' sANF' ∧
      (∀ k, k < ctr → sANF'.temps sANF'.curFrame k = sANF.temps sANF.curFrame k) := by
  unfold anfExprOpt
  by_cases hC : se.hasCall = true
  · simp only [hC, ↓reduceIte]
    exact anfExpr_sound mod ext fuel ctr se sSurf sANF v sSurf' hPV hSame hEv
  · have hPure : se.hasCall = false := Bool.eq_false_iff.mpr hC
    simp only [hPure, Bool.false_eq_true, ↓reduceIte]
    rcases lowerPureSurfaceExpr_sound mod ext fuel se sSurf sANF v sSurf' hPure hPV hSame hEv with
      ⟨rfl, hEvPure⟩
    exact ⟨sANF, by simp [execStmt], hEvPure, hSame.predVars.symm.trans hPV, hSame, fun _ _ => rfl⟩

/-- End-to-End Optimizing ANF Lowering to Freestanding C11 Theorem (`0` `sorry`):
    Compiling any `SurfaceExpr` through `anfExprOpt` -> `compileStmt` / `compileExpr`
    executes in Freestanding C11 (`execCStmt`) in deterministic left-to-right `Zs-0`
    evaluation order with zero C Undefined Behavior and identical user-visible state. -/
theorem anfExprOpt_c_left_to_right_sound
    (mod : ModuleIR) (ext : ExtOracle) (fuel ctr : Nat)
    (se : SurfaceExpr) (sSurf sANF : State) (v : Val) (sSurf' : State)
    (hPV : sSurf.predVars = none)
    (hSame : SameUserState sSurf sANF)
    (hEv : evalSurfaceExpr mod ext fuel sSurf se = some (v, sSurf')) :
    ∃ sC',
      execCStmt (compileModule mod) ext fuel sANF (compileStmt mod (anfExprOpt ctr se).1) = .next sC' ∧
      evalCExpr (compileModule mod) sC' (compileExpr mod (anfExprOpt ctr se).2.1) = some v ∧
      SameUserState sSurf' sC' := by
  rcases anfExprOpt_sound mod ext fuel ctr se sSurf sANF v sSurf' hPV hSame hEv with
    ⟨sANF', hExANF, hEvANF, _, hSame', _⟩
  have hSim := compileStmt_simulation mod ext fuel (anfExprOpt ctr se).1 sANF
  rw [hExANF, SimulatesOutcome] at hSim
  have hcEv := compileExpr_correct mod sANF' (anfExprOpt ctr se).2.1 v hEvANF
  exact ⟨sANF', hSim, hcEv, hSame'⟩

end Zensin
