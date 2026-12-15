/- Modular Inter-Procedural Weakest-Precondition VC Generator (`wpStmt`) and
   Machine-Checked Soundness Theorem (`vc_soundness`) for Full `Zs-0` Modules in Lean 4.

   Covers:
   - Multi-function modules (`ModuleVerified`) with direct & indirect (`#fn` / `@fp`) calls,
     including mutual recursion and stack-frame `#local` / `#mem[i]` `MemRef` aliasing.
   - External hardware / ABI boundaries (`ExtConforms` for `ext fn` preconditions/postconditions).
   - `#`/`@` `MemRef` indirect stores (`storeDeref`), memory bounds (`storeMem`), loop invariants,
     and `must(...)` contract gates.

   Proves (`0` `sorry`) that whenever `ModuleVerified mod specs`, `ExtConforms mod ext`, and
   `wpStmt mod specs st Q R s` hold:
   1. `execStmt mod ext fuel s st` NEVER triggers `.mustFail`.
   2. `execStmt mod ext fuel s st` NEVER triggers `.trap` (100% UB-free execution).
   3. Normal completion `.next s'` satisfies `Q s'` and `.returned rv s'` satisfies `R rv s'`. -/

import Zensin.CoreSemantics

namespace Zensin

/-- Modular Hoare contract for an internal `Zs-0` function:
    - `pre argVals sPre`              : caller obligation before pushing callee's frame.
    - `post argVals sPre retVal sRet` : callee guarantee on `(retVal, sRet)` after popping
                                        callee's stack frame back to `sPre.curFrame`. -/
structure FnSpec where
  pre  : List Val → State → Prop
  post : List Val → State → Option Val → State → Prop

abbrev FnSpecEnv := String → FnSpec

def emptySpecs : FnSpecEnv :=
  fun _ => { pre := fun _ _ => False, post := fun _ _ _ _ => True }

/-- External ABI conformance hypothesis for `mod.extFns`:
    Whenever a caller satisfies an `ext fn`'s precondition `evalExtPre = some true`,
    the external implementation returns a well-typed result satisfying `evalExtPost = some true`. -/
def ExtConforms (mod : ModuleIR) (ext : ExtOracle) : Prop :=
  ∀ (fnName : String) (extDecl : ExtFnDecl) (argVals : List Val) (s : State),
    mod.findExtFn fnName = some extDecl →
    argVals.length = extDecl.params.length →
    evalExtPre mod extDecl argVals s = some true →
    ∃ retVal sRawPost,
      ext extDecl.name argVals s.scrubTemps = some (retVal, sRawPost) ∧
      retVal.isSome = extDecl.retType.isSome ∧
      evalExtPost mod extDecl argVals retVal (mergeExtState s sRawPost) = some true ∧
      ByteEffects extDecl argVals s (mergeExtState s sRawPost)

theorem extConforms_no_ext (mod : ModuleIR) (ext : ExtOracle) (h : mod.extFns = []) :
    ExtConforms mod ext := by
  intro fnName extDecl _ _ hFind
  simp [ModuleIR.findExtFn, h] at hFind

theorem extConforms_empty (ext : ExtOracle) : ExtConforms ModuleIR.empty ext :=
  extConforms_no_ext ModuleIR.empty ext rfl

/-- Modular weakest-precondition VC generator for full `Zs-0` ANF Core statements.
    `Q` is the fallthrough postcondition; `R` is the function-return postcondition. -/
def wpStmt (mod : ModuleIR) (specs : FnSpecEnv) (st : Stmt)
    (Q : State → Prop) (R : Option Val → State → Prop) (s : State) : Prop :=
  match st with
  | .skip => Q s
  | .srcLine _ => Q s
  | .seq s1 s2 => wpStmt mod specs s1 (fun sMid => wpStmt mod specs s2 Q R sMid) R s
  | .letBind x e _ => ∃ v, evalExpr mod s e = some v ∧ Q (s.setVar x v)
  | .letTmp idx e _ => ∃ v, evalExpr mod s e = some v ∧ Q (s.setTmp idx v)
  | .assignVar x e => ∃ v, evalExpr mod s e = some v ∧ Q (s.setVar x v)
  | .assignTmp idx e => ∃ v, evalExpr mod s e = some v ∧ Q (s.setTmp idx v)
  | .storeMem r idxE valE =>
      ∃ idx w,
        evalExpr mod s idxE = some (.word idx) ∧
        (idx < s.memCap r) = true ∧
        evalExpr mod s valE = some (.word w) ∧
        Q (s.setMem r idx w)
  | .storeDeref ptrE valE =>
      ∃ r v s',
        evalExpr mod s ptrE = some (.ref r) ∧
        evalExpr mod s valE = some v ∧
        s.writeRef r v = some s' ∧
        Q s'
  | .callStmt dest callee args =>
      ∃ fnName argVals,
        resolveCallee mod s callee = some fnName ∧
        evalExprList mod s args = some argVals ∧
        match mod.findFn fnName with
        | some fnDecl =>
            argVals.length = fnDecl.params.length ∧
            (specs fnName).pre argVals s ∧
            ∀ retVal sRet,
              retVal.isSome = fnDecl.retType.isSome →
              (specs fnName).post argVals s retVal sRet →
              ∃ sNext, applyCallDest sRet dest fnDecl.retType retVal = some sNext ∧ Q sNext
        | none =>
            match mod.findExtFn fnName with
            | some extDecl =>
                argVals.length = extDecl.params.length ∧
                evalExtPre mod extDecl argVals s = some true ∧
                ∀ retVal sRawPost,
                  retVal.isSome = extDecl.retType.isSome →
                  (evalExtPost mod extDecl argVals retVal (mergeExtState s sRawPost) = some true ∧
                   ByteEffects extDecl argVals s (mergeExtState s sRawPost)) →
                  ∃ sNext,
                    applyCallDest (mergeExtState s sRawPost) dest extDecl.retType retVal = some sNext ∧
                    Q sNext
            | none => False
  | .must c => evalExpr mod s c = some (.bool true) ∧ Q s
  | .ite c tBr eBr =>
      ∃ b, evalExpr mod s c = some (.bool b) ∧
        (if b = true then wpStmt mod specs tBr Q R s else wpStmt mod specs eBr Q R s)
  | .whileLoop c body =>
      ∃ (Inv : State → Prop),
        Inv s ∧
        (∀ s1, Inv s1 →
          ∃ b, evalExpr mod s1 c = some (.bool b) ∧
            (if b = true then wpStmt mod specs body Inv R s1 else Q s1))
  | .ret none => R none s
  | .ret (some e) => ∃ v, evalExpr mod s e = some v ∧ R (some v) s

/-- Verification obligation for a single function `fnDecl` against `(specs fnName)`. -/
def FnVerified (mod : ModuleIR) (specs : FnSpecEnv) (fnName : String) (fnDecl : FnIR) : Prop :=
  ∀ (argVals : List Val) (sPre : State),
    argVals.length = fnDecl.params.length →
    (specs fnName).pre argVals sPre →
    let sCall := sPre.pushCallFrame (fnDecl.params.map (·.name)) argVals
    wpStmt mod specs fnDecl.body
      (fun sAfter =>
        fnDecl.retType = none ∧
        (specs fnName).post argVals sPre none (sAfter.popCallFrame sPre))
      (fun retVal sAfter =>
        retVal.isSome = fnDecl.retType.isSome ∧
        (specs fnName).post argVals sPre retVal (sAfter.popCallFrame sPre))
      sCall

/-- Whole-module verification judgement: every function in `mod.fns` satisfies its contract. -/
def ModuleVerified (mod : ModuleIR) (specs : FnSpecEnv) : Prop :=
  ∀ (fnName : String) (fnDecl : FnIR),
    mod.findFn fnName = some fnDecl → FnVerified mod specs fnName fnDecl

theorem moduleVerified_empty (specs : FnSpecEnv) : ModuleVerified ModuleIR.empty specs := by
  intro fnName fnDecl hFind
  simp [ModuleIR.empty, ModuleIR.findFn] at hFind

/-- Predicate characterizing safe, contract-abiding execution outcomes. -/
def SafeOutcome (out : ExecOutcome) (Q : State → Prop) (R : Option Val → State → Prop) : Prop :=
  match out with
  | .next s'        => Q s'
  | .returned rv s' => R rv s'
  | .outOfFuel      => True
  | .mustFail       => False
  | .trap           => False

/-- Core Multi-Function VC Soundness Theorem:
    For any verified `ModuleIR` (`ModuleVerified mod specs`) and conforming external ABI
    (`ExtConforms mod ext`), `wpStmt` guarantees zero `.mustFail` and zero `.trap` across
    all execution fuels, inter-procedural call chains, `MemRef` pointer mutations, and loops. -/
theorem vc_soundness
    (mod : ModuleIR) (specs : FnSpecEnv) (ext : ExtOracle)
    (hMod : ModuleVerified mod specs)
    (hExt : ExtConforms mod ext) :
    ∀ (fuel : Nat) (st : Stmt) (s : State)
      (Q : State → Prop) (R : Option Val → State → Prop),
      wpStmt mod specs st Q R s →
      SafeOutcome (execStmt mod ext fuel s st) Q R := by
  intro fuel
  induction fuel with
  | zero =>
      intro st
      induction st with
      | skip =>
          intro s Q R h
          simp [execStmt, wpStmt, SafeOutcome] at *
          exact h
      | srcLine _ =>
          intro s Q R h
          simp [execStmt, wpStmt, SafeOutcome] at *
          exact h
      | seq s1 s2 ih1 ih2 =>
          intro s Q R h
          simp only [wpStmt] at h
          have h1 := ih1 s (fun sMid => wpStmt mod specs s2 Q R sMid) R h
          rw [execStmt]
          cases hOut : execStmt mod ext 0 s s1 <;> simp [hOut, SafeOutcome] at h1 ⊢
          · exact ih2 _ Q R h1
          · exact h1
      | letBind x e _ =>
          intro s Q R h
          rcases h with ⟨v, hv, hq⟩
          simp [execStmt, hv, SafeOutcome, hq]
      | letTmp idx e _ =>
          intro s Q R h
          rcases h with ⟨v, hv, hq⟩
          simp [execStmt, hv, SafeOutcome, hq]
      | assignVar x e =>
          intro s Q R h
          rcases h with ⟨v, hv, hq⟩
          simp [execStmt, hv, SafeOutcome, hq]
      | assignTmp idx e =>
          intro s Q R h
          rcases h with ⟨v, hv, hq⟩
          simp [execStmt, hv, SafeOutcome, hq]
      | storeMem r idxE valE =>
          intro s Q R h
          rcases h with ⟨idx, w, hIdx, hLt, hVal, hq⟩
          simp [execStmt, hIdx, hLt, hVal, SafeOutcome, hq]
      | storeDeref ptrE valE =>
          intro s Q R h
          rcases h with ⟨r, v, s', hPtr, hVal, hW, hq⟩
          simp [execStmt, hPtr, hVal, hW, SafeOutcome, hq]
      | callStmt dest callee args =>
          intro s Q R _h
          simp [execStmt, SafeOutcome]
      | must c =>
          intro s Q R h
          rcases h with ⟨hc, hq⟩
          simp [execStmt, hc, SafeOutcome, hq]
      | ite c tBr eBr ihT ihE =>
          intro s Q R h
          rcases h with ⟨b, hb, hBr⟩
          cases b
          · simp at hBr
            rw [execStmt, hb]
            exact ihE s Q R hBr
          · simp at hBr
            rw [execStmt, hb]
            exact ihT s Q R hBr
      | whileLoop c body _ihB =>
          intro s Q R _h
          simp [execStmt, SafeOutcome]
      | ret optE =>
          intro s Q R h
          cases optE with
          | none =>
              simp [execStmt, wpStmt, SafeOutcome] at *
              exact h
          | some e =>
              rcases h with ⟨v, hv, hr⟩
              simp [execStmt, hv, SafeOutcome, hr]
  | succ fuel' ihFuel =>
      intro st
      induction st with
      | skip =>
          intro s Q R h
          simp [execStmt, wpStmt, SafeOutcome] at *
          exact h
      | srcLine _ =>
          intro s Q R h
          simp [execStmt, wpStmt, SafeOutcome] at *
          exact h
      | seq s1 s2 ih1 ih2 =>
          intro s Q R h
          simp only [wpStmt] at h
          have h1 := ih1 s (fun sMid => wpStmt mod specs s2 Q R sMid) R h
          rw [execStmt]
          cases hOut : execStmt mod ext (fuel' + 1) s s1 <;> simp [hOut, SafeOutcome] at h1 ⊢
          · exact ih2 _ Q R h1
          · exact h1
      | letBind x e _ =>
          intro s Q R h
          rcases h with ⟨v, hv, hq⟩
          simp [execStmt, hv, SafeOutcome, hq]
      | letTmp idx e _ =>
          intro s Q R h
          rcases h with ⟨v, hv, hq⟩
          simp [execStmt, hv, SafeOutcome, hq]
      | assignVar x e =>
          intro s Q R h
          rcases h with ⟨v, hv, hq⟩
          simp [execStmt, hv, SafeOutcome, hq]
      | assignTmp idx e =>
          intro s Q R h
          rcases h with ⟨v, hv, hq⟩
          simp [execStmt, hv, SafeOutcome, hq]
      | storeMem r idxE valE =>
          intro s Q R h
          rcases h with ⟨idx, w, hIdx, hLt, hVal, hq⟩
          simp [execStmt, hIdx, hLt, hVal, SafeOutcome, hq]
      | storeDeref ptrE valE =>
          intro s Q R h
          rcases h with ⟨r, v, s', hPtr, hVal, hW, hq⟩
          simp [execStmt, hPtr, hVal, hW, SafeOutcome, hq]
      | callStmt dest callee args =>
          intro s Q R h
          simp only [wpStmt] at h
          rcases h with ⟨fnName, argVals, hCal, hArgs, hDispatch⟩
          rw [execStmt]
          simp only [hCal, hArgs]
          cases hFn : mod.findFn fnName with
          | some fnDecl =>
              simp only [hFn] at hDispatch
              rcases hDispatch with ⟨hLen, hPre, hCont⟩
              have hLenB : (argVals.length == fnDecl.params.length) = true := beq_iff_eq.mpr hLen
              simp only [hLenB, ↓reduceIte]
              have hBodyWP := hMod fnName fnDecl hFn argVals s hLen hPre
              have hSafeBody :=
                ihFuel fnDecl.body (s.pushCallFrame (fnDecl.params.map (·.name)) argVals) _ _ hBodyWP
              cases hOut : execStmt mod ext fuel'
                  (s.pushCallFrame (fnDecl.params.map (·.name)) argVals) fnDecl.body with
              | next sAfter =>
                  simp only [hOut, SafeOutcome] at hSafeBody
                  rcases hSafeBody with ⟨hRetNone, hPost⟩
                  have hIsSome : (none : Option Val).isSome = fnDecl.retType.isSome := by
                    simp [hRetNone]
                  rcases hCont none (sAfter.popCallFrame s) hIsSome hPost with ⟨sNext, hApply, hQ⟩
                  have hApplyNone : applyCallDest (sAfter.popCallFrame s) dest none none = some sNext := by
                    simpa [hRetNone] using hApply
                  simp [hRetNone, hApplyNone, SafeOutcome, hQ]
              | returned retVal sAfter =>
                  simp only [hOut, SafeOutcome] at hSafeBody
                  rcases hSafeBody with ⟨hIsSome, hPost⟩
                  rcases hCont retVal (sAfter.popCallFrame s) hIsSome hPost with ⟨sNext, hApply, hQ⟩
                  simp [hApply, SafeOutcome, hQ]
              | mustFail =>
                  simp [hOut, SafeOutcome] at hSafeBody
              | trap =>
                  simp [hOut, SafeOutcome] at hSafeBody
              | outOfFuel =>
                  simp [SafeOutcome]
          | none =>
              simp only [hFn] at hDispatch
              cases hExtFn : mod.findExtFn fnName with
              | none =>
                  simp [hExtFn] at hDispatch
              | some extDecl =>
                  simp only [hExtFn] at hDispatch
                  rcases hDispatch with ⟨hLen, hPre, hCont⟩
                  have hLenB : (argVals.length == extDecl.params.length) = true := beq_iff_eq.mpr hLen
                  rcases hExt fnName extDecl argVals s hExtFn hLen hPre with
                    ⟨retVal, sRawPost, hCall, hIsSome, hPost⟩
                  rcases hCont retVal sRawPost hIsSome hPost with ⟨sNext, hApply, hQ⟩
                  simp [hLenB, hPre, hCall, hApply, SafeOutcome, hQ]
      | must c =>
          intro s Q R h
          rcases h with ⟨hc, hq⟩
          simp [execStmt, hc, SafeOutcome, hq]
      | ite c tBr eBr ihT ihE =>
          intro s Q R h
          rcases h with ⟨b, hb, hBr⟩
          cases b
          · simp at hBr
            rw [execStmt, hb]
            exact ihE s Q R hBr
          · simp at hBr
            rw [execStmt, hb]
            exact ihT s Q R hBr
      | whileLoop c body _ihB =>
          intro s Q R h
          rcases h with ⟨Inv, hInv0, hStep⟩
          rcases hStep s hInv0 with ⟨b, hb, hBr⟩
          cases b
          · simp at hBr
            rw [execStmt]
            simp [hb, SafeOutcome, hBr]
          · simp at hBr
            rw [execStmt]
            simp only [hb]
            have hBody := ihFuel body s Inv R hBr
            cases hOut : execStmt mod ext fuel' s body <;> simp [hOut, SafeOutcome] at hBody ⊢
            · have hNextLoop : wpStmt mod specs (.whileLoop c body) Q R _ := ⟨Inv, hBody, hStep⟩
              exact ihFuel (.whileLoop c body) _ Q R hNextLoop
            · exact hBody
      | ret optE =>
          intro s Q R h
          cases optE with
          | none =>
              simp [execStmt, wpStmt, SafeOutcome] at *
              exact h
          | some e =>
              rcases h with ⟨v, hv, hr⟩
              simp [execStmt, hv, SafeOutcome, hr]

/- =========================================================================
   Compositional Multi-Module (`import`) Linking & Verification Soundness
   ========================================================================= -/

/-- Structural module-extension relation witnessing that `linked` preserves all predicate,
    function, and external hardware declarations of an imported module `dep` without
    shadowing `dep`'s `ext fn` contracts with internal functions. -/
structure ModuleExtends (dep linked : ModuleIR) : Prop where
  preds_le    : dep.preds.length ≤ linked.preds.length
  findPred    : ∀ p d, dep.findPred p = some d → linked.findPred p = some d
  findFn      : ∀ f d, dep.findFn f = some d → linked.findFn f = some d
  findExtFn   : ∀ f d, dep.findExtFn f = some d → linked.findExtFn f = some d
  extNoShadow : ∀ f d, dep.findExtFn f = some d → dep.findFn f = none → linked.findFn f = none

theorem ModuleExtends.refl (mod : ModuleIR) : ModuleExtends mod mod where
  preds_le    := Nat.le_refl _
  findPred    := fun _ _ h => h
  findFn      := fun _ _ h => h
  findExtFn   := fun _ _ h => h
  extNoShadow := fun _ _ _ hNo => hNo

/-- Linking `dep` with `app` via `ModuleIR.link` always forms a valid `ModuleExtends`
    extension provided `app`'s local function definitions do not shadow `dep`'s `ext fn` names. -/
theorem ModuleIR.link_extends (dep app : ModuleIR)
    (hNoShadow : ∀ fn ∈ app.fns, dep.findExtFn fn.name = none) :
    ModuleExtends dep (dep.link app) where
  preds_le := by
    simp [ModuleIR.link]
  findPred := by
    intro p d hFind
    unfold ModuleIR.findPred at hFind
    simp [ModuleIR.link, ModuleIR.findPred, List.find?_append, hFind]
  findFn := by
    intro f d hFind
    unfold ModuleIR.findFn at hFind
    simp [ModuleIR.link, ModuleIR.findFn, List.find?_append, hFind]
  findExtFn := by
    intro f d hFind
    unfold ModuleIR.findExtFn at hFind
    simp [ModuleIR.link, ModuleIR.findExtFn, List.find?_append, hFind]
  extNoShadow := by
    intro f d hExt hNoDepFn
    simp only [ModuleIR.link, ModuleIR.findFn, List.find?_append,
      show dep.fns.find? (fun x => x.name == f) = none from hNoDepFn, Option.none_or]
    cases hApp : app.fns.find? (fun x => x.name == f) with
    | none => rfl
    | some fnDecl =>
        have hMem : fnDecl ∈ app.fns := List.mem_of_find?_eq_some hApp
        have hBeq : (fnDecl.name == f) = true :=
          List.find?_some (p := fun x : FnIR => x.name == f) hApp
        have hName : fnDecl.name = f := beq_iff_eq.mp hBeq
        have hNone := hNoShadow fnDecl hMem
        rw [hName, hExt] at hNone
        contradiction

mutual
/-- Monotonicity of pure expression evaluation across module linking (`import`) and predicate fuel. -/
theorem evalExprAux_extends (dep linked : ModuleIR) (hExt : ModuleExtends dep linked)
    (pFuel₁ pFuel₂ : Nat) (hFuel : pFuel₁ ≤ pFuel₂) (s : State) :
    ∀ (e : Expr) (v : Val),
      evalExprAux pFuel₁ dep s e = some v →
      evalExprAux pFuel₂ linked s e = some v
  | .wordLit w, v => by
      intro h; simpa [evalExprAux] using h
  | .boolLit b, v => by
      intro h; simpa [evalExprAux] using h
  | .var x, v => by
      intro h; simpa [evalExprAux] using h
  | .tmp idx, v => by
      intro h; simpa [evalExprAux] using h
  | .constVar c, v => by
      intro h; simpa [evalExprAux] using h
  | .memLoad r idxE, v => by
      intro h
      rw [evalExprAux] at h ⊢
      cases hI : evalExprAux pFuel₁ dep s idxE with
      | none => simp [hI] at h
      | some iv =>
          simp only [hI] at h
          have hI' := evalExprAux_extends dep linked hExt pFuel₁ pFuel₂ hFuel s idxE iv hI
          simpa [hI'] using h
  | .refVar x, v => by
      intro h; simpa [evalExprAux] using h
  | .refMem r idxE, v => by
      intro h
      rw [evalExprAux] at h ⊢
      cases hI : evalExprAux pFuel₁ dep s idxE with
      | none => simp [hI] at h
      | some iv =>
          simp only [hI] at h
          have hI' := evalExprAux_extends dep linked hExt pFuel₁ pFuel₂ hFuel s idxE iv hI
          simpa [hI'] using h
  | .fnRef fnName, v => by
      intro h
      rw [evalExprAux] at h ⊢
      by_cases hOk : ((dep.findFn fnName).isSome || (dep.findExtFn fnName).isSome) = true
      · simp only [hOk, ↓reduceIte] at h
        have hOkL : ((linked.findFn fnName).isSome || (linked.findExtFn fnName).isSome) = true := by
          cases hF : dep.findFn fnName with
          | some fnD =>
              rw [hExt.findFn fnName fnD hF]
              simp
          | none =>
              simp [hF] at hOk
              cases hE : dep.findExtFn fnName with
              | none => simp [hE] at hOk
              | some extD =>
                  rw [hExt.findExtFn fnName extD hE]
                  simp
        simpa [hOkL] using h
      · simp [hOk] at h
  | .deref ptrE, v => by
      intro h
      rw [evalExprAux] at h ⊢
      cases hP : evalExprAux pFuel₁ dep s ptrE with
      | none => simp [hP] at h
      | some pv =>
          simp only [hP] at h
          have hP' := evalExprAux_extends dep linked hExt pFuel₁ pFuel₂ hFuel s ptrE pv hP
          simpa [hP'] using h
  | .unary op e1, v => by
      intro h
      unfold evalExprAux at h ⊢
      cases hE : evalExprAux pFuel₁ dep s e1 with
      | none =>
          rw [hE] at h
          cases op <;> simp at h
      | some ev =>
          have hE' := evalExprAux_extends dep linked hExt pFuel₁ pFuel₂ hFuel s e1 ev hE
          rw [hE] at h
          rw [hE']
          exact h
  | .binary op lE rE, v => by
      intro h
      cases op with
      | logAnd =>
          unfold evalExprAux at h ⊢
          cases hL : evalExprAux pFuel₁ dep s lE with
          | none => rw [hL] at h; simp at h
          | some lv =>
              have hL' := evalExprAux_extends dep linked hExt pFuel₁ pFuel₂ hFuel s lE lv hL
              rw [hL] at h; rw [hL']
              cases lv with
              | bool b =>
                  cases b
                  · exact h
                  · cases hR : evalExprAux pFuel₁ dep s rE with
                    | none => rw [hR] at h; simp at h
                    | some rv =>
                        have hR' := evalExprAux_extends dep linked hExt pFuel₁ pFuel₂ hFuel s rE rv hR
                        rw [hR] at h; rw [hR']
                        exact h
              | _ => simp at h
      | logOr =>
          unfold evalExprAux at h ⊢
          cases hL : evalExprAux pFuel₁ dep s lE with
          | none => rw [hL] at h; simp at h
          | some lv =>
              have hL' := evalExprAux_extends dep linked hExt pFuel₁ pFuel₂ hFuel s lE lv hL
              rw [hL] at h; rw [hL']
              cases lv with
              | bool b =>
                  cases b
                  · cases hR : evalExprAux pFuel₁ dep s rE with
                    | none => rw [hR] at h; simp at h
                    | some rv =>
                        have hR' := evalExprAux_extends dep linked hExt pFuel₁ pFuel₂ hFuel s rE rv hR
                        rw [hR] at h; rw [hR']
                        exact h
                  · exact h
              | _ => simp at h
      | _ =>
          unfold evalExprAux at h ⊢
          cases hL : evalExprAux pFuel₁ dep s lE with
          | none => rw [hL] at h; simp at h
          | some lv =>
              have hL' := evalExprAux_extends dep linked hExt pFuel₁ pFuel₂ hFuel s lE lv hL
              cases hR : evalExprAux pFuel₁ dep s rE with
              | none =>
                  rw [hL, hR] at h
                  cases lv <;> simp at h
              | some rv =>
                  have hR' := evalExprAux_extends dep linked hExt pFuel₁ pFuel₂ hFuel s rE rv hR
                  rw [hL, hR] at h
                  rw [hL', hR']
                  exact h
  | .predCall pName args, v => by
      intro h
      rw [evalExprAux] at h ⊢
      cases hArgs : evalExprListAux pFuel₁ dep s args with
      | none => simp [hArgs] at h
      | some vs =>
          simp only [hArgs] at h
          have hArgs' := evalExprListAux_extends dep linked hExt pFuel₁ pFuel₂ hFuel s args vs hArgs
          simp only [hArgs']
          cases pFuel₁ with
          | zero => simp at h
          | succ pFuel₁' =>
              cases pFuel₂ with
              | zero => omega
              | succ pFuel₂' =>
                  cases hPred : dep.findPred pName with
                  | none => simp [hPred] at h
                  | some pDecl =>
                      simp only [hPred] at h
                      rw [hExt.findPred pName pDecl hPred]
                      by_cases hLen : (pDecl.params.length == vs.length) = true
                      · simp only [hLen, ↓reduceIte] at h ⊢
                        cases hBody : evalExprAux pFuel₁' dep
                            (s.forPred (pDecl.params.map (·.name)) vs) pDecl.body with
                        | none => simp [hBody] at h
                        | some bv =>
                            have hFuel' : pFuel₁' ≤ pFuel₂' := by omega
                            have hBody' := evalExprAux_extends dep linked hExt pFuel₁' pFuel₂' hFuel'
                              (s.forPred (pDecl.params.map (·.name)) vs) pDecl.body bv hBody
                            simpa [hBody, hBody'] using h
                      · simp [hLen] at h
termination_by e _ => (pFuel₁, sizeOf e)

theorem evalExprListAux_extends (dep linked : ModuleIR) (hExt : ModuleExtends dep linked)
    (pFuel₁ pFuel₂ : Nat) (hFuel : pFuel₁ ≤ pFuel₂) (s : State) :
    ∀ (es : List Expr) (vs : List Val),
      evalExprListAux pFuel₁ dep s es = some vs →
      evalExprListAux pFuel₂ linked s es = some vs
  | [], vs => by
      intro h; simpa [evalExprListAux] using h
  | e :: rest, vs => by
      intro h
      rw [evalExprListAux] at h ⊢
      cases hE : evalExprAux pFuel₁ dep s e with
      | none => simp [hE] at h
      | some v =>
          simp only [hE] at h
          cases hR : evalExprListAux pFuel₁ dep s rest with
          | none => simp [hR] at h
          | some vsRest =>
              have hE' := evalExprAux_extends dep linked hExt pFuel₁ pFuel₂ hFuel s e v hE
              have hR' := evalExprListAux_extends dep linked hExt pFuel₁ pFuel₂ hFuel s rest vsRest hR
              simpa [hR, hE', hR'] using h
termination_by es _ => (pFuel₁, sizeOf es)
end

theorem evalExpr_extends (dep linked : ModuleIR) (hExt : ModuleExtends dep linked)
    (s : State) (e : Expr) (v : Val) :
    evalExpr dep s e = some v →
    evalExpr linked s e = some v :=
  evalExprAux_extends dep linked hExt (dep.preds.length + 1) (linked.preds.length + 1)
    (Nat.add_le_add_right hExt.preds_le 1) s e v

theorem evalExprList_extends (dep linked : ModuleIR) (hExt : ModuleExtends dep linked)
    (s : State) (es : List Expr) (vs : List Val) :
    evalExprList dep s es = some vs →
    evalExprList linked s es = some vs :=
  evalExprListAux_extends dep linked hExt (dep.preds.length + 1) (linked.preds.length + 1)
    (Nat.add_le_add_right hExt.preds_le 1) s es vs

theorem resolveCallee_extends (dep linked : ModuleIR) (hExt : ModuleExtends dep linked)
    (s : State) (callee : Callee) (fnName : String) :
    resolveCallee dep s callee = some fnName →
    resolveCallee linked s callee = some fnName := by
  cases callee with
  | direct f =>
      intro h; simpa [resolveCallee] using h
  | indirect ptrE =>
      intro h
      simp only [resolveCallee] at h ⊢
      cases hP : evalExpr dep s ptrE with
      | none => simp [hP] at h
      | some pv =>
          have hP' := evalExpr_extends dep linked hExt s ptrE pv hP
          simpa [hP, hP'] using h

theorem evalExtPre_extends (dep linked : ModuleIR) (hExt : ModuleExtends dep linked)
    (extDecl : ExtFnDecl) (argVals : List Val) (s : State) :
    evalExtPre dep extDecl argVals s = some true →
    evalExtPre linked extDecl argVals s = some true := by
  unfold evalExtPre
  split
  · intro h; exact h
  cases extDecl.preCond with
  | none => intro h; exact h
  | some preE =>
      intro h
      cases hE : evalExpr dep (s.pushCallFrame (extDecl.params.map (·.name)) argVals) preE with
      | none => simp [hE] at h
      | some v =>
          have hE' := evalExpr_extends dep linked hExt _ preE v hE
          simpa [hE, hE'] using h

mutual
/-- Acyclic well-scoped expression judgement at predicate-nesting depth `≤ k` in `mod`.
    Used to establish exact evaluation invariance (`evalExprAux_closed_eq`) for `ext fn`
    contract expressions across arbitrary downstream `import` extensions. -/
inductive ExprClosedAt : Nat → ModuleIR → Expr → Prop where
  | wordLit  {k m w} : ExprClosedAt k m (.wordLit w)
  | boolLit  {k m b} : ExprClosedAt k m (.boolLit b)
  | var      {k m x} : ExprClosedAt k m (.var x)
  | tmp      {k m i} : ExprClosedAt k m (.tmp i)
  | constVar {k m c} : ExprClosedAt k m (.constVar c)
  | memLoad  {k m r i} : ExprClosedAt k m i → ExprClosedAt k m (.memLoad r i)
  | refVar   {k m x} : ExprClosedAt k m (.refVar x)
  | refMem   {k m r i} : ExprClosedAt k m i → ExprClosedAt k m (.refMem r i)
  | fnRef    {k m f} :
      ((m.findFn f).isSome || (m.findExtFn f).isSome) = true →
      ExprClosedAt k m (.fnRef f)
  | deref    {k m p} : ExprClosedAt k m p → ExprClosedAt k m (.deref p)
  | unary    {k m op e} : ExprClosedAt k m e → ExprClosedAt k m (.unary op e)
  | binary   {k m op l r} :
      ExprClosedAt k m l → ExprClosedAt k m r → ExprClosedAt k m (.binary op l r)
  | predCall {k m p args pDecl} :
      ExprListClosedAt (k + 1) m args →
      m.findPred p = some pDecl →
      ExprClosedAt k m pDecl.body →
      ExprClosedAt (k + 1) m (.predCall p args)

inductive ExprListClosedAt : Nat → ModuleIR → List Expr → Prop where
  | nil  {k m} : ExprListClosedAt k m []
  | cons {k m e es} :
      ExprClosedAt k m e → ExprListClosedAt k m es → ExprListClosedAt k m (e :: es)
end

mutual
theorem evalExprAux_closed_eq (dep linked : ModuleIR) (hExt : ModuleExtends dep linked) :
    ∀ {k : Nat} {e : Expr},
      ExprClosedAt k dep e →
      ∀ (f₁ f₂ : Nat) (_hf₁ : k ≤ f₁) (_hf₂ : k ≤ f₂) (s : State),
        evalExprAux f₁ dep s e = evalExprAux f₂ linked s e
  | _, _, .wordLit, _, _, _, _, _ => by simp [evalExprAux]
  | _, _, .boolLit, _, _, _, _, _ => by simp [evalExprAux]
  | _, _, .var, _, _, _, _, _ => by simp [evalExprAux]
  | _, _, .tmp, _, _, _, _, _ => by simp [evalExprAux]
  | _, _, .constVar, _, _, _, _, _ => by simp [evalExprAux]
  | _, _, .memLoad hI, f₁, f₂, hf₁, hf₂, s => by
      have ih := evalExprAux_closed_eq dep linked hExt hI f₁ f₂ hf₁ hf₂ s
      rw [evalExprAux, evalExprAux, ih]
  | _, _, .refVar, _, _, _, _, _ => by simp [evalExprAux]
  | _, _, .refMem hI, f₁, f₂, hf₁, hf₂, s => by
      have ih := evalExprAux_closed_eq dep linked hExt hI f₁ f₂ hf₁ hf₂ s
      rw [evalExprAux, evalExprAux, ih]
  | _, _, .fnRef (f := fnName) hOk, f₁, f₂, _, _, s => by
      have hOkL : ((linked.findFn fnName).isSome || (linked.findExtFn fnName).isSome) = true := by
        cases hF : dep.findFn fnName with
        | some fnD => rw [hExt.findFn fnName fnD hF]; simp
        | none =>
            simp [hF] at hOk
            cases hE : dep.findExtFn fnName with
            | none => simp [hE] at hOk
            | some extD => rw [hExt.findExtFn fnName extD hE]; simp
      simp [evalExprAux, hOk, hOkL]
  | _, _, .deref hP, f₁, f₂, hf₁, hf₂, s => by
      have ih := evalExprAux_closed_eq dep linked hExt hP f₁ f₂ hf₁ hf₂ s
      rw [evalExprAux, evalExprAux, ih]
  | _, _, .unary (op := op) hE, f₁, f₂, hf₁, hf₂, s => by
      have ih := evalExprAux_closed_eq dep linked hExt hE f₁ f₂ hf₁ hf₂ s
      unfold evalExprAux
      rw [ih]
  | _, _, .binary (op := op) hL hR, f₁, f₂, hf₁, hf₂, s => by
      have ihL := evalExprAux_closed_eq dep linked hExt hL f₁ f₂ hf₁ hf₂ s
      have ihR := evalExprAux_closed_eq dep linked hExt hR f₁ f₂ hf₁ hf₂ s
      cases op <;> (unfold evalExprAux; rw [ihL, ihR])
  | _, _, .predCall (k := k) (p := pName) (pDecl := pDecl) hArgs hPred hBody, f₁, f₂, hf₁, hf₂, s => by
      have ihArgs := evalExprListAux_closed_eq dep linked hExt hArgs f₁ f₂ hf₁ hf₂ s
      cases f₁ with
      | zero => omega
      | succ f₁' =>
          cases f₂ with
          | zero => omega
          | succ f₂' =>
              have hf₁' : k ≤ f₁' := by omega
              have hf₂' : k ≤ f₂' := by omega
              rw [evalExprAux, evalExprAux, ihArgs]
              cases evalExprListAux (f₂' + 1) linked s _ with
              | none => rfl
              | some vs =>
                  simp only [hPred, hExt.findPred pName pDecl hPred]
                  by_cases hLen : (pDecl.params.length == vs.length) = true
                  · simp only [hLen, ↓reduceIte]
                    have ihBody := evalExprAux_closed_eq dep linked hExt hBody f₁' f₂' hf₁' hf₂'
                      (s.forPred (pDecl.params.map (·.name)) vs)
                    rw [ihBody]
                  · simp [hLen]

theorem evalExprListAux_closed_eq (dep linked : ModuleIR) (hExt : ModuleExtends dep linked) :
    ∀ {k : Nat} {es : List Expr},
      ExprListClosedAt k dep es →
      ∀ (f₁ f₂ : Nat) (_hf₁ : k ≤ f₁) (_hf₂ : k ≤ f₂) (s : State),
        evalExprListAux f₁ dep s es = evalExprListAux f₂ linked s es
  | _, _, .nil, _, _, _, _, _ => by simp [evalExprListAux]
  | _, _, .cons hE hRest, f₁, f₂, hf₁, hf₂, s => by
      have ihE := evalExprAux_closed_eq dep linked hExt hE f₁ f₂ hf₁ hf₂ s
      have ihR := evalExprListAux_closed_eq dep linked hExt hRest f₁ f₂ hf₁ hf₂ s
      rw [evalExprListAux, evalExprListAux, ihE, ihR]
end

/-- Every `ext fn` postcondition declared in `mod` is closed with respect to `mod`'s predicates. -/
def ExtPostsClosed (mod : ModuleIR) : Prop :=
  ∀ (fnName : String) (extDecl : ExtFnDecl),
    mod.findExtFn fnName = some extDecl →
    match extDecl.postCond with
    | none => True
    | some postE => ExprClosedAt (mod.preds.length + 1) mod postE

/-- Every `ext fn` precondition declared in `mod` is closed with respect to `mod`'s predicates. -/
def ExtPresClosed (mod : ModuleIR) : Prop :=
  ∀ (fnName : String) (extDecl : ExtFnDecl),
    mod.findExtFn fnName = some extDecl →
    match extDecl.preCond with
    | none => True
    | some preE => ExprClosedAt (mod.preds.length + 1) mod preE

theorem extPostsClosed_no_ext (mod : ModuleIR) (h : mod.extFns = []) : ExtPostsClosed mod := by
  intro fnName extDecl hFind
  simp [ModuleIR.findExtFn, h] at hFind

theorem evalExtPost_closed_eq (dep linked : ModuleIR) (hExt : ModuleExtends dep linked)
    (hClosed : ExtPostsClosed dep) (fnName : String) (extDecl : ExtFnDecl)
    (hFind : dep.findExtFn fnName = some extDecl)
    (argVals : List Val) (retVal : Option Val) (sPost : State) :
    evalExtPost dep extDecl argVals retVal sPost =
    evalExtPost linked extDecl argVals retVal sPost := by
  have hC := hClosed fnName extDecl hFind
  unfold evalExtPost
  cases hP : extDecl.postCond with
  | none => rfl
  | some postE =>
      rw [hP] at hC
      simp only
      have hEq := evalExprAux_closed_eq dep linked hExt hC
        (dep.preds.length + 1) (linked.preds.length + 1)
        (Nat.le_refl _) (Nat.add_le_add_right hExt.preds_le 1)
      simp only [evalExpr, hEq]

/-- Standard weakest-precondition postcondition monotonicity. -/
theorem wpStmt_mono (mod : ModuleIR) (specs : FnSpecEnv) :
    ∀ (st : Stmt) (Q₁ Q₂ : State → Prop) (R₁ R₂ : Option Val → State → Prop) (s : State),
      (∀ s', Q₁ s' → Q₂ s') →
      (∀ rv s', R₁ rv s' → R₂ rv s') →
      wpStmt mod specs st Q₁ R₁ s →
      wpStmt mod specs st Q₂ R₂ s := by
  intro st
  induction st with
  | skip =>
      intro Q₁ Q₂ R₁ R₂ s hQ _ h; exact hQ s h
  | srcLine _ =>
      intro Q₁ Q₂ R₁ R₂ s hQ _ h; exact hQ s h
  | seq s1 s2 ih1 ih2 =>
      intro Q₁ Q₂ R₁ R₂ s hQ hR h
      exact ih1 _ _ R₁ R₂ s (fun sMid hMid => ih2 Q₁ Q₂ R₁ R₂ sMid hQ hR hMid) hR h
  | letBind x e _ =>
      intro Q₁ Q₂ _ _ s hQ _ ⟨v, hv, hq⟩; exact ⟨v, hv, hQ _ hq⟩
  | letTmp idx e _ =>
      intro Q₁ Q₂ _ _ s hQ _ ⟨v, hv, hq⟩; exact ⟨v, hv, hQ _ hq⟩
  | assignVar x e =>
      intro Q₁ Q₂ _ _ s hQ _ ⟨v, hv, hq⟩; exact ⟨v, hv, hQ _ hq⟩
  | assignTmp idx e =>
      intro Q₁ Q₂ _ _ s hQ _ ⟨v, hv, hq⟩; exact ⟨v, hv, hQ _ hq⟩
  | storeMem r idxE valE =>
      intro Q₁ Q₂ _ _ s hQ _ ⟨idx, w, hIdx, hLt, hVal, hq⟩
      exact ⟨idx, w, hIdx, hLt, hVal, hQ _ hq⟩
  | storeDeref ptrE valE =>
      intro Q₁ Q₂ _ _ s hQ _ ⟨r, v, s', hPtr, hVal, hW, hq⟩
      exact ⟨r, v, s', hPtr, hVal, hW, hQ _ hq⟩
  | callStmt dest callee args =>
      intro Q₁ Q₂ _ _ s hQ _ ⟨fnName, argVals, hCal, hArgs, hDisp⟩
      refine ⟨fnName, argVals, hCal, hArgs, ?_⟩
      cases hFn : mod.findFn fnName with
      | some fnDecl =>
          simp only [hFn] at hDisp ⊢
          rcases hDisp with ⟨hLen, hPre, hCont⟩
          refine ⟨hLen, hPre, fun rv sRet hSome hPost => ?_⟩
          rcases hCont rv sRet hSome hPost with ⟨sNext, hApp, hq⟩
          exact ⟨sNext, hApp, hQ _ hq⟩
      | none =>
          simp only [hFn] at hDisp ⊢
          cases hExt : mod.findExtFn fnName with
          | none => simp [hExt] at hDisp
          | some extDecl =>
              simp only [hExt] at hDisp ⊢
              rcases hDisp with ⟨hLen, hPre, hCont⟩
              refine ⟨hLen, hPre, fun rv sRaw hSome hPost => ?_⟩
              rcases hCont rv sRaw hSome hPost with ⟨sNext, hApp, hq⟩
              exact ⟨sNext, hApp, hQ _ hq⟩
  | must c =>
      intro Q₁ Q₂ _ _ s hQ _ ⟨hc, hq⟩; exact ⟨hc, hQ _ hq⟩
  | ite c tBr eBr ihT ihE =>
      intro Q₁ Q₂ R₁ R₂ s hQ hR ⟨b, hb, hBr⟩
      refine ⟨b, hb, ?_⟩
      cases b
      · simp at hBr ⊢; exact ihE Q₁ Q₂ R₁ R₂ s hQ hR hBr
      · simp at hBr ⊢; exact ihT Q₁ Q₂ R₁ R₂ s hQ hR hBr
  | whileLoop c body ihB =>
      intro Q₁ Q₂ R₁ R₂ s hQ hR ⟨Inv, hInv0, hStep⟩
      refine ⟨Inv, hInv0, fun s1 hI1 => ?_⟩
      rcases hStep s1 hI1 with ⟨b, hb, hBr⟩
      refine ⟨b, hb, ?_⟩
      cases b
      · simp at hBr ⊢; exact hQ s1 hBr
      · simp at hBr ⊢; exact ihB Inv Inv R₁ R₂ s1 (fun _ h => h) hR hBr
  | ret optE =>
      intro _ _ R₁ R₂ s _ hR h
      cases optE with
      | none => exact hR none s h
      | some e =>
          rcases h with ⟨v, hv, hr⟩
          exact ⟨v, hv, hR (some v) s hr⟩

/-- Weakest-precondition preservation under compositional module linking (`import`). -/
theorem wpStmt_extends (dep linked : ModuleIR) (specs : FnSpecEnv)
    (hExt : ModuleExtends dep linked) (hClosed : ExtPostsClosed dep) :
    ∀ (st : Stmt) (Q : State → Prop) (R : Option Val → State → Prop) (s : State),
      wpStmt dep specs st Q R s →
      wpStmt linked specs st Q R s := by
  intro st
  induction st with
  | skip => intro Q R s h; exact h
  | srcLine _ => intro Q R s h; exact h
  | seq s1 s2 ih1 ih2 =>
      intro Q R s h
      have h1 := ih1 (fun sMid => wpStmt dep specs s2 Q R sMid) R s h
      exact wpStmt_mono linked specs s1 _ _ R R s (fun sMid hMid => ih2 Q R sMid hMid) (fun _ _ hr => hr) h1
  | letBind x e _ =>
      intro Q _ s ⟨v, hv, hq⟩
      exact ⟨v, evalExpr_extends dep linked hExt s e v hv, hq⟩
  | letTmp idx e _ =>
      intro Q _ s ⟨v, hv, hq⟩
      exact ⟨v, evalExpr_extends dep linked hExt s e v hv, hq⟩
  | assignVar x e =>
      intro Q _ s ⟨v, hv, hq⟩
      exact ⟨v, evalExpr_extends dep linked hExt s e v hv, hq⟩
  | assignTmp idx e =>
      intro Q _ s ⟨v, hv, hq⟩
      exact ⟨v, evalExpr_extends dep linked hExt s e v hv, hq⟩
  | storeMem r idxE valE =>
      intro Q _ s ⟨idx, w, hIdx, hLt, hVal, hq⟩
      exact ⟨idx, w,
        evalExpr_extends dep linked hExt s idxE (.word idx) hIdx,
        hLt,
        evalExpr_extends dep linked hExt s valE (.word w) hVal,
        hq⟩
  | storeDeref ptrE valE =>
      intro Q _ s ⟨r, v, s', hPtr, hVal, hW, hq⟩
      exact ⟨r, v, s',
        evalExpr_extends dep linked hExt s ptrE (.ref r) hPtr,
        evalExpr_extends dep linked hExt s valE v hVal,
        hW, hq⟩
  | callStmt dest callee args =>
      intro Q _ s ⟨fnName, argVals, hCal, hArgs, hDisp⟩
      refine ⟨fnName, argVals,
        resolveCallee_extends dep linked hExt s callee fnName hCal,
        evalExprList_extends dep linked hExt s args argVals hArgs, ?_⟩
      cases hFn : dep.findFn fnName with
      | some fnDecl =>
          simp only [hFn] at hDisp
          simp only [hExt.findFn fnName fnDecl hFn]
          exact hDisp
      | none =>
          simp only [hFn] at hDisp
          cases hExtFn : dep.findExtFn fnName with
          | none => simp [hExtFn] at hDisp
          | some extDecl =>
              simp only [hExtFn] at hDisp
              rw [hExt.extNoShadow fnName extDecl hExtFn hFn, hExt.findExtFn fnName extDecl hExtFn]
              rcases hDisp with ⟨hLen, hPre, hCont⟩
              refine ⟨hLen, evalExtPre_extends dep linked hExt extDecl argVals s hPre, ?_⟩
              intro rv sRaw hSome hPostL
              have hEqPost := evalExtPost_closed_eq dep linked hExt hClosed fnName extDecl hExtFn
                argVals rv (mergeExtState s sRaw)
              rw [← hEqPost] at hPostL
              exact hCont rv sRaw hSome hPostL
  | must c =>
      intro Q _ s ⟨hc, hq⟩
      exact ⟨evalExpr_extends dep linked hExt s c (.bool true) hc, hq⟩
  | ite c tBr eBr ihT ihE =>
      intro Q R s ⟨b, hb, hBr⟩
      refine ⟨b, evalExpr_extends dep linked hExt s c (.bool b) hb, ?_⟩
      cases b
      · simp at hBr ⊢; exact ihE Q R s hBr
      · simp at hBr ⊢; exact ihT Q R s hBr
  | whileLoop c body ihB =>
      intro Q R s ⟨Inv, hInv0, hStep⟩
      refine ⟨Inv, hInv0, fun s1 hI1 => ?_⟩
      rcases hStep s1 hI1 with ⟨b, hb, hBr⟩
      refine ⟨b, evalExpr_extends dep linked hExt s1 c (.bool b) hb, ?_⟩
      cases b
      · simp at hBr ⊢; exact hBr
      · simp at hBr ⊢; exact ihB Inv R s1 hBr
  | ret optE =>
      intro _ R s h
      cases optE with
      | none => exact h
      | some e =>
          rcases h with ⟨v, hv, hr⟩
          exact ⟨v, evalExpr_extends dep linked hExt s e v hv, hr⟩

/-- Function verification lifting: an already-verified function from `dep` remains verified
    in any linked multi-module program extending `dep` — with zero re-proving of its body. -/
theorem fnVerified_extends (dep linked : ModuleIR) (specs : FnSpecEnv)
    (hExt : ModuleExtends dep linked) (hClosed : ExtPostsClosed dep)
    (fnName : String) (fnDecl : FnIR)
    (hFn : FnVerified dep specs fnName fnDecl) :
    FnVerified linked specs fnName fnDecl := by
  intro argVals sPre hLen hPre
  exact wpStmt_extends dep linked specs hExt hClosed fnDecl.body _ _ _ (hFn argVals sPre hLen hPre)

/-- Local verification obligation for an importing module `app`: ONLY `app`'s own local
    functions need to be verified against the linked environment `linked = dep.link app`. -/
def LocalFnsVerified (linked : ModuleIR) (specs : FnSpecEnv) (app : ModuleIR) : Prop :=
  ∀ (fnName : String) (fnDecl : FnIR),
    app.findFn fnName = some fnDecl → FnVerified linked specs fnName fnDecl

/-- COMPOSITIONAL MULTI-MODULE VERIFICATION THEOREM (`0` `sorry`):
    When `dep` is verified standalone (`ModuleVerified dep specs`) and `app` imports `dep`
    without shadowing `dep`'s `ext fn` contracts, verifying ONLY `app`'s local functions
    (`LocalFnsVerified (dep.link app) specs app`) suffices to establish full whole-program
    verification `ModuleVerified (dep.link app) specs`! -/
theorem compositional_module_verified
    (dep app : ModuleIR) (specs : FnSpecEnv)
    (hNoShadow : ∀ fn ∈ app.fns, dep.findExtFn fn.name = none)
    (hClosed : ExtPostsClosed dep)
    (hDep : ModuleVerified dep specs)
    (hAppLocal : LocalFnsVerified (dep.link app) specs app) :
    ModuleVerified (dep.link app) specs := by
  have hExt : ModuleExtends dep (dep.link app) := ModuleIR.link_extends dep app hNoShadow
  intro fnName fnDecl hFind
  simp only [ModuleIR.link, ModuleIR.findFn, List.find?_append] at hFind
  cases hFindDep : dep.fns.find? (fun d => d.name == fnName) with
  | some depFn =>
      rw [hFindDep] at hFind
      injection hFind with hEq
      subst hEq
      exact fnVerified_extends dep (dep.link app) specs hExt hClosed fnName depFn
        (hDep fnName depFn hFindDep)
  | none =>
      rw [hFindDep] at hFind
      simp only [Option.none_or] at hFind
      exact hAppLocal fnName fnDecl hFind

/-- Local external-ABI conformance for new `ext fn` declarations introduced by `app`. -/
def LocalExtConforms (linked app : ModuleIR) (ext : ExtOracle) : Prop :=
  ∀ (fnName : String) (extDecl : ExtFnDecl) (argVals : List Val) (s : State),
    app.findExtFn fnName = some extDecl →
    argVals.length = extDecl.params.length →
    evalExtPre linked extDecl argVals s = some true →
    ∃ retVal sRawPost,
      ext extDecl.name argVals s.scrubTemps = some (retVal, sRawPost) ∧
      retVal.isSome = extDecl.retType.isSome ∧
      evalExtPost linked extDecl argVals retVal (mergeExtState s sRawPost) = some true ∧
      ByteEffects extDecl argVals s (mergeExtState s sRawPost)

private theorem find_extFn_filter_miss (dep : ModuleIR) (fnName : String)
    (hMiss : dep.findExtFn fnName = none) :
    ∀ (xs : List ExtFnDecl),
      (xs.filter (fun d => (dep.findExtFn d.name).isNone)).find? (fun d => d.name == fnName) =
      xs.find? (fun d => d.name == fnName)
  | [] => rfl
  | hd :: tl => by
      by_cases hKeep : (dep.findExtFn hd.name).isNone = true
      · unfold List.filter
        rw [hKeep]
        dsimp only
        unfold List.find?
        cases hd.name == fnName
        · exact find_extFn_filter_miss dep fnName hMiss tl
        · rfl
      · have hKeepF : (dep.findExtFn hd.name).isNone = false := Bool.eq_false_iff.mpr hKeep
        unfold List.filter
        rw [hKeepF]
        dsimp only
        have hNe : (hd.name == fnName) = false := by
          apply Bool.eq_false_iff.mpr
          intro hEq
          have hS : hd.name = fnName := beq_iff_eq.mp hEq
          rw [hS, hMiss] at hKeepF
          contradiction
        conv => rhs; unfold List.find?
        rw [hNe]
        exact find_extFn_filter_miss dep fnName hMiss tl

/-- Compositional `ExtConforms` theorem across `ModuleIR.link`. -/
theorem extConforms_link
    (dep app : ModuleIR) (ext : ExtOracle)
    (hNoShadow : ∀ fn ∈ app.fns, dep.findExtFn fn.name = none)
    (hPreClosed : ExtPresClosed dep)
    (hPostClosed : ExtPostsClosed dep)
    (hExtDep : ExtConforms dep ext)
    (hExtApp : LocalExtConforms (dep.link app) app ext) :
    ExtConforms (dep.link app) ext := by
  have hExtM : ModuleExtends dep (dep.link app) := ModuleIR.link_extends dep app hNoShadow
  intro fnName extDecl argVals s hFind hLen hPreL
  change ((dep.link app).extFns).find? (fun d => d.name == fnName) = some extDecl at hFind
  dsimp only [ModuleIR.link] at hFind
  rw [List.find?_append] at hFind
  cases hDepE : dep.extFns.find? (fun d => d.name == fnName) with
  | some depDecl =>
      rw [hDepE] at hFind
      injection hFind with hEq
      subst hEq
      have hPreD : evalExtPre dep depDecl argVals s = some true := by
        have hC := hPreClosed fnName depDecl hDepE
        unfold evalExtPre at hPreL ⊢
        split at hPreL <;> rename_i hBuffers <;> simp only [hBuffers, ↓reduceIte] at *
        · contradiction
        cases hP : depDecl.preCond with
        | none => rfl
        | some preE =>
            rw [hP] at hC hPreL
            simp only at hPreL ⊢
            have hEq := evalExprAux_closed_eq dep (dep.link app) hExtM hC
              (dep.preds.length + 1) ((dep.link app).preds.length + 1)
              (Nat.le_refl _) (Nat.add_le_add_right hExtM.preds_le 1)
              (s.pushCallFrame (depDecl.params.map (·.name)) argVals)
            simpa [evalExpr, hEq] using hPreL
      rcases hExtDep fnName depDecl argVals s hDepE hLen hPreD with
        ⟨retVal, sRawPost, hCall, hIsSome, hPostD⟩
      have hEqPost := evalExtPost_closed_eq dep (dep.link app) hExtM hPostClosed fnName depDecl hDepE
        argVals retVal (mergeExtState s sRawPost)
      rw [hEqPost] at hPostD
      exact ⟨retVal, sRawPost, hCall, hIsSome, hPostD⟩
  | none =>
      rw [hDepE, Option.none_or] at hFind
      have hMiss : dep.findExtFn fnName = none := hDepE
      rw [find_extFn_filter_miss dep fnName hMiss app.extFns] at hFind
      exact hExtApp fnName extDecl argVals s hFind hLen hPreL

end Zensin
