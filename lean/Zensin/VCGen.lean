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
      evalExtPost mod extDecl argVals retVal (mergeExtState s sRawPost) = some true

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
                  evalExtPost mod extDecl argVals retVal (mergeExtState s sRawPost) = some true →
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

end Zensin
