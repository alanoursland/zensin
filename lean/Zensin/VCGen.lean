/- Weakest-Precondition Verification Condition Generator (`wpStmt`) and Machine-Checked
   Soundness Theorem (`vc_soundness`) for `Zs-0` in Lean 4.

   Proves that whenever `wpStmt st Q R s` holds:
   1. `execStmt fuel s st` NEVER triggers `.mustFail` (all `must` obligations hold).
   2. `execStmt fuel s st` NEVER triggers `.trap` (100% UB-free execution).
   3. Normal completion `.next s'` satisfies `Q s'` and `.returned rv s'` satisfies `R rv s'`. -/

import Zensin.CoreSemantics

namespace Zensin

/-- Weakest-precondition VC generator for `Zs-0` statements.
    `Q` is the fallthrough postcondition; `R` is the function-return postcondition. -/
def wpStmt (st : Stmt) (Q : State → Prop) (R : Option Val → State → Prop) (s : State) : Prop :=
  match st with
  | .skip => Q s
  | .seq s1 s2 => wpStmt s1 (fun sMid => wpStmt s2 Q R sMid) R s
  | .letBind x e => ∃ v, evalExpr s e = some v ∧ Q (s.setVar x v)
  | .assignVar x e => ∃ v, evalExpr s e = some v ∧ Q (s.setVar x v)
  | .storeMem r idxE valE =>
      ∃ idx w,
        evalExpr s idxE = some (.word idx) ∧
        (idx < s.memCap r) = true ∧
        evalExpr s valE = some (.word w) ∧
        Q (s.setMem r idx w)
  | .must c => evalExpr s c = some (.bool true) ∧ Q s
  | .ite c tBr eBr =>
      ∃ b, evalExpr s c = some (.bool b) ∧
        (if b = true then wpStmt tBr Q R s else wpStmt eBr Q R s)
  | .whileLoop c body =>
      ∃ (Inv : State → Prop),
        Inv s ∧
        (∀ s1, Inv s1 →
          ∃ b, evalExpr s1 c = some (.bool b) ∧
            (if b = true then wpStmt body Inv R s1 else Q s1))
  | .ret none => R none s
  | .ret (some e) => ∃ v, evalExpr s e = some v ∧ R (some v) s

/-- Predicate characterizing safe, contract-abiding execution outcomes. -/
def SafeOutcome (out : ExecOutcome) (Q : State → Prop) (R : Option Val → State → Prop) : Prop :=
  match out with
  | .next s'        => Q s'
  | .returned rv s' => R rv s'
  | .outOfFuel      => True
  | .mustFail       => False
  | .trap           => False

/-- Core VC Soundness Theorem: `wpStmt` guarantees zero `.mustFail` and zero `.trap`
    across all execution fuels and control-flow paths. -/
theorem vc_soundness :
    ∀ (fuel : Nat) (st : Stmt) (s : State) (Q : State → Prop) (R : Option Val → State → Prop),
      wpStmt st Q R s →
      SafeOutcome (execStmt fuel s st) Q R := by
  intro fuel
  induction fuel with
  | zero =>
      intro st
      induction st with
      | skip =>
          intro s Q R h
          simp [execStmt, wpStmt, SafeOutcome] at *
          exact h
      | seq s1 s2 ih1 ih2 =>
          intro s Q R h
          simp only [wpStmt] at h
          have h1 := ih1 s (fun sMid => wpStmt s2 Q R sMid) R h
          rw [execStmt]
          cases hOut : execStmt 0 s s1 <;> simp [hOut, SafeOutcome] at h1 ⊢
          · exact ih2 _ Q R h1
          · exact h1
      | letBind x e =>
          intro s Q R h
          rcases h with ⟨v, hv, hq⟩
          simp [execStmt, hv, SafeOutcome, hq]
      | assignVar x e =>
          intro s Q R h
          rcases h with ⟨v, hv, hq⟩
          simp [execStmt, hv, SafeOutcome, hq]
      | storeMem r idxE valE =>
          intro s Q R h
          rcases h with ⟨idx, w, hIdx, hLt, hVal, hq⟩
          simp [execStmt, hIdx, hLt, hVal, SafeOutcome, hq]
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
      | seq s1 s2 ih1 ih2 =>
          intro s Q R h
          simp only [wpStmt] at h
          have h1 := ih1 s (fun sMid => wpStmt s2 Q R sMid) R h
          rw [execStmt]
          cases hOut : execStmt (fuel' + 1) s s1 <;> simp [hOut, SafeOutcome] at h1 ⊢
          · exact ih2 _ Q R h1
          · exact h1
      | letBind x e =>
          intro s Q R h
          rcases h with ⟨v, hv, hq⟩
          simp [execStmt, hv, SafeOutcome, hq]
      | assignVar x e =>
          intro s Q R h
          rcases h with ⟨v, hv, hq⟩
          simp [execStmt, hv, SafeOutcome, hq]
      | storeMem r idxE valE =>
          intro s Q R h
          rcases h with ⟨idx, w, hIdx, hLt, hVal, hq⟩
          simp [execStmt, hIdx, hLt, hVal, SafeOutcome, hq]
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
            cases hOut : execStmt fuel' s body <;> simp [hOut, SafeOutcome] at hBody ⊢
            · have hNextLoop : wpStmt (.whileLoop c body) Q R _ := ⟨Inv, hBody, hStep⟩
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
