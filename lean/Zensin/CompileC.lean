/- Verified Lowering Pass from `Zs-0` Core IR to Freestanding C11 Target Subset in Lean 4.
   Proves:
   1. `compileExpr_correct`: Target C11 expression semantics preserve `Zs-0` expression evaluation.
   2. `compileStmt_simulation`: Erasing `must(...)` gates (and lowering `must(false)` to
      `__builtin_unreachable()`) preserves exact operational state transitions across all
      non-failing `Zs-0` executions.
   3. `verified_c_compilation_sound`: Composing `vc_soundness` + `compileStmt_simulation`
      proves end-to-end that any `Zs-0` program satisfying `wpStmt` executes in compiled
      Freestanding C11 with ZERO Undefined Behavior (`.ub`) and satisfies its specification! -/

import Zensin.VCGen

namespace Zensin

/-- Deterministic Freestanding C11 Target Expression AST (`uint64_t` / `bool` subset). -/
inductive CExpr where
  | u64Lit (w : Word)
  | boolLit (b : Bool)
  | var (name : String)
  | arrayIdx (arr : String) (idx : CExpr)
  | neg64 (e : CExpr)       -- `(uint64_t)(0ULL - e)`
  | bitNot64 (e : CExpr)    -- `(uint64_t)(~e)`
  | logNot (e : CExpr)      -- `(!e)`
  | shlSafe64 (a sh : CExpr) -- `zs_shl64(a, sh)`
  | shrSafe64 (a sh : CExpr) -- `zs_shr64(a, sh)`
  | binOp (op : BinOp) (lhs rhs : CExpr)
  deriving DecidableEq, Repr

/-- Deterministic Freestanding C11 Target Statement AST.
    Notice there is NO `must` statement in C11: proven `must(...)` obligations erase to
    `cSkip` (0 instructions), and `must(false)` lowers to `cUnreachable`. -/
inductive CStmt where
  | cSkip
  | cSeq (c1 c2 : CStmt)
  | cDeclAssign (name : String) (rhs : CExpr)
  | cAssign (name : String) (rhs : CExpr)
  | cArrayStore (arr : String) (idx rhs : CExpr)
  | cIf (cond : CExpr) (thenBr elseBr : CStmt)
  | cWhile (cond : CExpr) (body : CStmt)
  | cReturn (val : Option CExpr)
  | cUnreachable
  deriving DecidableEq, Repr

/-- Target C11 expression evaluation (`none` = C Undefined Behavior!). -/
def evalCExpr (s : State) : CExpr → Option Val
  | .u64Lit w => some (.word w)
  | .boolLit b => some (.bool b)
  | .var x => s.vars x
  | .arrayIdx r idxE =>
      match evalCExpr s idxE with
      | some (.word idx) =>
          if idx < s.memCap r then some (.word (s.mem r idx)) else none
      | _ => none
  | .neg64 e =>
      match evalCExpr s e with
      | some (.word w) => some (.word (-w))
      | _ => none
  | .bitNot64 e =>
      match evalCExpr s e with
      | some (.word w) => some (.word (~~~w))
      | _ => none
  | .logNot e =>
      match evalCExpr s e with
      | some (.bool b) => some (.bool (!b))
      | _ => none
  | .shlSafe64 lE rE =>
      match evalCExpr s lE, evalCExpr s rE with
      | some (.word a), some (.word sh) =>
          some (.word (if sh < 64#64 then a <<< sh else 0#64))
      | _, _ => none
  | .shrSafe64 lE rE =>
      match evalCExpr s lE, evalCExpr s rE with
      | some (.word a), some (.word sh) =>
          some (.word (if sh < 64#64 then a >>> sh else 0#64))
      | _, _ => none
  | .binOp .logAnd lE rE =>
      match evalCExpr s lE with
      | some (.bool false) => some (.bool false)
      | some (.bool true)  =>
          match evalCExpr s rE with
          | some (.bool rb) => some (.bool rb)
          | _               => none
      | _ => none
  | .binOp .logOr lE rE =>
      match evalCExpr s lE with
      | some (.bool true)  => some (.bool true)
      | some (.bool false) =>
          match evalCExpr s rE with
          | some (.bool rb) => some (.bool rb)
          | _               => none
      | _ => none
  | .binOp op lE rE =>
      match evalCExpr s lE, evalCExpr s rE with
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

/-- Target C11 execution outcome (`.ub` models C Undefined Behavior, including reaching
    `__builtin_unreachable()`, out-of-bounds array access, or divide-by-zero). -/
inductive CExecOutcome where
  | next (s : State)
  | returned (val : Option Val) (s : State)
  | outOfFuel
  | ub

def execCStmt (fuel : Nat) (s : State) (cst : CStmt) : CExecOutcome :=
  match cst with
  | .cSkip => .next s
  | .cSeq c1 c2 =>
      match execCStmt fuel s c1 with
      | .next sMid      => execCStmt fuel sMid c2
      | .returned rv s' => .returned rv s'
      | .outOfFuel      => .outOfFuel
      | .ub             => .ub
  | .cDeclAssign x e =>
      match evalCExpr s e with
      | some v => .next (s.setVar x v)
      | none   => .ub
  | .cAssign x e =>
      match evalCExpr s e with
      | some v => .next (s.setVar x v)
      | none   => .ub
  | .cArrayStore r idxE valE =>
      match evalCExpr s idxE with
      | some (.word idx) =>
          if idx < s.memCap r then
            match evalCExpr s valE with
            | some (.word w) => .next (s.setMem r idx w)
            | _              => .ub
          else
            .ub
      | _ => .ub
  | .cIf c tBr eBr =>
      match evalCExpr s c with
      | some (.bool true)  => execCStmt fuel s tBr
      | some (.bool false) => execCStmt fuel s eBr
      | _                  => .ub
  | .cWhile c body =>
      match fuel with
      | 0 => .outOfFuel
      | fuel' + 1 =>
          match evalCExpr s c with
          | some (.bool false) => .next s
          | some (.bool true)  =>
              match execCStmt fuel' s body with
              | .next sMid      => execCStmt fuel' sMid (.cWhile c body)
              | .returned rv s' => .returned rv s'
              | .outOfFuel      => .outOfFuel
              | .ub             => .ub
          | _ => .ub
  | .cReturn none => .returned none s
  | .cReturn (some e) =>
      match evalCExpr s e with
      | some v => .returned (some v) s
      | none   => .ub
  | .cUnreachable => .ub
termination_by (fuel, sizeOf cst)

/-- Verified expression compiler from `Zs-0` `Expr` to Freestanding C11 `CExpr`. -/
def compileExpr : Expr → CExpr
  | .wordLit w => .u64Lit w
  | .boolLit b => .boolLit b
  | .var x => .var x
  | .memLoad r idx => .arrayIdx r (compileExpr idx)
  | .unary .neg e => .neg64 (compileExpr e)
  | .unary .bitNot e => .bitNot64 (compileExpr e)
  | .unary .logNot e => .logNot (compileExpr e)
  | .binary .shl l r => .shlSafe64 (compileExpr l) (compileExpr r)
  | .binary .shr l r => .shrSafe64 (compileExpr l) (compileExpr r)
  | .binary op l r => .binOp op (compileExpr l) (compileExpr r)

/-- Verified statement compiler from `Zs-0` `Stmt` to Freestanding C11 `CStmt`.
    Erases `must(...)` to `cSkip` (0 instructions) and `must(false)` to `cUnreachable`. -/
def compileStmt : Stmt → CStmt
  | .skip => .cSkip
  | .seq s1 s2 => .cSeq (compileStmt s1) (compileStmt s2)
  | .letBind x e => .cDeclAssign x (compileExpr e)
  | .assignVar x e => .cAssign x (compileExpr e)
  | .storeMem r idx rhs => .cArrayStore r (compileExpr idx) (compileExpr rhs)
  | .must (.boolLit false) => .cUnreachable
  | .must _ => .cSkip
  | .ite c tBr eBr => .cIf (compileExpr c) (compileStmt tBr) (compileStmt eBr)
  | .whileLoop c body => .cWhile (compileExpr c) (compileStmt body)
  | .ret none => .cReturn none
  | .ret (some e) => .cReturn (some (compileExpr e))

/-- Expression semantic preservation: every non-trapping `Zs-0` expression evaluates to
    the exact same value in compiled Freestanding C11. -/
theorem compileExpr_correct (s : State) (e : Expr) (v : Val) :
    evalExpr s e = some v → evalCExpr s (compileExpr e) = some v := by
  induction e generalizing v with
  | wordLit w =>
      intro h; simpa [evalExpr, compileExpr, evalCExpr] using h
  | boolLit b =>
      intro h; simpa [evalExpr, compileExpr, evalCExpr] using h
  | var x =>
      intro h; simpa [evalExpr, compileExpr, evalCExpr] using h
  | memLoad r idx ih =>
      intro h
      simp only [evalExpr] at h
      cases hIdx : evalExpr s idx with
      | none => simp [hIdx] at h
      | some iv =>
          cases iv with
          | bool _ => simp [hIdx] at h
          | word idxW =>
              simp [hIdx] at h
              rcases h with ⟨hLt, rfl⟩
              have hcIdx := ih (.word idxW) hIdx
              simp [compileExpr, evalCExpr, hcIdx, hLt]
  | unary op arg ih =>
      intro h
      cases op <;> simp only [evalExpr] at h <;>
        (cases hA : evalExpr s arg with
         | none => simp [hA] at h
         | some av =>
             cases av <;> simp [hA] at h <;>
             (have hcA := ih _ hA; simp [compileExpr, evalCExpr, hcA, h]))
  | binary op l r ihL ihR =>
      intro h
      cases op with
      | logAnd =>
          simp only [evalExpr] at h
          cases hL : evalExpr s l with
          | none => simp [hL] at h
          | some lv =>
              cases lv with
              | word _ => simp [hL] at h
              | bool lb =>
                  have hcL := ihL (.bool lb) hL
                  cases lb
                  · simp [hL] at h
                    subst h
                    simp [compileExpr, evalCExpr, hcL]
                  · simp only [hL] at h
                    cases hR : evalExpr s r with
                    | none => simp [hR] at h
                    | some rv =>
                        cases rv with
                        | word _ => simp [hR] at h
                        | bool rb =>
                            have hcR := ihR (.bool rb) hR
                            simp [hR] at h
                            subst h
                            simp [compileExpr, evalCExpr, hcL, hcR]
      | logOr =>
          simp only [evalExpr] at h
          cases hL : evalExpr s l with
          | none => simp [hL] at h
          | some lv =>
              cases lv with
              | word _ => simp [hL] at h
              | bool lb =>
                  have hcL := ihL (.bool lb) hL
                  cases lb
                  · simp only [hL] at h
                    cases hR : evalExpr s r with
                    | none => simp [hR] at h
                    | some rv =>
                        cases rv with
                        | word _ => simp [hR] at h
                        | bool rb =>
                            have hcR := ihR (.bool rb) hR
                            simp [hR] at h
                            subst h
                            simp [compileExpr, evalCExpr, hcL, hcR]
                  · simp [hL] at h
                    subst h
                    simp [compileExpr, evalCExpr, hcL]
      | shl =>
          simp only [evalExpr] at h
          cases hL : evalExpr s l <;> cases hR : evalExpr s r <;> simp [hL, hR] at h
          case some.some lv rv =>
            cases lv <;> cases rv <;> simp at h
            case word.word a b =>
              rcases h with ⟨hLt, rfl⟩
              have hcL := ihL (.word a) hL
              have hcR := ihR (.word b) hR
              simp [compileExpr, evalCExpr, hcL, hcR, hLt]
      | shr =>
          simp only [evalExpr] at h
          cases hL : evalExpr s l <;> cases hR : evalExpr s r <;> simp [hL, hR] at h
          case some.some lv rv =>
            cases lv <;> cases rv <;> simp at h
            case word.word a b =>
              rcases h with ⟨hLt, rfl⟩
              have hcL := ihL (.word a) hL
              have hcR := ihR (.word b) hR
              simp [compileExpr, evalCExpr, hcL, hcR, hLt]
      | add | sub | mul | div | mod | bitAnd | bitOr | bitXor | lt | le =>
          simp only [evalExpr] at h
          cases hL : evalExpr s l <;> cases hR : evalExpr s r <;> simp [hL, hR] at h
          case some.some lv rv =>
            cases lv <;> cases rv <;> simp at h
            case word.word a b =>
              have hcL := ihL (.word a) hL
              have hcR := ihR (.word b) hR
              simp [compileExpr, evalCExpr, hcL, hcR]
              exact h
      | eq | ne =>
          simp only [evalExpr] at h
          cases hL : evalExpr s l <;> cases hR : evalExpr s r <;> simp [hL, hR] at h
          case some.some lv rv =>
            cases lv <;> cases rv <;> simp at h
            · have hcL := ihL _ hL; have hcR := ihR _ hR
              simp [compileExpr, evalCExpr, hcL, hcR, h]
            · have hcL := ihL _ hL; have hcR := ihR _ hR
              simp [compileExpr, evalCExpr, hcL, hcR, h]

/-- Helper relation matching non-failing `Zs-0` outcomes to `CExecOutcome`. -/
def SimulatesOutcome (zOut : ExecOutcome) (cOut : CExecOutcome) : Prop :=
  match zOut with
  | .next s'        => cOut = .next s'
  | .returned rv s' => cOut = .returned rv s'
  | .outOfFuel      => cOut = .outOfFuel
  | .mustFail       => True
  | .trap           => True

/-- Helper lemma for `must` compilation simulation (covering both `must(false)` -> `cUnreachable`
    and general `must(c)` -> `cSkip`). -/
private theorem compileMust_sim (fuel : Nat) (s : State) (c : Expr) :
    SimulatesOutcome (execStmt fuel s (.must c)) (execCStmt fuel s (compileStmt (.must c))) := by
  by_cases hFalse : c = .boolLit false
  · subst hFalse
    simp [execStmt, evalExpr, SimulatesOutcome]
  · have hComp : compileStmt (.must c) = .cSkip := by
      cases c <;> simp [compileStmt] at hFalse ⊢
    rw [hComp, execCStmt, execStmt]
    cases evalExpr s c with
    | none => simp [SimulatesOutcome]
    | some v =>
        cases v with
        | word _ => simp [SimulatesOutcome]
        | bool b => cases b <;> simp [SimulatesOutcome]

/-- Forward Simulation Theorem (`Zs-0` -> Freestanding C11):
    Every `Zs-0` execution that does not `.mustFail` or `.trap` is simulated step-for-step
    by the `must`-erased Freestanding C11 output with identical final state and return value. -/
theorem compileStmt_simulation :
    ∀ (fuel : Nat) (st : Stmt) (s : State),
      SimulatesOutcome (execStmt fuel s st) (execCStmt fuel s (compileStmt st)) := by
  intro fuel
  induction fuel with
  | zero =>
      intro st
      induction st with
      | skip =>
          intro s; simp [execStmt, compileStmt, execCStmt, SimulatesOutcome]
      | seq s1 s2 ih1 ih2 =>
          intro s
          have h1 := ih1 s
          rw [execStmt, compileStmt, execCStmt]
          cases hZ1 : execStmt 0 s s1 <;> simp [hZ1, SimulatesOutcome] at h1 ⊢
          · rw [h1]; exact ih2 _
          · rw [h1]
          · rw [h1]
      | letBind x e =>
          intro s
          rw [execStmt, compileStmt, execCStmt]
          cases hE : evalExpr s e with
          | none => simp [SimulatesOutcome]
          | some v =>
              have hcE := compileExpr_correct s e v hE
              simp [hcE, SimulatesOutcome]
      | assignVar x e =>
          intro s
          rw [execStmt, compileStmt, execCStmt]
          cases hE : evalExpr s e with
          | none => simp [SimulatesOutcome]
          | some v =>
              have hcE := compileExpr_correct s e v hE
              simp [hcE, SimulatesOutcome]
      | storeMem r idxE valE =>
          intro s
          rw [execStmt, compileStmt, execCStmt]
          cases hI : evalExpr s idxE with
          | none => simp [SimulatesOutcome]
          | some iv =>
              cases iv with
              | bool _ => simp [SimulatesOutcome]
              | word idx =>
                  have hcI := compileExpr_correct s idxE (.word idx) hI
                  simp only [hcI]
                  by_cases hLt : idx < s.memCap r
                  · simp only [hLt, ↓reduceIte]
                    cases hV : evalExpr s valE with
                    | none => simp [SimulatesOutcome]
                    | some vv =>
                        cases vv with
                        | bool _ => simp [SimulatesOutcome]
                        | word w =>
                            have hcV := compileExpr_correct s valE (.word w) hV
                            simp [hcV, SimulatesOutcome]
                  · simp [hLt, SimulatesOutcome]
      | must c =>
          intro s; exact compileMust_sim 0 s c
      | ite c tBr eBr ihT ihE =>
          intro s
          rw [execStmt, compileStmt, execCStmt]
          cases hC : evalExpr s c with
          | none => simp [SimulatesOutcome]
          | some cv =>
              cases cv with
              | word _ => simp [SimulatesOutcome]
              | bool b =>
                  have hcC := compileExpr_correct s c (.bool b) hC
                  cases b <;> simp [hcC]
                  · exact ihE s
                  · exact ihT s
      | whileLoop c body _ihB =>
          intro s; simp [execStmt, compileStmt, execCStmt, SimulatesOutcome]
      | ret optE =>
          intro s
          cases optE with
          | none => simp [execStmt, compileStmt, execCStmt, SimulatesOutcome]
          | some e =>
              rw [execStmt, compileStmt, execCStmt]
              cases hE : evalExpr s e with
              | none => simp [SimulatesOutcome]
              | some v =>
                  have hcE := compileExpr_correct s e v hE
                  simp [hcE, SimulatesOutcome]
  | succ fuel' ihFuel =>
      intro st
      induction st with
      | skip =>
          intro s; simp [execStmt, compileStmt, execCStmt, SimulatesOutcome]
      | seq s1 s2 ih1 ih2 =>
          intro s
          have h1 := ih1 s
          rw [execStmt, compileStmt, execCStmt]
          cases hZ1 : execStmt (fuel' + 1) s s1 <;> simp [hZ1, SimulatesOutcome] at h1 ⊢
          · rw [h1]; exact ih2 _
          · rw [h1]
          · rw [h1]
      | letBind x e =>
          intro s
          rw [execStmt, compileStmt, execCStmt]
          cases hE : evalExpr s e with
          | none => simp [SimulatesOutcome]
          | some v =>
              have hcE := compileExpr_correct s e v hE
              simp [hcE, SimulatesOutcome]
      | assignVar x e =>
          intro s
          rw [execStmt, compileStmt, execCStmt]
          cases hE : evalExpr s e with
          | none => simp [SimulatesOutcome]
          | some v =>
              have hcE := compileExpr_correct s e v hE
              simp [hcE, SimulatesOutcome]
      | storeMem r idxE valE =>
          intro s
          rw [execStmt, compileStmt, execCStmt]
          cases hI : evalExpr s idxE with
          | none => simp [SimulatesOutcome]
          | some iv =>
              cases iv with
              | bool _ => simp [SimulatesOutcome]
              | word idx =>
                  have hcI := compileExpr_correct s idxE (.word idx) hI
                  simp only [hcI]
                  by_cases hLt : idx < s.memCap r
                  · simp only [hLt, ↓reduceIte]
                    cases hV : evalExpr s valE with
                    | none => simp [SimulatesOutcome]
                    | some vv =>
                        cases vv with
                        | bool _ => simp [SimulatesOutcome]
                        | word w =>
                            have hcV := compileExpr_correct s valE (.word w) hV
                            simp [hcV, SimulatesOutcome]
                  · simp [hLt, SimulatesOutcome]
      | must c =>
          intro s; exact compileMust_sim (fuel' + 1) s c
      | ite c tBr eBr ihT ihE =>
          intro s
          rw [execStmt, compileStmt, execCStmt]
          cases hC : evalExpr s c with
          | none => simp [SimulatesOutcome]
          | some cv =>
              cases cv with
              | word _ => simp [SimulatesOutcome]
              | bool b =>
                  have hcC := compileExpr_correct s c (.bool b) hC
                  cases b <;> simp [hcC]
                  · exact ihE s
                  · exact ihT s
      | whileLoop c body _ihB =>
          intro s
          rw [execStmt, compileStmt, execCStmt]
          cases hC : evalExpr s c with
          | none => simp [SimulatesOutcome]
          | some cv =>
              cases cv with
              | word _ => simp [SimulatesOutcome]
              | bool b =>
                  have hcC := compileExpr_correct s c (.bool b) hC
                  cases b
                  · simp [hcC, SimulatesOutcome]
                  · simp only [hcC]
                    have hBody := ihFuel body s
                    cases hZB : execStmt fuel' s body <;> simp [hZB, SimulatesOutcome] at hBody ⊢
                    · rw [hBody]
                      exact ihFuel (.whileLoop c body) _
                    · rw [hBody]
                    · rw [hBody]
      | ret optE =>
          intro s
          cases optE with
          | none => simp [execStmt, compileStmt, execCStmt, SimulatesOutcome]
          | some e =>
              rw [execStmt, compileStmt, execCStmt]
              cases hE : evalExpr s e with
              | none => simp [SimulatesOutcome]
              | some v =>
                  have hcE := compileExpr_correct s e v hE
                  simp [hcE, SimulatesOutcome]

/-- Target C11 outcome safety predicate: `.ub` is impossible and specifications `Q`/`R` hold! -/
def SafeCOutcome (cOut : CExecOutcome) (Q : State → Prop) (R : Option Val → State → Prop) : Prop :=
  match cOut with
  | .next s'        => Q s'
  | .returned rv s' => R rv s'
  | .outOfFuel      => True
  | .ub             => False

/-- END-TO-END PROVING COMPILER THEOREM (`Zs-0` VC -> `must`-Erased Freestanding C11):
    For any `Zs-0` statement `st` whose Verification Condition `wpStmt st Q R s` holds,
    executing the `must`-erased compiled Freestanding C11 code `compileStmt st`:
    1. NEVER triggers C Undefined Behavior (`.ub` is mathematically unreachable).
    2. Satisfies postcondition `Q` on normal completion and `R` on return! -/
theorem verified_c_compilation_sound
    (fuel : Nat) (st : Stmt) (s : State) (Q : State → Prop) (R : Option Val → State → Prop)
    (hWP : wpStmt st Q R s) :
    SafeCOutcome (execCStmt fuel s (compileStmt st)) Q R := by
  have hSafeZ := vc_soundness fuel st s Q R hWP
  have hSim := compileStmt_simulation fuel st s
  cases hZ : execStmt fuel s st <;> simp [hZ, SafeOutcome] at hSafeZ <;> simp [hZ, SimulatesOutcome] at hSim
  · rw [hSim]; simp [SafeCOutcome, hSafeZ]
  · rw [hSim]; simp [SafeCOutcome, hSafeZ]
  · rw [hSim]; simp [SafeCOutcome]

/- =========================================================================
   Direct Freestanding C11 Source Renderer Inside Lean 4
   ========================================================================= -/

def renderBinOp : BinOp → String
  | .add => "+" | .sub => "-" | .mul => "*" | .div => "/" | .mod => "%"
  | .bitAnd => "&" | .bitOr => "|" | .bitXor => "^"
  | .shl => "<<" | .shr => ">>"
  | .eq => "==" | .ne => "!=" | .lt => "<" | .le => "<="
  | .logAnd => "&&" | .logOr => "||"

def renderCExpr : CExpr → String
  | .u64Lit w => s!"{w.toNat}ULL"
  | .boolLit true => "true"
  | .boolLit false => "false"
  | .var x => x
  | .arrayIdx arr idx => s!"{arr}[{renderCExpr idx}]"
  | .neg64 e => s!"((uint64_t)(0ULL - {renderCExpr e}))"
  | .bitNot64 e => s!"((uint64_t)(~{renderCExpr e}))"
  | .logNot e => s!"(!{renderCExpr e})"
  | .shlSafe64 a sh => s!"zs_shl64({renderCExpr a}, {renderCExpr sh})"
  | .shrSafe64 a sh => s!"zs_shr64({renderCExpr a}, {renderCExpr sh})"
  | .binOp op l r => s!"({renderCExpr l} {renderBinOp op} {renderCExpr r})"

def renderCStmt (indent : String) : CStmt → String
  | .cSkip => ""
  | .cSeq c1 c2 =>
      let s1 := renderCStmt indent c1
      let s2 := renderCStmt indent c2
      if s1.isEmpty then s2 else if s2.isEmpty then s1 else s!"{s1}\n{s2}"
  | .cDeclAssign x rhs => s!"{indent}uint64_t {x} = {renderCExpr rhs};"
  | .cAssign x rhs => s!"{indent}{x} = {renderCExpr rhs};"
  | .cArrayStore arr idx rhs => s!"{indent}{arr}[{renderCExpr idx}] = {renderCExpr rhs};"
  | .cIf cond tBr eBr =>
      let ts := renderCStmt (indent ++ "    ") tBr
      let es := renderCStmt (indent ++ "    ") eBr
      if es.isEmpty then
        s!"{indent}if ({renderCExpr cond}) \{\n{ts}\n{indent}}"
      else
        s!"{indent}if ({renderCExpr cond}) \{\n{ts}\n{indent}} else \{\n{es}\n{indent}}"
  | .cWhile cond body =>
      let bs := renderCStmt (indent ++ "    ") body
      s!"{indent}while ({renderCExpr cond}) \{\n{bs}\n{indent}}"
  | .cReturn none => s!"{indent}return;"
  | .cReturn (some e) => s!"{indent}return {renderCExpr e};"
  | .cUnreachable => s!"{indent}__builtin_unreachable();"

def emitVerifiedC11 (fn : FnIR) : String :=
  let params := String.intercalate ", " (fn.params.map (fun p => s!"uint64_t {p}"))
  let pStr := if params.isEmpty then "void" else params
  let cBody := renderCStmt "    " (compileStmt fn.body)
  s!"uint64_t {fn.name}({pStr}) \{\n{cBody}\n}\n"

end Zensin
