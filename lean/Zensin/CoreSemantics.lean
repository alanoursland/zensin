/- Phase 0 Deterministic Operational Semantics for `Zs-0` in Lean 4.
   Every operation has a total, deterministic mathematical meaning:
   out-of-bounds memory indexing, division by zero, shift >= 64, and type mismatches
   produce explicit `.trap` outcomes, while failed `must(...)` gates produce `.mustFail`. -/

import Zensin.AST

namespace Zensin

/-- Machine execution state: local variable environment, word-addressed memory regions,
    and fixed capacity bounds `memCap` per memory region. -/
structure State where
  vars   : String → Option Val
  mem    : String → Word → Word
  memCap : String → Word

def State.setVar (s : State) (k : String) (v : Val) : State :=
  { s with vars := fun x => if x == k then some v else s.vars x }

def State.setMem (s : State) (r : String) (i : Word) (w : Word) : State :=
  { s with mem := fun reg idx => if reg == r && idx == i then w else s.mem reg idx }

@[simp] theorem State.setVar_memCap (s : State) (k : String) (v : Val) :
    (s.setVar k v).memCap = s.memCap := rfl

@[simp] theorem State.setMem_memCap (s : State) (r : String) (i w : Word) :
    (s.setMem r i w).memCap = s.memCap := rfl

/-- Total, short-circuit, left-to-right expression evaluator (`none` = hardware/UB trap). -/
def evalExpr (s : State) : Expr → Option Val
  | .wordLit w => some (.word w)
  | .boolLit b => some (.bool b)
  | .var x => s.vars x
  | .memLoad r idxE =>
      match evalExpr s idxE with
      | some (.word idx) =>
          if idx < s.memCap r then some (.word (s.mem r idx)) else none
      | _ => none
  | .unary op e =>
      match op, evalExpr s e with
      | .neg,    some (.word w) => some (.word (-w))
      | .bitNot, some (.word w) => some (.word (~~~w))
      | .logNot, some (.bool b) => some (.bool (!b))
      | _,       _              => none
  | .binary .logAnd lE rE =>
      match evalExpr s lE with
      | some (.bool false) => some (.bool false)
      | some (.bool true)  =>
          match evalExpr s rE with
          | some (.bool rb) => some (.bool rb)
          | _               => none
      | _ => none
  | .binary .logOr lE rE =>
      match evalExpr s lE with
      | some (.bool true)  => some (.bool true)
      | some (.bool false) =>
          match evalExpr s rE with
          | some (.bool rb) => some (.bool rb)
          | _               => none
      | _ => none
  | .binary op lE rE =>
      match evalExpr s lE, evalExpr s rE with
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
          | .shl    => if b < 64#64 then some (.word (a <<< b)) else none
          | .shr    => if b < 64#64 then some (.word (a >>> b)) else none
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

/-- Statement execution outcome distinguishing normal continuation, function return,
    `must` contract failure, UB trap, and loop fuel exhaustion. -/
inductive ExecOutcome where
  | next (s : State)
  | returned (val : Option Val) (s : State)
  | mustFail
  | trap
  | outOfFuel

/-- Fuel-bounded deterministic statement operational semantics. -/
def execStmt (fuel : Nat) (s : State) (st : Stmt) : ExecOutcome :=
  match st with
  | .skip => .next s
  | .seq s1 s2 =>
      match execStmt fuel s s1 with
      | .next sMid       => execStmt fuel sMid s2
      | .returned rv s'  => .returned rv s'
      | .mustFail        => .mustFail
      | .trap            => .trap
      | .outOfFuel       => .outOfFuel
  | .letBind x e =>
      match evalExpr s e with
      | some v => .next (s.setVar x v)
      | none   => .trap
  | .assignVar x e =>
      match evalExpr s e with
      | some v => .next (s.setVar x v)
      | none   => .trap
  | .storeMem r idxE valE =>
      match evalExpr s idxE with
      | some (.word idx) =>
          if idx < s.memCap r then
            match evalExpr s valE with
            | some (.word w) => .next (s.setMem r idx w)
            | _              => .trap
          else
            .trap
      | _ => .trap
  | .must c =>
      match evalExpr s c with
      | some (.bool true)  => .next s
      | some (.bool false) => .mustFail
      | _                  => .trap
  | .ite c tBr eBr =>
      match evalExpr s c with
      | some (.bool true)  => execStmt fuel s tBr
      | some (.bool false) => execStmt fuel s eBr
      | _                  => .trap
  | .whileLoop c body =>
      match fuel with
      | 0 => .outOfFuel
      | fuel' + 1 =>
          match evalExpr s c with
          | some (.bool false) => .next s
          | some (.bool true)  =>
              match execStmt fuel' s body with
              | .next sMid      => execStmt fuel' sMid (.whileLoop c body)
              | .returned rv s' => .returned rv s'
              | .mustFail       => .mustFail
              | .trap           => .trap
              | .outOfFuel      => .outOfFuel
          | _ => .trap
  | .ret none => .returned none s
  | .ret (some e) =>
      match evalExpr s e with
      | some v => .returned (some v) s
      | none   => .trap
termination_by (fuel, sizeOf st)

end Zensin
