/- Phase 0 Core IR AST for Zensin (`Zs-0`) formalized in Lean 4.
   "There is only Zs": minimal deterministic 64-bit word, boolean, memory-region,
   structured control-flow, and `must(...)` proof-gate AST. -/

namespace Zensin

abbrev Word := BitVec 64

inductive UnaryOp where
  | neg     -- `-x` (modular 2^64 negation)
  | bitNot  -- `~x`
  | logNot  -- `!b`
  deriving DecidableEq, Repr

inductive BinOp where
  | add | sub | mul | div | mod
  | bitAnd | bitOr | bitXor | shl | shr
  | eq | ne | lt | le
  | logAnd | logOr
  deriving DecidableEq, Repr

inductive Val where
  | word (w : Word)
  | bool (b : Bool)
  deriving DecidableEq, Repr

inductive Expr where
  | wordLit (w : Word)
  | boolLit (b : Bool)
  | var (name : String)
  | memLoad (region : String) (idx : Expr)
  | unary (op : UnaryOp) (arg : Expr)
  | binary (op : BinOp) (lhs rhs : Expr)
  deriving DecidableEq, Repr

/-- Structured statement AST using CompCert-style `skip` + `seq` composition so
    `DecidableEq` and single-type structural induction work cleanly in Lean 4. -/
inductive Stmt where
  | skip
  | seq (s1 s2 : Stmt)
  | letBind (name : String) (init : Expr)
  | assignVar (name : String) (rhs : Expr)
  | storeMem (region : String) (idx : Expr) (rhs : Expr)
  | must (cond : Expr)
  | ite (cond : Expr) (thenBr elseBr : Stmt)
  | whileLoop (cond : Expr) (body : Stmt)
  | ret (val : Option Expr)
  deriving DecidableEq, Repr

def Stmt.ofList : List Stmt → Stmt
  | [] => .skip
  | s :: ss => .seq s (Stmt.ofList ss)

structure FnIR where
  name   : String
  params : List String
  body   : Stmt
  deriving DecidableEq, Repr

end Zensin
