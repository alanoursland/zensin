/- Mechanized Core & Surface IR AST for Zensin (`Zs-0`) in Lean 4.
   Covers the complete multi-function `Zs-0` language:
   - Physical types (`u64`, `bool`, typed `#` pointers, and `#fn` function references)
   - First-class `MemRef` lenses (`#local` stack-frame slots and `#region[idx]` array cells)
   - Module declarations (`const`, `mem`, `pred`, `ext fn`, `fn`)
   - ANF-sequenced Core `Stmt` (`callStmt`, `storeDeref`, `must`, `ite`, `whileLoop`, `ret`)
   - Surface expressions (`SurfaceExpr` / `SurfaceStmt`) with arbitrary nested calls and
     deterministic CompCert-style left-to-right ANF lowering (`anfExpr` / `anfStmt`). -/

namespace Zensin

abbrev Word := BitVec 64

/-- Physical C11 / machine representation types in `Zs-0` (refinement predicates
    erase to their underlying physical machine representation). -/
inductive PhysType where
  | u64
  | u8       -- storage only, promoted to Word on load
  | constU8  -- read-only external byte pointer target
  | bool
  | ptr   (target : PhysType)
  | fnPtr (params : List PhysType) (ret : Option PhysType)
  deriving BEq, Repr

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

/-- First-class memory / stack-frame location lens (`#x` and `#region[idx]`).
    `frameLocal frameId varName` identifies local `varName` in active stack frame `frameId`
    so passing `#x` across function calls never aliases a callee's own local named `x`.
    `memCell region idx` identifies element `idx` of global `mem region[size]`. -/
inductive MemRef where
  | frameLocal (frameId : Nat) (varName : String)
  | memCell    (region : String) (idx : Word)
  deriving DecidableEq, Repr

/-- Runtime values in `Zs-0`: 64-bit words, booleans, data `MemRef` pointers,
    and first-class `#fn` function references. -/
inductive Val where
  | word  (w : Word)
  | bool  (b : Bool)
  | ref   (r : MemRef)
  | fnRef (fnName : String)
  deriving DecidableEq, Repr

/-- Pure (side-effect-free) `Zs-0` expressions in ANF Core IR.
    Includes `const` references, `mem[idx]` loads, `#x` / `#mem[idx]` / `#fn` reference
    constructors, `@ptr` dereferences, and pure user-defined `pred` calls. -/
inductive Expr where
  | wordLit  (w : Word)
  | boolLit  (b : Bool)
  | var      (name : String)
  | tmp      (idx : Nat)
  | constVar (name : String)
  | memLoad  (region : String) (idx : Expr)
  | refVar   (name : String)
  | refMem   (region : String) (idx : Expr)
  | fnRef    (fnName : String)
  | deref    (ptr : Expr)
  | unary    (op : UnaryOp) (arg : Expr)
  | binary   (op : BinOp) (lhs rhs : Expr)
  | predCall (name : String) (args : List Expr)
  deriving Repr

/-- Call target in ANF Core IR: direct `foo(args)` or indirect `(@fp)(args)`. -/
inductive Callee where
  | direct   (fnName : String)
  | indirect (ptr : Expr)
  deriving Repr

/-- Destination binding for an ANF `callStmt`. -/
inductive CallDest where
  | none
  | letVar    (name : String) (ty : PhysType := .u64)
  | assignVar (name : String)
  | letTmp    (idx : Nat) (ty : PhysType := .u64)
  deriving BEq, Repr

/-- Bind formal parameter names to runtime argument values left-to-right. -/
def bindParamList {α : Type} : List String → List α → String → Option α
  | [], _, _ => none
  | _, [], _ => none
  | p :: ps, v :: vs, x => if x == p then some v else bindParamList ps vs x

/-- Structured ANF Core statement AST using CompCert-style `skip` + `seq` composition. -/
inductive Stmt where
  | skip
  | srcLine    (line : Nat)
  | seq        (s1 s2 : Stmt)
  | letBind    (name : String) (init : Expr) (ty : PhysType := .u64)
  | letTmp     (idx : Nat) (init : Expr) (ty : PhysType := .u64)
  | assignVar  (name : String) (rhs : Expr)
  | assignTmp  (idx : Nat) (rhs : Expr)
  | storeMem   (region : String) (idx : Expr) (rhs : Expr)
  | storeDeref (ptr : Expr) (rhs : Expr)
  | callStmt   (dest : CallDest) (callee : Callee) (args : List Expr)
  | must       (cond : Expr)
  | ite        (cond : Expr) (thenBr elseBr : Stmt)
  | whileLoop  (cond : Expr) (body : Stmt)
  | ret        (val : Option Expr)
  deriving Repr

def Stmt.ofList : List Stmt → Stmt
  | [] => .skip
  | s :: ss => .seq s (Stmt.ofList ss)

/- =========================================================================
   Multi-Function `Zs-0` Module Declarations (`ModuleIR`)
   ========================================================================= -/

structure ParamIR where
  name : String
  ty   : PhysType := .u64
  deriving BEq, Repr

structure ConstDecl where
  name       : String
  ty         : PhysType := .u64
  value      : Expr
  line       : Nat := 0
  sourceFile : Option String := none
  deriving Repr

structure MemDecl where
  name       : String
  size       : Word
  elemType   : PhysType := .u64
  line       : Nat := 0
  sourceFile : Option String := none
  deriving BEq, Repr

structure PredDecl where
  name   : String
  params : List ParamIR
  body   : Expr
  deriving Repr

/-- Positions in the ordinary external argument list. No hidden ABI arguments. -/
structure ByteBufferContract where
  pointer  : Nat
  count    : Nat
  writable : Bool
  deriving Repr

/-- External hardware / ABI boundary declaration (`ext fn`).
    `preCond` is proven by callers and erased in C11; `postCond` is guaranteed by the
    external ABI (`ExtConforms`) and erased in C11. -/
structure ExtFnDecl where
  name     : String
  params   : List ParamIR
  retName  : Option String := none
  retType  : Option PhysType := some .u64
  preCond  : Option Expr := none
  postCond : Option Expr := none
  buffers  : List ByteBufferContract := []
  deriving Repr

structure FnIR where
  name       : String
  params     : List ParamIR
  retName    : Option String := none
  retType    : Option PhysType := some .u64
  body       : Stmt
  line       : Nat := 0
  sourceFile : Option String := none
  deriving Repr

structure ModuleIR where
  consts : List ConstDecl := []
  mems   : List MemDecl := []
  preds  : List PredDecl := []
  extFns : List ExtFnDecl := []
  fns    : List FnIR := []
  deriving Repr

def ModuleIR.empty : ModuleIR := {}

def ModuleIR.findConst (mod : ModuleIR) (name : String) : Option ConstDecl :=
  mod.consts.find? (fun d => d.name == name)

def ModuleIR.findMem (mod : ModuleIR) (name : String) : Option MemDecl :=
  mod.mems.find? (fun d => d.name == name)

def ModuleIR.findPred (mod : ModuleIR) (name : String) : Option PredDecl :=
  mod.preds.find? (fun d => d.name == name)

def ModuleIR.findExtFn (mod : ModuleIR) (name : String) : Option ExtFnDecl :=
  mod.extFns.find? (fun d => d.name == name)

def ModuleIR.findFn (mod : ModuleIR) (name : String) : Option FnIR :=
  mod.fns.find? (fun d => d.name == name)

/-- Links an imported dependency `dep` with an importing module `app` in topological order:
    - Preserves all declarations of `dep` first.
    - Deduplicates shared `const`, `pred`, and `ext fn` declarations by name (coalescing
      diamond imports and shared pure contract definitions).
    - Appends `app`'s disjoint `mem` regions and local `fn` implementations. -/
def ModuleIR.link (dep app : ModuleIR) : ModuleIR :=
  { consts := dep.consts ++ app.consts.filter (fun d => (dep.findConst d.name).isNone)
    mems   := dep.mems ++ app.mems
    preds  := dep.preds ++ app.preds.filter (fun d => (dep.findPred d.name).isNone)
    extFns := dep.extFns ++ app.extFns.filter (fun d => (dep.findExtFn d.name).isNone)
    fns    := dep.fns ++ app.fns }

/-- Links a topologically ordered list of modules `[M_1, ..., M_n]` left-to-right. -/
def ModuleIR.linkAll (mods : List ModuleIR) : ModuleIR :=
  mods.foldl ModuleIR.link ModuleIR.empty

/- =========================================================================
   Surface `Zs-0` AST With Nested Stateful Calls & Left-to-Right ANF Lowerer
   ========================================================================= -/

mutual
/-- Surface expressions permitting arbitrary nested stateful `fn` / `ext fn` / `(@fp)` calls. -/
inductive SurfaceExpr where
  | wordLit  (w : Word)
  | boolLit  (b : Bool)
  | var      (name : String) (ty : PhysType := .u64)
  | constVar (name : String) (ty : PhysType := .u64)
  | memLoad  (region : String) (idx : SurfaceExpr) (elemTy : PhysType := .u64)
  | refVar   (name : String) (targetTy : PhysType := .u64)
  | refMem   (region : String) (idx : SurfaceExpr) (elemTy : PhysType := .u64)
  | fnRef    (fnName : String) (params : List PhysType := []) (ret : Option PhysType := some .u64)
  | deref    (ptr : SurfaceExpr) (valTy : PhysType := .u64)
  | unary    (op : UnaryOp) (arg : SurfaceExpr)
  | binary   (op : BinOp) (lhs rhs : SurfaceExpr)
  | predCall (name : String) (args : List SurfaceExpr)
  | call     (retTy : PhysType) (callee : SurfaceCallee) (args : List SurfaceExpr)

inductive SurfaceCallee where
  | direct   (fnName : String)
  | indirect (ptr : SurfaceExpr) (ptrTy : PhysType)
end

/-- Surface statements before ANF call hoisting. -/
inductive SurfaceStmt where
  | skip
  | srcLine    (line : Nat)
  | seq        (s1 s2 : SurfaceStmt)
  | letBind    (name : String) (init : SurfaceExpr) (ty : PhysType := .u64)
  | assignVar  (name : String) (rhs : SurfaceExpr)
  | storeMem   (region : String) (idx : SurfaceExpr) (rhs : SurfaceExpr)
  | storeDeref (ptr : SurfaceExpr) (ptrTy : PhysType) (rhs : SurfaceExpr)
  | exprCall   (retTy : Option PhysType) (callee : SurfaceCallee) (args : List SurfaceExpr)
  | must       (cond : SurfaceExpr)
  | ite        (cond : SurfaceExpr) (thenBr elseBr : SurfaceStmt)
  | whileLoop  (cond : SurfaceExpr) (body : SurfaceStmt)
  | ret        (val : Option SurfaceExpr)

/-- Infers the physical machine representation of a `SurfaceExpr` for typed ANF temporaries. -/
def SurfaceExpr.physType : SurfaceExpr → PhysType
  | .wordLit _ => .u64
  | .boolLit _ => .bool
  | .var _ ty => ty
  | .constVar _ ty => ty
  | .memLoad _ _ elemTy => elemTy
  | .refVar _ targetTy => .ptr targetTy
  | .refMem _ _ elemTy => .ptr elemTy
  | .fnRef _ params ret => .fnPtr params ret
  | .deref _ valTy => valTy
  | .unary .logNot _ => .bool
  | .unary _ _ => .u64
  | .binary .eq _ _ | .binary .ne _ _ | .binary .lt _ _ | .binary .le _ _
  | .binary .logAnd _ _ | .binary .logOr _ _ => .bool
  | .binary _ _ _ => .u64
  | .predCall _ _ => .bool
  | .call retTy _ _ => retTy

mutual
/-- CompCert-style ANF expression sequencer: hoists every nested call into sequenced
    temporary bindings (`letTmp` / `CallDest.letTmp`) and snapshots left operands into
    temporaries BEFORE evaluating right operands so left-to-right evaluation order is
    preserved even when later subexpressions mutate locals via `#x` or `mem`. -/
def anfExpr (ctr : Nat) : SurfaceExpr → Stmt × Expr × Nat
  | .wordLit w => (.skip, .wordLit w, ctr)
  | .boolLit b => (.skip, .boolLit b, ctr)
  | .var x _ => (.skip, .var x, ctr)
  | .constVar c _ => (.skip, .constVar c, ctr)
  | .memLoad r idx _ =>
      let res := anfExpr ctr idx
      let tVal := res.2.2
      (.seq res.1 (.letTmp tVal (.memLoad r res.2.1) .u64), .tmp tVal, tVal + 1)
  | .refVar x _ => (.skip, .refVar x, ctr)
  | .refMem r idx elemTy =>
      let res := anfExpr ctr idx
      let tPtr := res.2.2
      (.seq res.1 (.letTmp tPtr (.refMem r res.2.1) (.ptr elemTy)), .tmp tPtr, tPtr + 1)
  | .fnRef f _ _ => (.skip, .fnRef f, ctr)
  | .deref ptr valTy =>
      let res := anfExpr ctr ptr
      let tVal := res.2.2
      (.seq res.1 (.letTmp tVal (.deref res.2.1) valTy), .tmp tVal, tVal + 1)
  | .unary op arg =>
      let resTy := if op == .logNot then PhysType.bool else PhysType.u64
      let res := anfExpr ctr arg
      let tRes := res.2.2
      (.seq res.1 (.letTmp tRes (.unary op res.2.1) resTy), .tmp tRes, tRes + 1)
  | .binary .logAnd lhs rhs =>
      let resL := anfExpr ctr lhs
      let tRes := resL.2.2
      let resR := anfExpr (tRes + 1) rhs
      let shortCircuit :=
        Stmt.ite (.tmp tRes) (.seq resR.1 (.assignTmp tRes resR.2.1)) .skip
      (.seq resL.1 (.seq (.letTmp tRes resL.2.1 .bool) shortCircuit), .tmp tRes, resR.2.2)
  | .binary .logOr lhs rhs =>
      let resL := anfExpr ctr lhs
      let tRes := resL.2.2
      let resR := anfExpr (tRes + 1) rhs
      let shortCircuit :=
        Stmt.ite (.tmp tRes) .skip (.seq resR.1 (.assignTmp tRes resR.2.1))
      (.seq resL.1 (.seq (.letTmp tRes resL.2.1 .bool) shortCircuit), .tmp tRes, resR.2.2)
  | .binary op lhs rhs =>
      let lTy := lhs.physType
      let resTy := (SurfaceExpr.binary op lhs rhs).physType
      let resL := anfExpr ctr lhs
      let tL := resL.2.2
      let resR := anfExpr (tL + 1) rhs
      let tRes := resR.2.2
      let seqSt :=
        Stmt.seq resL.1
          (.seq (.letTmp tL resL.2.1 lTy)
            (.seq resR.1 (.letTmp tRes (.binary op (.tmp tL) resR.2.1) resTy)))
      (seqSt, .tmp tRes, tRes + 1)
  | .predCall pName args =>
      let resA := anfExprList ctr args
      let tRes := resA.2.2
      (.seq resA.1 (.letTmp tRes (.predCall pName resA.2.1) .bool), .tmp tRes, tRes + 1)
  | .call retTy callee args =>
      let resC := anfCallee ctr callee
      let resA := anfExprList resC.2.2 args
      let tRet := resA.2.2
      let callSt := Stmt.callStmt (.letTmp tRet retTy) resC.2.1 resA.2.1
      (.seq resC.1 (.seq resA.1 callSt), .tmp tRet, tRet + 1)
termination_by se => sizeOf se

def anfCallee (ctr : Nat) : SurfaceCallee → Stmt × Callee × Nat
  | .direct fnName => (.skip, .direct fnName, ctr)
  | .indirect ptr ptrTy =>
      let res := anfExpr ctr ptr
      let tPtr := res.2.2
      (.seq res.1 (.letTmp tPtr res.2.1 ptrTy), .indirect (.tmp tPtr), tPtr + 1)
termination_by sc => sizeOf sc

/-- Sequences a list of argument expressions strictly left-to-right, snapshotting each
    evaluated argument value into a fresh temporary BEFORE running the next argument. -/
def anfExprList (ctr : Nat) : List SurfaceExpr → Stmt × List Expr × Nat
  | [] => (.skip, [], ctr)
  | a :: as =>
      let aTy := a.physType
      let resA := anfExpr ctr a
      let tA := resA.2.2
      let resRest := anfExprList (tA + 1) as
      (.seq resA.1 (.seq (.letTmp tA resA.2.1 aTy) resRest.1), .tmp tA :: resRest.2.1, resRest.2.2)
termination_by as => sizeOf as
end

/-- Lowers a `SurfaceStmt` (with arbitrary nested calls in conditions, loop headers,
    array indices, pointer targets, and expressions) into an ANF Core `Stmt`. -/
def anfStmt (ctr : Nat) : SurfaceStmt → Stmt × Nat
  | .skip => (.skip, ctr)
  | .srcLine line => (.srcLine line, ctr)
  | .seq s1 s2 =>
      let (c1, ctr1) := anfStmt ctr s1
      let (c2, ctr2) := anfStmt ctr1 s2
      (.seq c1 c2, ctr2)
  | .letBind x init ty =>
      let (stI, eI, ctr1) := anfExpr ctr init
      (.seq stI (.letBind x eI ty), ctr1)
  | .assignVar x rhs =>
      let (stR, eR, ctr1) := anfExpr ctr rhs
      (.seq stR (.assignVar x eR), ctr1)
  | .storeMem r idx rhs =>
      let (stI, eI, ctr1) := anfExpr ctr idx
      let tIdx := ctr1
      let (stR, eR, ctr2) := anfExpr (ctr1 + 1) rhs
      (.seq stI (.seq (.letTmp tIdx eI .u64) (.seq stR (.storeMem r (.tmp tIdx) eR))), ctr2)
  | .storeDeref ptr ptrTy rhs =>
      let (stP, eP, ctr1) := anfExpr ctr ptr
      let tPtr := ctr1
      let (stR, eR, ctr2) := anfExpr (ctr1 + 1) rhs
      (.seq stP (.seq (.letTmp tPtr eP ptrTy) (.seq stR (.storeDeref (.tmp tPtr) eR))), ctr2)
  | .exprCall _retTy callee args =>
      let (stCal, cCal, ctr1) := anfCallee ctr callee
      let (stArgs, eArgs, ctr2) := anfExprList ctr1 args
      (.seq stCal (.seq stArgs (.callStmt .none cCal eArgs)), ctr2)
  | .must cond =>
      let (stC, eC, ctr1) := anfExpr ctr cond
      (.seq stC (.must eC), ctr1)
  | .ite cond tBr eBr =>
      let (stC, eC, ctr1) := anfExpr ctr cond
      let (cT, ctr2) := anfStmt ctr1 tBr
      let (cE, ctr3) := anfStmt ctr2 eBr
      (.seq stC (.ite eC cT cE), ctr3)
  | .whileLoop cond body =>
      let (stC0, eC0, ctr1) := anfExpr ctr cond
      let tCond := ctr1
      let (cBody, ctr2) := anfStmt (ctr1 + 1) body
      let (stCN, eCN, ctr3) := anfExpr ctr2 cond
      let loopBody := Stmt.seq cBody (.seq stCN (.assignTmp tCond eCN))
      (.seq stC0 (.seq (.letTmp tCond eC0 .bool) (.whileLoop (.tmp tCond) loopBody)), ctr3)
  | .ret none => (.ret none, ctr)
  | .ret (some e) =>
      let (stE, eE, ctr1) := anfExpr ctr e
      (.seq stE (.ret (some eE)), ctr1)

def SurfaceStmt.ofList : List SurfaceStmt → SurfaceStmt
  | [] => .skip
  | s :: ss => .seq s (SurfaceStmt.ofList ss)

mutual
def SurfaceExpr.hasCall : SurfaceExpr → Bool
  | .wordLit _ | .boolLit _ | .var _ _ | .constVar _ _ | .refVar _ _ | .fnRef _ _ _ => false
  | .memLoad _ idx _ | .refMem _ idx _ | .deref idx _ | .unary _ idx => idx.hasCall
  | .binary _ l r => l.hasCall || r.hasCall
  | .predCall _ args => SurfaceExpr.listHasCall args
  | .call _ _ _ => true
termination_by se => sizeOf se

def SurfaceExpr.listHasCall : List SurfaceExpr → Bool
  | [] => false
  | a :: as => a.hasCall || SurfaceExpr.listHasCall as
termination_by as => sizeOf as
end

def SurfaceCallee.hasCall : SurfaceCallee → Bool
  | .direct _ => false
  | .indirect ptr _ => ptr.hasCall

mutual
/-- Fast path lowering for call-free `SurfaceExpr` trees (zero redundant ANF temporaries). -/
def lowerPureSurfaceExpr : SurfaceExpr → Expr
  | .wordLit w => .wordLit w
  | .boolLit b => .boolLit b
  | .var x _ => .var x
  | .constVar c _ => .constVar c
  | .memLoad r idx _ => .memLoad r (lowerPureSurfaceExpr idx)
  | .refVar x _ => .refVar x
  | .refMem r idx _ => .refMem r (lowerPureSurfaceExpr idx)
  | .fnRef f _ _ => .fnRef f
  | .deref ptr _ => .deref (lowerPureSurfaceExpr ptr)
  | .unary op arg => .unary op (lowerPureSurfaceExpr arg)
  | .binary op l r => .binary op (lowerPureSurfaceExpr l) (lowerPureSurfaceExpr r)
  | .predCall pName args => .predCall pName (lowerPureSurfaceExprList args)
  | .call _ _ _ => .wordLit 0#64
termination_by se => sizeOf se

def lowerPureSurfaceExprList : List SurfaceExpr → List Expr
  | [] => []
  | a :: as => lowerPureSurfaceExpr a :: lowerPureSurfaceExprList as
termination_by as => sizeOf as
end

def lowerPureSurfaceCallee : SurfaceCallee → Callee
  | .direct f => .direct f
  | .indirect ptr _ => .indirect (lowerPureSurfaceExpr ptr)

def anfExprOpt (ctr : Nat) (se : SurfaceExpr) : Stmt × Expr × Nat :=
  if se.hasCall then anfExpr ctr se else (.skip, lowerPureSurfaceExpr se, ctr)

/-- Lowers `SurfaceStmt` into `Stmt`, keeping call-free expressions flat and direct while
    routing any expression containing stateful calls through `anfExpr` left-to-right hoisting. -/
def anfStmtOpt (ctr : Nat) : SurfaceStmt → Stmt × Nat
  | .skip => (.skip, ctr)
  | .srcLine line => (.srcLine line, ctr)
  | .seq s1 s2 =>
      let (c1, ctr1) := anfStmtOpt ctr s1
      let (c2, ctr2) := anfStmtOpt ctr1 s2
      (.seq c1 c2, ctr2)
  | .letBind x (.call _ callee args) ty =>
      if !callee.hasCall && !SurfaceExpr.listHasCall args then
        (.callStmt (.letVar x ty) (lowerPureSurfaceCallee callee) (lowerPureSurfaceExprList args), ctr)
      else
        let (stI, eI, ctr1) := anfExpr ctr (.call ty callee args)
        (.seq stI (.letBind x eI ty), ctr1)
  | .letBind x init ty =>
      let (stI, eI, ctr1) := anfExprOpt ctr init
      (.seq stI (.letBind x eI ty), ctr1)
  | .assignVar x (.call _ callee args) =>
      if !callee.hasCall && !SurfaceExpr.listHasCall args then
        (.callStmt (.assignVar x) (lowerPureSurfaceCallee callee) (lowerPureSurfaceExprList args), ctr)
      else
        let (stR, eR, ctr1) := anfExpr ctr (.call .u64 callee args)
        (.seq stR (.assignVar x eR), ctr1)
  | .assignVar x rhs =>
      let (stR, eR, ctr1) := anfExprOpt ctr rhs
      (.seq stR (.assignVar x eR), ctr1)
  | .storeMem r idx rhs =>
      if !idx.hasCall && !rhs.hasCall then
        (.storeMem r (lowerPureSurfaceExpr idx) (lowerPureSurfaceExpr rhs), ctr)
      else
        anfStmt ctr (.storeMem r idx rhs)
  | .storeDeref ptr ptrTy rhs =>
      if !ptr.hasCall && !rhs.hasCall then
        (.storeDeref (lowerPureSurfaceExpr ptr) (lowerPureSurfaceExpr rhs), ctr)
      else
        anfStmt ctr (.storeDeref ptr ptrTy rhs)
  | .exprCall _ callee args =>
      if !callee.hasCall && !SurfaceExpr.listHasCall args then
        (.callStmt .none (lowerPureSurfaceCallee callee) (lowerPureSurfaceExprList args), ctr)
      else
        anfStmt ctr (.exprCall none callee args)
  | .must cond =>
      let (stC, eC, ctr1) := anfExprOpt ctr cond
      (.seq stC (.must eC), ctr1)
  | .ite cond tBr eBr =>
      let (stC, eC, ctr1) := anfExprOpt ctr cond
      let (cT, ctr2) := anfStmtOpt ctr1 tBr
      let (cE, ctr3) := anfStmtOpt ctr2 eBr
      (.seq stC (.ite eC cT cE), ctr3)
  | .whileLoop cond body =>
      if !cond.hasCall then
        let (cBody, ctr1) := anfStmtOpt ctr body
        (.whileLoop (lowerPureSurfaceExpr cond) cBody, ctr1)
      else
        let (stC0, eC0, ctr1) := anfExpr ctr cond
        let tCond := ctr1
        let (cBody, ctr2) := anfStmtOpt (ctr1 + 1) body
        let (stCN, eCN, ctr3) := anfExpr ctr2 cond
        let loopBody := Stmt.seq cBody (.seq stCN (.assignTmp tCond eCN))
        (.seq stC0 (.seq (.letTmp tCond eC0 .bool) (.whileLoop (.tmp tCond) loopBody)), ctr3)
  | .ret none => (.ret none, ctr)
  | .ret (some e) =>
      let (stE, eE, ctr1) := anfExprOpt ctr e
      (.seq stE (.ret (some eE)), ctr1)

end Zensin
