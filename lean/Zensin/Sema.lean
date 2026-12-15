/- Static Semantic Analyzer, Definite-Assignment Checker, Contract & Proof-Obligation
   Extractor, and Verified `Zensin.ModuleIR` Lowerer for `Zs-0` in Lean 4.

   Retires Python `sema.py` from the compilation TCB: Lean 4 itself typechecks `.zs`
   modules, extracts every proof obligation, and lowers verified modules directly to
   `Zensin.ModuleIR` for Freestanding C11 code generation via `Zensin.CompileC`. -/

import Zensin.AST
import Zensin.Parser

namespace Zensin.Frontend

/- =========================================================================
   Ordered Association-List Utilities (Preserving Exact Declaration Order)
   ========================================================================= -/

abbrev AssocList (α : Type) := List (String × α)

def assocFind? {α : Type} (xs : AssocList α) (k : String) : Option α :=
  (xs.find? (fun ( k', _ ) => k' == k)).map (·.2)

def assocContains {α : Type} (xs : AssocList α) (k : String) : Bool :=
  xs.any (fun (k', _) => k' == k)

def assocSet {α : Type} (xs : AssocList α) (k : String) (v : α) : AssocList α :=
  if assocContains xs k then
    xs.map (fun (k', v') => if k' == k then (k, v) else (k', v'))
  else
    xs ++ [(k, v)]

def assocKeys {α : Type} (xs : AssocList α) : List String :=
  xs.map (·.1)

def strSetAdd (xs : List String) (k : String) : List String :=
  if xs.contains k then xs else xs ++ [k]

def strSetUnion (xs ys : List String) : List String :=
  ys.foldl strSetAdd xs

def strSetInter (xs ys : List String) : List String :=
  xs.filter (fun x => ys.contains x)

def strSetSubset (xs ys : List String) : Bool :=
  xs.all (fun x => ys.contains x)

def strSetDisjoint (xs ys : List String) : Bool :=
  !(xs.any (fun x => ys.contains x))

/- =========================================================================
   Canonical Physical Types & Semantic Structures
   ========================================================================= -/

def u64ZsType : ZsTypeExpr := .named "u64" [] {}
def boolZsType : ZsTypeExpr := .named "bool" [] {}
def typeRefZsType : ZsTypeExpr := .refTy (.named "Type" [] {}) {}
def voidZsType : ZsTypeExpr := .named "void" [] {}

structure ZsProofObligation where
  id              : String
  fnName          : String
  kind            : String
  condition       : ZsExpr
  pathAssumptions : List ZsExpr
  description     : String
  span            : ZsSpan
  deriving Inhabited

structure ZsPredInfo where
  name   : String
  params : List ZsParam
  body   : ZsExpr
  span   : ZsSpan
  deriving Inhabited

structure ZsMemInfo where
  name       : String
  size       : Nat
  elemType   : ZsTypeExpr
  fields     : List ZsParam := []  -- nonempty for a fixed record view; size counts rows
  span       : ZsSpan
  sourceFile : Option String := none
  deriving Inhabited

def ZsMemInfo.capacity (m : ZsMemInfo) : Nat :=
  m.size * max 1 m.fields.length

def ZsMemInfo.isByte (m : ZsMemInfo) : Bool :=
  m.elemType == .named "u8" [] {}

def ZsMemInfo.field? (m : ZsMemInfo) (name : Option String) : Option ZsParam :=
  m.fields.find? (fun f => some f.name == name)

structure ZsConstInfo where
  name       : String
  ty         : ZsTypeExpr
  value      : ZsExpr
  span       : ZsSpan
  sourceFile : Option String := none
  deriving Inhabited

structure ZsFnContract where
  name             : String
  isExt            : Bool
  isImported       : Bool := false
  params           : List ZsParam
  paramPhysTypes   : List ZsTypeExpr
  retName          : Option String
  retPhysType      : Option ZsTypeExpr
  preconditions    : List ZsExpr := []
  postconditions   : List ZsExpr := []
  obligations      : List ZsProofObligation := []
  localPhysTypes   : AssocList ZsTypeExpr := []
  referencedLocals : List String := []
  indirectCalls    : List ZsExpr := []
  readsMem         : List String := []
  writesMem        : List String := []
  span             : ZsSpan := {}
  sourceFile       : Option String := none
  deriving Inhabited

structure ImportedZsModule where
  moduleName  : String
  stem        : String
  sourceLabel : Option String := none
  decls       : List ZsTopDecl := []
  consts      : AssocList ZsConstInfo := []
  mems        : AssocList ZsMemInfo := []
  preds       : AssocList ZsPredInfo := []
  fnContracts : AssocList ZsFnContract := []
  deriving Inhabited

structure CheckedZsProgram where
  program         : ZsProgram
  localProgram    : ZsProgram := {}
  consts          : AssocList ZsConstInfo
  mems            : AssocList ZsMemInfo
  layouts         : AssocList (List ZsParam) := []
  preds           : AssocList ZsPredInfo
  fnContracts     : AssocList ZsFnContract
  importedModules : List ImportedZsModule := []
  sourceLabel     : Option String := none
  deriving Inhabited

/- =========================================================================
   Free Identifiers, Substitution & Mutation Analysis
   ========================================================================= -/

/-- Shared physical projection for IR, executable Lean and proof obligations.
    The checker verifies the logical row before any modular multiplication. -/
def slotIndex (checked : CheckedZsProgram) (region : String) (row : ZsExpr)
    (field : Option String) : ZsExpr :=
  match assocFind? checked.mems region, field with
  | some m, some f =>
      let offset := m.fields.findIdx (·.name == f)
      let base := ZsExpr.binary "*" row (.intLit m.fields.length "" {}) row.span
      if offset == 0 then base else .binary "+" base (.intLit offset "" {}) row.span
  | _, _ => row

partial def freeIdents (expr : ZsExpr) : List String :=
  match expr with
  | .intLit _ _ _ | .boolLit _ _ => []
  | .ident name _ => [name]
  | .unary _ op _ => freeIdents op
  | .binary _ l r _ => strSetUnion (freeIdents l) (freeIdents r)
  | .index b i _ _ => strSetUnion (freeIdents b) (freeIdents i)
  | .call callee args _ =>
      let cIds :=
        match callee with
        | .ident _ _ => []
        | _ => freeIdents callee
      args.foldl (fun acc a => strSetUnion acc (freeIdents a)) cIds

partial def substZsExpr (expr : ZsExpr) (mapping : AssocList ZsExpr) : ZsExpr :=
  match expr with
  | .intLit _ _ _ | .boolLit _ _ => expr
  | .ident name _ => (assocFind? mapping name).getD expr
  | .unary op operand sp => .unary op (substZsExpr operand mapping) sp
  | .binary op l r sp => .binary op (substZsExpr l mapping) (substZsExpr r mapping) sp
  | .index b i sp f => .index (substZsExpr b mapping) (substZsExpr i mapping) sp f
  | .call callee args sp =>
      let newCallee :=
        match callee with
        | .ident _ _ => callee
        | _ => substZsExpr callee mapping
      .call newCallee (args.map (fun a => substZsExpr a mapping)) sp

partial def mutatedVarsInStmts (stmts : List ZsStmt) (isImpure : ZsExpr → Bool) :
    List String × Bool :=
  stmts.foldl
    (fun (mutated, indWrite) st =>
      match st with
      | .letStmt _ _ init _ =>
          let w := match init with | some e => isImpure e | none => false
          (mutated, indWrite || w)
      | .assignStmt target value _ =>
          let wExpr := isImpure value || isImpure target
          match target with
          | .ident name _ => (strSetAdd mutated name, indWrite || wExpr)
          | _ => (mutated, true)
      | .mustStmt e _ _ _ =>
          (mutated, indWrite || isImpure e)
      | .ifStmt cond tB eB _ =>
          let (m1, w1) := mutatedVarsInStmts tB isImpure
          let (m2, w2) := mutatedVarsInStmts eB isImpure
          (strSetUnion mutated (strSetUnion m1 m2), indWrite || isImpure cond || w1 || w2)
      | .whileStmt cond _ body _ =>
          let (m1, w1) := mutatedVarsInStmts body isImpure
          (strSetUnion mutated m1, indWrite || isImpure cond || w1)
      | .returnStmt val _ =>
          let w := match val with | some e => isImpure e | none => false
          (mutated, indWrite || w)
      | .exprStmt e _ =>
          (mutated, indWrite || isImpure e))
    ([], false)

/- =========================================================================
   Semantic Analyzer State & Core Type / Contract Checking
   ========================================================================= -/

private structure SemaState where
  consts     : AssocList ZsConstInfo := []
  mems       : AssocList ZsMemInfo := []
  layouts    : AssocList (List ZsParam) := []
  preds      : AssocList ZsPredInfo := []
  fns        : AssocList ZsTopDecl := []
  contracts  : AssocList ZsFnContract := []
  impureFns  : List String := []
  curObCount : Nat := 0

private abbrev SemaM := StateT SemaState (Except String)

private def semaFail {α : Type} (sp : ZsSpan) (msg : String) : SemaM α :=
  throw s!"Semantic error at {sp}: {msg}"

private partial def resolvePhysType (tOpt : Option ZsTypeExpr) (sp : ZsSpan)
    (allowPreds : Bool := true) : SemaM ZsTypeExpr := do
  match tOpt with
  | none => return u64ZsType
  | some (.named name args _) =>
      if name == "u64" || name == "Word" then
        if !args.isEmpty then
          semaFail sp s!"Primitive type '{name}' takes no arguments"
        return u64ZsType
      if name == "bool" then
        if !args.isEmpty then
          semaFail sp "Primitive type 'bool' takes no arguments"
        return boolZsType
      if name == "Type" then
        return .named "Type" [] {}
      let st ← get
      if allowPreds then
        if let some pred := assocFind? st.preds name then
          let expectedExtra := pred.params.length - 1
          if args.length != expectedExtra then
            semaFail sp s!"Predicate '{name}' expects {expectedExtra} extra argument(s) in annotation, got {args.length}"
          let firstParamAnn := match pred.params.head? with | some p => p.typeAnn | none => none
          return (← resolvePhysType firstParamAnn sp false)
      semaFail sp s!"Unknown type or predicate '{name}'"
  | some (.refTy target _) =>
      let inner ← resolvePhysType (some target) sp false
      return .refTy inner {}
  | some (.fnTy ps ret _) =>
      let mut pPhys : List ZsTypeExpr := []
      for pt in ps do
        pPhys := pPhys ++ [← resolvePhysType (some pt) sp false]
      let rPhys ←
        match ret with
        | none => pure none
        | some rt => some <$> resolvePhysType (some rt) sp false
      return .fnTy pPhys rPhys {}

private def annotationPredicateExpr (st : SemaState) (subject : ZsExpr)
    (tOpt : Option ZsTypeExpr) : Option ZsExpr :=
  match tOpt with
  | some (.named name args sp) =>
      if assocContains st.preds name then
        some (.call (.ident name sp) (subject :: args) sp)
      else
        none
  | _ => none

/-- Checked buffer types carry the zero-based position of their length parameter.
    This also makes imported signatures independent of parameter spelling. -/
def byteView? : ZsTypeExpr → Option (Bool × Nat)
  | .named "bytes" [.intLit i _ _] _ => some (false, i)
  | .named "mut_bytes" [.intLit i _ _] _ => some (true, i)
  | _ => none

private partial def isPureValueExpr (st : SemaState) : ZsExpr → Bool
  | .intLit _ _ _ | .boolLit _ _ | .ident _ _ => true
  | .unary op operand _ =>
      if op == "-" || op == "~" || op == "!" || op == "@" then
        isPureValueExpr st operand
      else
        false
  | .binary _ l r _ => isPureValueExpr st l && isPureValueExpr st r
  | .index base idx _ _ =>
      match base with
      | .ident _ _ => isPureValueExpr st idx
      | _ => false
  | .call (.ident cname _) args _ =>
      if assocContains st.preds cname then
        args.all (isPureValueExpr st)
      else if assocContains st.contracts cname && !st.impureFns.contains cname then
        args.all (isPureValueExpr st)
      else
        false
  | .call _ _ _ => false

-- Re-evaluating a load after writable I/O can change the meaning of a postcondition.
-- A scalar let binding captures the old value when the caller needs that fact.
private partial def independentOfMemory : ZsExpr → Bool
  | .intLit .. | .boolLit .. | .ident .. => true
  | .unary op x _ => op != "@" && op != "#" && independentOfMemory x
  | .binary _ x y _ => independentOfMemory x && independentOfMemory y
  | _ => false

private def stableCallArgs (st : SemaState) (fc : ZsFnContract) (args : List ZsExpr)
    (post : Option ZsExpr := none) : Bool :=
  -- A loaded flag, for example, cannot invalidate an unrelated result bound.
  let reused := if fc.paramPhysTypes.any (fun pt => (byteView? pt).any (·.1))
    then (post.map freeIdents).getD [] else []
  (List.zip fc.params (List.zip fc.paramPhysTypes args)).all fun (p, pt, arg) =>
    match byteView? pt, arg with
    | some _, .unary "#" (.index _ idx _ _) _ => isPureValueExpr st idx
    | _, _ => isPureValueExpr st arg && (!reused.contains p.name || independentOfMemory arg)

private def refVarsInEnv (env : AssocList ZsTypeExpr) : List String :=
  env.foldl (fun acc (vn, vt) =>
    match vt with
    | .refTy _ _ => strSetAdd acc vn
    | _ => acc) []

private def invalidateMutableAssumptions (st : SemaState) (assumptions : List ZsExpr)
    (env : AssocList ZsTypeExpr) (contract : ZsFnContract) : List ZsExpr :=
  let refVars := refVarsInEnv env
  let invalid := strSetUnion (strSetUnion contract.referencedLocals (assocKeys st.mems)) refVars
  assumptions.filter (fun a => strSetDisjoint (freeIdents a) invalid)

private def addObligation (fnName kind : String) (cond : ZsExpr) (desc : String)
    (sp : ZsSpan) (assumptions : List ZsExpr) (c : ZsFnContract) : SemaM ZsFnContract := do
  if cond == .boolLit true {} then
    return c
  let st ← get
  let oid := s!"{fnName}_ob_{st.curObCount}"
  modify fun s => { s with curObCount := s.curObCount + 1 }
  let ob : ZsProofObligation :=
    { id := oid
      fnName
      kind
      condition := cond
      pathAssumptions := assumptions
      description := desc
      span := sp }
  return { c with obligations := c.obligations ++ [ob] }

mutual
private partial def inferExprType
    (expr : ZsExpr)
    (env : AssocList ZsTypeExpr)
    (assigned : List String)
    (optContract : Option ZsFnContract)
    (pathAssumptions : List ZsExpr := [])
    (emitObs : Bool := false)
    (allowVoid : Bool := false) : SemaM (ZsTypeExpr × Option ZsFnContract) := do
  let st ← get
  match expr with
  | .intLit _ _ _ => return (u64ZsType, optContract)
  | .boolLit _ _ => return (boolZsType, optContract)
  | .ident name sp =>
      if assocContains st.fns name then
        semaFail sp s!"Function '{name}' cannot be copied or passed by value; use '#{name}' to take a function reference or '{name}(...)' to call it"
      if assocContains st.preds name then
        semaFail sp s!"Predicate '{name}' cannot be used as a bare value; use '#{name}' for a predicate reference or '{name}(...)' to evaluate it"
      if assocContains st.mems name then
        semaFail sp s!"Memory region '{name}' cannot be copied by value; index '{name}[i]' or take '#{name}[i]'"
      match assocFind? env name with
      | none => semaFail sp s!"Undeclared identifier '{name}'"
      | some vt =>
          if !assigned.contains name then
            semaFail sp s!"Variable '{name}' may be read before definite assignment on some control-flow path"
          return (vt, optContract)

  | .unary op operand sp =>
      if op == "#" then
        checkHashOf operand sp env assigned optContract pathAssumptions emitObs
      else if op == "@" then
        match operand with
        | .call (.ident cname _) _ _ =>
            if let some (.refTy (.fnTy _ _ _) _) := assocFind? env cname then
              semaFail sp s!"'@{cname}(...)' parses as '@({cname}(...))'; write '(@{cname})(...)' to invoke function reference '{cname}'"
        | _ => pure ()
        let (opT, c1) ← inferExprType operand env assigned optContract pathAssumptions emitObs false
        match opT with
        | .refTy target _ =>
            match target with
            | .fnTy _ _ _ =>
                semaFail sp "Dereferenced function '@fn_ref' cannot be copied by value; call it directly as '(@fn_ref)(...)'"
            | _ => return (target, c1)
        | _ =>
            semaFail sp s!"Cannot apply '@' to non-hash expression of type '{formatZsType opT}'"
      else if op == "-" || op == "~" then
        let (opT, c1) ← inferExprType operand env assigned optContract pathAssumptions emitObs false
        if opT != u64ZsType then
          semaFail sp s!"Operator '{op}' requires 'u64', got '{formatZsType opT}'"
        return (u64ZsType, c1)
      else if op == "!" then
        let (opT, c1) ← inferExprType operand env assigned optContract pathAssumptions emitObs false
        if opT != boolZsType then
          semaFail sp s!"Operator '!' requires 'bool', got '{formatZsType opT}'"
        return (boolZsType, c1)
      else
        semaFail sp s!"Unsupported unary operator '{op}'"

  | .binary op left right sp =>
      let (lt, c1) ← inferExprType left env assigned optContract pathAssumptions emitObs false
      let stNow ← get
      let baseAfterLeft :=
        match c1 with
        | some cVal =>
            if !isPureValueExpr stNow left then
              invalidateMutableAssumptions stNow pathAssumptions env cVal
            else pathAssumptions
        | none => pathAssumptions
      let rightAssumptions :=
        if isPureValueExpr stNow left then
          if op == "&&" && lt == boolZsType then
            baseAfterLeft ++ [left]
          else if op == "||" && lt == boolZsType then
            baseAfterLeft ++ [.unary "!" left sp]
          else baseAfterLeft
        else baseAfterLeft
      let (rt, c2) ← inferExprType right env assigned c1 rightAssumptions emitObs false
      let stNow2 ← get
      let postBoth :=
        match c2 with
        | some cVal =>
            if !isPureValueExpr stNow2 right then
              invalidateMutableAssumptions stNow2 rightAssumptions env cVal
            else rightAssumptions
        | none => rightAssumptions
      if op == "&&" || op == "||" then
        if lt != boolZsType || rt != boolZsType then
          semaFail sp s!"Logical operator '{op}' requires 'bool' operands, got '{formatZsType lt}' and '{formatZsType rt}'"
        return (boolZsType, c2)
      if op == "==" || op == "!=" then
        if lt != rt then
          semaFail sp s!"Cannot compare '{formatZsType lt}' and '{formatZsType rt}' with '{op}'"
        return (boolZsType, c2)
      if op == "<" || op == "<=" || op == ">" || op == ">=" then
        if lt != u64ZsType || rt != u64ZsType then
          semaFail sp s!"Comparison '{op}' requires 'u64' operands, got '{formatZsType lt}' and '{formatZsType rt}'"
        return (boolZsType, c2)
      if lt != u64ZsType || rt != u64ZsType then
        semaFail sp s!"Operator '{op}' requires 'u64' operands, got '{formatZsType lt}' and '{formatZsType rt}'"
      let mut cOut := c2
      if emitObs then
        if let some cVal := cOut then
          if op == "/" || op == "%" then
            let cond := ZsExpr.binary "!=" right (.intLit 0 "" {}) sp
            let cNext ← addObligation cVal.name "UB_DIV" cond
              s!"Divisor nonzero in '{formatZsExpr expr}'" sp postBoth cVal
            cOut := some cNext
          else if op == "<<" || op == ">>" then
            let cond := ZsExpr.binary "<" right (.intLit 64 "" {}) sp
            let cNext ← addObligation cVal.name "UB_SHIFT" cond
              s!"Shift amount < 64 in '{formatZsExpr expr}'" sp postBoth cVal
            cOut := some cNext
      return (u64ZsType, cOut)

  | .index base idx sp field =>
      let memDecl ←
        match base with
        | .ident mName _ =>
            match assocFind? st.mems mName with
            | some m => pure m
            | none => semaFail sp s!"Indexing '[...]' requires a declared 'mem' array, got '{formatZsExpr base}'"
        | _ => semaFail sp s!"Indexing '[...]' requires a declared 'mem' array, got '{formatZsExpr base}'"
      if !memDecl.fields.isEmpty && field.isNone then
        semaFail sp s!"Record '{memDecl.name}[...]' requires a field projection"
      if let some f := field then
        if (memDecl.field? field).isNone then
          semaFail sp s!"Unknown field '{f}' on '{memDecl.name}'"
      let c0 := optContract.map (fun c => { c with readsMem := strSetAdd c.readsMem memDecl.name })
      let (idxT, c1) ← inferExprType idx env assigned c0 pathAssumptions emitObs false
      if idxT != u64ZsType then
        semaFail sp s!"Array index must be 'u64', got '{formatZsType idxT}'"
      let mut cOut := c1
      if emitObs then
        if let some cVal := cOut then
          let cond := ZsExpr.binary "<" idx (.intLit memDecl.size "" {}) sp
          let cNext ← addObligation cVal.name "UB_BOUNDS" cond
            s!"Index in bounds '{formatZsExpr idx} < {memDecl.size}' for '{memDecl.name}'" sp pathAssumptions cVal
          cOut := some cNext
      return (if memDecl.isByte then u64ZsType else memDecl.elemType, cOut)

  | .call _ _ _ =>
      checkCall expr env assigned optContract pathAssumptions emitObs allowVoid

private partial def checkHashOf
    (operand : ZsExpr)
    (sp : ZsSpan)
    (env : AssocList ZsTypeExpr)
    (assigned : List String)
    (optContract : Option ZsFnContract)
    (pathAssumptions : List ZsExpr)
    (emitObs : Bool) : SemaM (ZsTypeExpr × Option ZsFnContract) := do
  let st ← get
  match operand with
  | .ident name _ =>
      if assocContains st.fns name then
        if let some fnC := assocFind? st.contracts name then
          if fnC.paramPhysTypes.any (fun t => (byteView? t).isSome) then
            semaFail sp "External byte buffers require a direct call"
          return (.refTy (.fnTy fnC.paramPhysTypes fnC.retPhysType {}) {}, optContract)
        if let some fnD := assocFind? st.fns name then
          let (ps, retOpt) :=
            match fnD with
            | .fnDecl _ ps r _ _ _ => (ps, r)
            | .extFnDecl _ ps r _ _ => (ps, r)
            | _ => ([], none)
          let mut pTypes : List ZsTypeExpr := []
          for p in ps do
            pTypes := pTypes ++ [← resolvePhysType p.typeAnn p.span true]
          let rType ←
            match retOpt with
            | some rSpec =>
                if rSpec.typeAnn.isSome || rSpec.name.isSome then
                  some <$> resolvePhysType rSpec.typeAnn rSpec.span true
                else pure none
            | none => pure none
          return (.refTy (.fnTy pTypes rType {}) {}, optContract)
      if assocContains st.preds name || name == "u64" || name == "Word" || name == "bool" then
        return (typeRefZsType, optContract)
      if assocContains st.consts name then
        semaFail sp s!"Cannot take mutable '#' hash of compile-time constant '{name}'"
      if assocContains st.mems name then
        semaFail sp s!"Take '#' of an element '#{name}[i]' (e.g. '#{name}[0]') rather than unsized memory '{name}'"
      match assocFind? env name with
      | none => semaFail sp s!"Undeclared identifier '{name}' in '#{name}'"
      | some vt =>
          if !assigned.contains name then
            semaFail sp s!"Initialize '{name}' (e.g. 'let {name} = 0') before taking '#{name}'"
          let cOut := optContract.map (fun c => { c with referencedLocals := strSetAdd c.referencedLocals name })
          return (.refTy vt {}, cOut)

  | .index base _ _ field =>
      if let .ident region _ := base then
        if let some m := assocFind? st.mems region then
          if m.isByte then
            semaFail sp "Byte references are only valid as direct external buffer arguments"
          if let some f := m.field? field then
            if (annotationPredicateExpr st operand f.typeAnn).isSome then
              semaFail sp s!"Cannot take a mutable reference to refined field '{f.name}'"
      let (elemT, c1) ← inferExprType operand env assigned optContract pathAssumptions emitObs false
      let cOut :=
        match c1, base with
        | some cVal, .ident mName _ =>
            if assocContains st.mems mName then
              some { cVal with writesMem := strSetAdd cVal.writesMem mName }
            else some cVal
        | _, _ => c1
      return (.refTy elemT {}, cOut)

  | _ =>
      semaFail sp s!"Cannot take '#' hash of temporary rvalue '{formatZsExpr operand}'; bind it with 'let' first"

private partial def checkCall
    (callExpr : ZsExpr)
    (env : AssocList ZsTypeExpr)
    (assigned : List String)
    (optContract : Option ZsFnContract)
    (pathAssumptions : List ZsExpr)
    (emitObs : Bool)
    (allowVoid : Bool) : SemaM (ZsTypeExpr × Option ZsFnContract) := do
  match callExpr with
  | .call callee args sp =>
      let mut argTypes : List ZsTypeExpr := []
      let mut runningAssumptions := pathAssumptions
      let mut curC := optContract
      let initial ← get
      let target := match callee with
        | .ident n _ => assocFind? initial.contracts n
        | _ => none
      if let some fc := target then
        if fc.paramPhysTypes.any (fun t => (byteView? t).isSome) then
          if args.length != fc.params.length then
            semaFail sp s!"Function '{fc.name}' expects {fc.params.length} argument(s), got {args.length}"
          if !emitObs || !stableCallArgs initial fc args then
            semaFail sp "Call external byte I/O in the body with #buffer[offset] and side-effect-free arguments"
      for a in args do
        let expected := target.bind (fun fc => fc.paramPhysTypes[argTypes.length]?)
        if let some (pt, writable, lenIdx) := expected.bind (fun pt => (byteView? pt).map (pt, ·)) then
          let .unary "#" (cell@(.index (.ident region _) offset _ none)) _ := a
            | semaFail a.span "Expected #buffer[offset] for external byte slice"
          let some m := assocFind? initial.mems region
            | semaFail a.span s!"Unknown byte buffer '{region}'"
          if !m.isByte then semaFail a.span s!"Expected a u8 buffer, got '{region}'"
          let (_, cNext) ← inferExprType cell env assigned curC runningAssumptions emitObs false
          let some c := cNext | semaFail sp "Byte I/O requires a function body"
          let remaining := ZsExpr.binary "-" (.intLit m.size "" {}) offset a.span
          let fits := ZsExpr.binary "<=" args[lenIdx]! remaining a.span
          let c ← addObligation c.name "SLICE_BOUNDS" fits
            s!"Byte count must fit the remaining capacity of '{region}'" a.span runningAssumptions c
          curC := some (if writable then { c with writesMem := strSetAdd c.writesMem region } else c)
          argTypes := argTypes ++ [pt]
          continue
        let (atTy, cNext) ← inferExprType a env assigned curC runningAssumptions emitObs false
        argTypes := argTypes ++ [atTy]
        curC := cNext
        let stNow ← get
        if let some cVal := curC then
          if !isPureValueExpr stNow a then
            runningAssumptions := invalidateMutableAssumptions stNow runningAssumptions env cVal
      let st ← get
      match callee with
      | .ident cname _ =>
          if let some pred := assocFind? st.preds cname then
            if args.length != pred.params.length then
              semaFail sp s!"Predicate '{cname}' expects {pred.params.length} argument(s), got {args.length}"
            let mut idx := 0
            for (atTy, p) in List.zip argTypes pred.params do
              let pt ← resolvePhysType p.typeAnn p.span false
              if atTy != pt then
                semaFail sp s!"Argument {idx + 1} to predicate '{cname}' expected '{formatZsType pt}', got '{formatZsType atTy}'"
              idx := idx + 1
            return (boolZsType, curC)

          if let some targetC := assocFind? st.contracts cname then
            if args.length != targetC.params.length then
              semaFail sp s!"Function '{cname}' expects {targetC.params.length} argument(s), got {args.length}"
            let mut idx := 0
            for (atTy, pt) in List.zip argTypes targetC.paramPhysTypes do
              if atTy != pt then
                semaFail sp s!"Argument {idx + 1} to '{cname}' expected '{formatZsType pt}', got '{formatZsType atTy}'"
              idx := idx + 1
            if emitObs && !targetC.preconditions.isEmpty then
              if let some cVal := curC then
                let subMap : AssocList ZsExpr :=
                  (List.zip targetC.params args).map (fun (p, a) => (p.name, a))
                let mut cAcc := cVal
                for pre in targetC.preconditions do
                  let instPre := substZsExpr pre subMap
                  cAcc ← addObligation cAcc.name "CALL_PRECOND" instPre
                    s!"Precondition '{formatZsExpr pre}' for call to '{cname}'" sp runningAssumptions cAcc
                curC := some cAcc
            match targetC.retPhysType with
            | none =>
                if !allowVoid then
                  semaFail sp s!"Void function '{cname}' cannot be used in a value expression"
                return (voidZsType, curC)
            | some rt => return (rt, curC)

          if let some (.refTy (.fnTy _ _ _) _) := assocFind? env cname then
            semaFail sp s!"Variable '{cname}' holds a function reference ('{formatZsType ((assocFind? env cname).getD u64ZsType)}'); dereference it explicitly as '(@{cname})(...)'"
          semaFail sp s!"Unknown function or predicate '{cname}'"

      | .unary "@" ptrOperand _ =>
          let (refT, c1) ← inferExprType ptrOperand env assigned curC runningAssumptions emitObs false
          match refT with
          | .refTy (.fnTy pTypes rType _) _ =>
              if args.length != pTypes.length then
                semaFail sp s!"Indirect call expected {pTypes.length} argument(s), got {args.length}"
              let mut idx := 0
              for (atTy, pt) in List.zip argTypes pTypes do
                if atTy != pt then
                  semaFail sp s!"Indirect call argument {idx + 1} expected '{formatZsType pt}', got '{formatZsType atTy}'"
                idx := idx + 1
              let cOut := c1.map (fun c => { c with indirectCalls := c.indirectCalls ++ [callExpr] })
              match rType with
              | none =>
                  if !allowVoid then
                    semaFail sp "Void indirect call cannot be used in a value expression"
                  return (voidZsType, cOut)
              | some rt => return (rt, cOut)
          | _ =>
              semaFail sp s!"Indirect call '(@...)(...)' requires a function reference '(fn(...) -> ...)#', got '{formatZsType refT}'"

      | _ =>
          semaFail sp s!"Expression '{formatZsExpr callee}' is not directly callable; use 'fn_name(...)' or '(@fn_ref)(...)'"
  | _ => semaFail callExpr.span "Internal error: expected CallExpr"
end

private def conjunctExprs (exprs : List ZsExpr) (sp : ZsSpan) : ZsExpr :=
  match exprs with
  | [] => .boolLit true sp
  | h :: t => t.foldl (fun acc e => .binary "&&" acc e sp) h

private partial def checkStmtSeq
    (stmts : List ZsStmt)
    (env : AssocList ZsTypeExpr)
    (assigned : List String)
    (contract : ZsFnContract)
    (assumptions : List ZsExpr) : SemaM (List String × Bool × List ZsExpr × ZsFnContract) := do
  let mut currEnv := env
  let mut currAssigned := assigned
  let mut currAssumptions := assumptions
  let mut currC := contract

  for st in stmts do
    match st with
    | .letStmt name typeAnn init sp =>
        if assocContains currEnv name then
          semaFail sp s!"Variable '{name}' shadows an existing binding in '{currC.name}'"
        match init with
        | some initE =>
            let (initT, c1Opt) ← inferExprType initE currEnv currAssigned (some currC) currAssumptions true false
            currC := c1Opt.getD currC
            let varT ←
              match typeAnn with
              | some tAnn =>
                  let declT ← resolvePhysType (some tAnn) sp true
                  if initT != declT then
                    semaFail sp s!"'let {name}' expected '{formatZsType declT}', got '{formatZsType initT}'"
                  pure declT
              | none => pure initT
            let stNow ← get
            if !isPureValueExpr stNow initE then
              currAssumptions := invalidateMutableAssumptions stNow currAssumptions currEnv currC
            currEnv := assocSet currEnv name varT
            currC := { currC with localPhysTypes := assocSet currC.localPhysTypes name varT }
            currAssigned := strSetAdd currAssigned name
            if isPureValueExpr stNow initE && (varT == u64ZsType || varT == boolZsType) then
              currAssumptions := currAssumptions ++ [.binary "==" (.ident name sp) initE sp]
            match initE with
            | .call (.ident calleeName _) callArgs _ =>
                if let some calleeC := assocFind? stNow.contracts calleeName then
                  if !calleeC.postconditions.isEmpty then
                    let retKey := calleeC.retName.getD "__ret"
                    let mut subMap : AssocList ZsExpr := [(retKey, .ident name sp)]
                    for (pObj, aExpr) in List.zip calleeC.params callArgs do
                      subMap := assocSet subMap pObj.name aExpr
                    for post in calleeC.postconditions do
                      if stableCallArgs stNow calleeC callArgs (some post) then
                        currAssumptions := currAssumptions ++ [substZsExpr post subMap]
            | _ => pure ()
            if let some predE := annotationPredicateExpr stNow (.ident name sp) typeAnn then
              let tAnnS := match typeAnn with | some t => formatZsType t | none => "u64"
              currC ← addObligation currC.name "INTERNAL_MUST" predE
                s!"Type predicate on 'let {name}: {tAnnS}'" sp currAssumptions currC
              currAssumptions := currAssumptions ++ [predE]
        | none =>
            let varT ← resolvePhysType typeAnn sp true
            currEnv := assocSet currEnv name varT
            currC := { currC with localPhysTypes := assocSet currC.localPhysTypes name varT }
            let stNow ← get
            match typeAnn with
            | some (.named tName _ _) =>
                if assocContains stNow.preds tName then
                  semaFail sp s!"Uninitialized 'let {name}: {tName}' cannot verify predicate before assignment; initialize it or assert 'must({name}: {tName})' after assignment"
            | _ => pure ()

    | .assignStmt target value sp =>
        let stInit ← get
        let rhsIsPure := isPureValueExpr stInit value
        match target with
        | .ident name _ =>
            let (rhsT, c1Opt) ← inferExprType value currEnv currAssigned (some currC) currAssumptions true false
            currC := c1Opt.getD currC
            let stNow ← get
            if !rhsIsPure then
              currAssumptions := invalidateMutableAssumptions stNow currAssumptions currEnv currC
            if assocContains stNow.consts name then
              semaFail sp s!"Cannot assign to constant '{name}'"
            match assocFind? currEnv name with
            | none => semaFail sp s!"Assignment to undeclared variable '{name}' (use 'let {name}')"
            | some lhsT =>
                if lhsT != rhsT then
                  semaFail sp s!"Cannot assign '{formatZsType rhsT}' to '{name}' of type '{formatZsType lhsT}'"
            currAssigned := strSetAdd currAssigned name
            let refVars := refVarsInEnv currEnv
            let invId :=
              if currC.referencedLocals.contains name then strSetAdd refVars name else [name]
            currAssumptions := currAssumptions.filter (fun a => strSetDisjoint (freeIdents a) invId)
            if rhsIsPure && (rhsT == u64ZsType || rhsT == boolZsType) && !(freeIdents value).contains name then
              currAssumptions := currAssumptions ++ [.binary "==" (.ident name sp) value sp]

        | .index base idx _ field =>
            let (lhsT, c1Opt) ← inferExprType target currEnv currAssigned (some currC) currAssumptions true false
            currC := c1Opt.getD currC
            let stNow1 ← get
            if !isPureValueExpr stNow1 idx then
              currAssumptions := invalidateMutableAssumptions stNow1 currAssumptions currEnv currC
            let (rhsT, c2Opt) ← inferExprType value currEnv currAssigned (some currC) currAssumptions true false
            currC := c2Opt.getD currC
            let stNow2 ← get
            if !rhsIsPure then
              currAssumptions := invalidateMutableAssumptions stNow2 currAssumptions currEnv currC
            match base with
            | .ident memName _ =>
                if let some m := assocFind? stNow2.mems memName then
                  if m.isByte then
                    currC ← addObligation currC.name "BYTE_RANGE" (.binary "<" value (.intLit 256 "" {}) sp)
                      s!"Byte store to '{memName}' must fit in u8" sp currAssumptions currC
                  if let some f := m.field? field then
                    if let some pred := annotationPredicateExpr stNow2 value f.typeAnn then
                      currC ← addObligation currC.name "FIELD_PRED" pred
                        s!"Store to refined field '{memName}[...].{f.name}'" sp currAssumptions currC
                  currC := { currC with writesMem := strSetAdd currC.writesMem memName }
                  let invMem := strSetAdd (refVarsInEnv currEnv) memName
                  currAssumptions := currAssumptions.filter (fun a => strSetDisjoint (freeIdents a) invMem)
            | _ => pure ()
            if lhsT != rhsT then
              semaFail sp s!"Cannot store '{formatZsType rhsT}' into array slot of type '{formatZsType lhsT}'"

        | .unary "@" ptrOp _ =>
            let (ptrT, c1Opt) ← inferExprType ptrOp currEnv currAssigned (some currC) currAssumptions true false
            currC := c1Opt.getD currC
            let stNow1 ← get
            if !isPureValueExpr stNow1 ptrOp then
              currAssumptions := invalidateMutableAssumptions stNow1 currAssumptions currEnv currC
            let (rhsT, c2Opt) ← inferExprType value currEnv currAssigned (some currC) currAssumptions true false
            currC := c2Opt.getD currC
            let stNow2 ← get
            if !rhsIsPure then
              currAssumptions := invalidateMutableAssumptions stNow2 currAssumptions currEnv currC
            match ptrT with
            | .refTy targetT _ =>
                if targetT != rhsT then
                  semaFail sp s!"Cannot store '{formatZsType rhsT}' through '{formatZsType ptrT}'"
            | _ =>
                semaFail sp s!"Cannot dereference-assign '@{formatZsExpr ptrOp}' of non-hash type '{formatZsType ptrT}'"
            currAssumptions := invalidateMutableAssumptions stNow2 currAssumptions currEnv currC
            match ptrOp with
            | .ident ptrName _ =>
                if rhsIsPure && (rhsT == u64ZsType || rhsT == boolZsType) then
                  let mut rhsPost := value
                  if (freeIdents value).contains ptrName then
                    let oldName := s!"__old_{ptrName}_{currC.localPhysTypes.length}"
                    currC := { currC with localPhysTypes := assocSet currC.localPhysTypes oldName rhsT }
                    rhsPost := substZsExpr value [(ptrName, .ident oldName sp)]
                  currAssumptions := currAssumptions ++ [.binary "==" target rhsPost sp]
            | _ => pure ()

        | _ => semaFail sp "Invalid assignment target"

    | .mustStmt expr _ _ sp =>
        let (condT, c1Opt) ← inferExprType expr currEnv currAssigned (some currC) currAssumptions true false
        currC := c1Opt.getD currC
        if condT != boolZsType then
          semaFail sp s!"'must' expects a 'bool' condition, got '{formatZsType condT}'"
        if expr == .boolLit false {} then
          currC ← addObligation currC.name "UNREACHABLE" expr
            "Dead-branch unreachability obligation 'must(false)'" sp currAssumptions currC
          return (currAssigned, true, currAssumptions, currC)
        currC ← addObligation currC.name "INTERNAL_MUST" expr
          s!"Assertion 'must({formatZsExpr expr})'" sp currAssumptions currC
        let stNow ← get
        if isPureValueExpr stNow expr then
          currAssumptions := currAssumptions ++ [expr]
        else
          currAssumptions := invalidateMutableAssumptions stNow currAssumptions currEnv currC

    | .ifStmt cond thenBody elseBody sp =>
        let (condT, c1Opt) ← inferExprType cond currEnv currAssigned (some currC) currAssumptions true false
        currC := c1Opt.getD currC
        if condT != boolZsType then
          semaFail sp s!"'if' condition must evaluate to 'bool', got '{formatZsType condT}'"
        let stNow ← get
        let (thenAssumptions, elseAssumptions) :=
          if isPureValueExpr stNow cond then
            (currAssumptions ++ [cond], currAssumptions ++ [.unary "!" cond cond.span])
          else
            let inv := invalidateMutableAssumptions stNow currAssumptions currEnv currC
            (inv, inv)
        if !isPureValueExpr stNow cond then
          currAssumptions := thenAssumptions
        let (thenAssigned, thenTerm, thenEndAssump, cThen) ←
          checkStmtSeq thenBody currEnv currAssigned currC thenAssumptions
        let (elseAssigned, elseTerm, elseEndAssump, cElse) ←
          checkStmtSeq elseBody currEnv currAssigned cThen elseAssumptions
        currC := cElse
        if thenTerm && elseTerm then
          return (currAssigned, true, currAssumptions, currC)
        let outerScope := strSetUnion (strSetUnion (assocKeys currEnv) (assocKeys stNow.consts)) (assocKeys stNow.mems)
        if thenTerm then
          currAssigned := elseAssigned
          currAssumptions := elseEndAssump.filter (fun a => strSetSubset (freeIdents a) outerScope)
        else if elseTerm then
          currAssigned := thenAssigned
          currAssumptions := thenEndAssump.filter (fun a => strSetSubset (freeIdents a) outerScope)
        else
          let bothAssigned := strSetInter (strSetInter thenAssigned elseAssigned) (assocKeys currEnv)
          currAssigned := strSetUnion currAssigned bothAssigned
          let (mBoth, wBoth) := mutatedVarsInStmts (thenBody ++ elseBody) (fun e => !isPureValueExpr stNow e)
          let refVars := refVarsInEnv currEnv
          let invExtra :=
            if wBoth then strSetUnion (strSetUnion currC.referencedLocals (assocKeys stNow.mems)) refVars else []
          let invSet := strSetUnion mBoth invExtra
          let preserved := currAssumptions.filter (fun a => strSetDisjoint (freeIdents a) invSet)
          let tExtra := thenEndAssump.filter (fun a =>
            !(preserved.any (· == a)) && strSetSubset (freeIdents a) outerScope)
          let eExtra := elseEndAssump.filter (fun a =>
            !(preserved.any (· == a)) && strSetSubset (freeIdents a) outerScope)
          currAssumptions := preserved
          if !tExtra.isEmpty && !eExtra.isEmpty then
            let tConj := conjunctExprs tExtra sp
            let eConj := conjunctExprs eExtra sp
            currAssumptions := currAssumptions ++ [.binary "||" tConj eConj sp]

    | .whileStmt cond invariants body sp =>
        let (condT, c1Opt) ← inferExprType cond currEnv currAssigned (some currC) currAssumptions true false
        currC := c1Opt.getD currC
        if condT != boolZsType then
          semaFail sp s!"'while' condition must evaluate to 'bool', got '{formatZsType condT}'"
        for inv in invariants do
          let (invT, cInvOpt) ← inferExprType inv currEnv currAssigned (some currC) currAssumptions true false
          currC := cInvOpt.getD currC
          if invT != boolZsType then
            semaFail inv.span s!"Loop invariant '{formatZsExpr inv}' must evaluate to 'bool'"
          currC ← addObligation currC.name "LOOP_INV_INIT" inv
            s!"Loop invariant holds on entry: '{formatZsExpr inv}'" inv.span currAssumptions currC
        let stNow ← get
        let (mLoop, wLoop) := mutatedVarsInStmts body (fun e => !isPureValueExpr stNow e)
        let condImpure := !isPureValueExpr stNow cond
        let refVars := refVarsInEnv currEnv
        let invExtra :=
          if wLoop || condImpure then
            strSetUnion (strSetUnion currC.referencedLocals (assocKeys stNow.mems)) refVars
          else []
        let invSet := strSetUnion mLoop invExtra
        let preservedAssumptions := currAssumptions.filter (fun a => strSetDisjoint (freeIdents a) invSet)
        let condTrue := if !condImpure then [cond] else []
        let condFalse := if !condImpure then [.unary "!" cond cond.span] else []
        let bodyAssumptions := preservedAssumptions ++ invariants ++ condTrue
        let (_, _, _, cBody) ← checkStmtSeq body currEnv currAssigned currC bodyAssumptions
        currC := cBody
        currAssumptions := preservedAssumptions ++ invariants ++ condFalse

    | .returnStmt valOpt sp =>
        match valOpt with
        | none =>
            if let some rTy := currC.retPhysType then
              semaFail sp s!"Function '{currC.name}' must return a value of type '{formatZsType rTy}'"
        | some val =>
            match currC.retPhysType with
            | none => semaFail sp s!"Void function '{currC.name}' cannot return a value"
            | some expectedRetTy =>
                let (valT, c1Opt) ← inferExprType val currEnv currAssigned (some currC) currAssumptions true false
                currC := c1Opt.getD currC
                if valT != expectedRetTy then
                  semaFail sp s!"Return type mismatch in '{currC.name}': expected '{formatZsType expectedRetTy}', got '{formatZsType valT}'"
                let stNow ← get
                let mut postAssumptions := currAssumptions
                let mut retSubExpr := val
                if !isPureValueExpr stNow val then
                  postAssumptions := invalidateMutableAssumptions stNow postAssumptions currEnv currC
                  let retGhost := s!"__ret_val_{currC.localPhysTypes.length}"
                  currC := { currC with localPhysTypes := assocSet currC.localPhysTypes retGhost valT }
                  retSubExpr := .ident retGhost sp
                let retKey := currC.retName.getD "__ret"
                for post in currC.postconditions do
                  let instPost := substZsExpr post [(retKey, retSubExpr)]
                  currC ← addObligation currC.name "RETURN_POSTCOND" instPost
                    s!"Postcondition '{formatZsExpr post}' at return" sp postAssumptions currC
        return (currAssigned, true, currAssumptions, currC)

    | .exprStmt expr _ =>
        let (_, c1Opt) ← inferExprType expr currEnv currAssigned (some currC) currAssumptions true true
        currC := c1Opt.getD currC
        let stNow ← get
        if !isPureValueExpr stNow expr then
          currAssumptions := invalidateMutableAssumptions stNow currAssumptions currEnv currC

  return (currAssigned, false, currAssumptions, currC)

/- =========================================================================
   Top-Level Multi-Pass Analyzer (`analyzeProgram`)
   ========================================================================= -/

private def collectTopDecls (prog : ZsProgram)
    (importedOrigins : AssocList String := [])
    (localSourceFile : Option String := none) : SemaM Unit := do
  -- Collect names first so the order of layout and memory declarations is immaterial.
  for d in prog.decls do
    if let .structDecl name fields sp := d then
      if ["u64", "Word", "u8", "bool", "Type", "bytes", "mut_bytes"].contains name then
        semaFail sp s!"Reserved layout name '{name}'"
      if fields.isEmpty then semaFail sp s!"Empty struct '{name}'"
      let mut names : List String := []
      for f in fields do
        if names.contains f.name then semaFail f.span s!"Duplicate field '{name}.{f.name}'"
        names := f.name :: names
      modify fun s => { s with layouts := assocSet s.layouts name fields }
  let mut seen : AssocList ZsSpan := []
  for d in prog.decls do
    if let some originMod := assocFind? importedOrigins d.name then
      semaFail d.span s!"Declaration '{d.name}' conflicts with imported declaration from '{originMod}'"
    if let some firstSp := assocFind? seen d.name then
      semaFail d.span s!"Duplicate top-level declaration '{d.name}' (first defined at {firstSp})"
    if ["bytes", "mut_bytes", "u8"].contains d.name && (match d with | .predDecl .. => true | _ => false) then
      semaFail d.span s!"Reserved storage type '{d.name}'"
    seen := assocSet seen d.name d.span
    match d with
    | .constDecl name _ val sp =>
        let ci : ZsConstInfo := { name, ty := u64ZsType, value := val, span := sp, sourceFile := localSourceFile }
        modify fun s => { s with consts := assocSet s.consts name ci }
    | .structDecl .. => pure ()
    | .memDecl name size elemT sp =>
        let st ← get
        let fields := match elemT with
          | .named ty [] _ => (assocFind? st.layouts ty).getD []
          | _ => []
        let phys ←
          if !fields.isEmpty then pure u64ZsType
          else if elemT == .named "u8" [] {} then pure elemT
          else resolvePhysType (some elemT) sp false
        let mi : ZsMemInfo := { name, size, fields, elemType := phys, span := sp, sourceFile := localSourceFile }
        if mi.capacity >= 2^64 then semaFail sp s!"Layout capacity overflow for '{name}'"
        modify fun s => { s with mems := assocSet s.mems name mi }
    | .predDecl name params body sp =>
        modify fun s => { s with preds := assocSet s.preds name { name, params, body, span := sp } }
    | .extFnDecl name _ _ _ _ | .fnDecl name _ _ _ _ _ =>
        modify fun s => { s with fns := assocSet s.fns name d }

  for d in prog.decls do
    if let .structDecl name fields _ := d then
      for f in fields do
        let some (.named _ [] _) := f.typeAnn
          | semaFail f.span s!"Field '{name}.{f.name}' requires u64 or a unary word predicate"
        if (← resolvePhysType f.typeAnn f.span) != u64ZsType then
          semaFail f.span s!"Field '{name}.{f.name}' requires u64 or a unary word predicate"

private partial def exprReadsMem : ZsExpr → Bool
  | .index _ _ _ _ => true
  | .unary _ op _ => exprReadsMem op
  | .binary _ l r _ => exprReadsMem l || exprReadsMem r
  | .call callee args _ => exprReadsMem callee || args.any exprReadsMem
  | _ => false

private partial def exprCalledIdents : ZsExpr → List String
  | .intLit _ _ _ | .boolLit _ _ | .ident _ _ => []
  | .unary _ op _ => exprCalledIdents op
  | .binary _ l r _ => strSetUnion (exprCalledIdents l) (exprCalledIdents r)
  | .index b i _ _ => strSetUnion (exprCalledIdents b) (exprCalledIdents i)
  | .call (.ident cname _) args _ =>
      args.foldl (fun acc a => strSetUnion acc (exprCalledIdents a)) [cname]
  | .call callee args _ =>
      args.foldl (fun acc a => strSetUnion acc (exprCalledIdents a)) (exprCalledIdents callee)

private def checkConsts (prog : ZsProgram)
    (initEnv : AssocList ZsTypeExpr := [])
    (localSourceFile : Option String := none) : SemaM Unit := do
  let mut env : AssocList ZsTypeExpr := initEnv
  for d in prog.decls do
    match d with
    | .constDecl name typeAnn val sp =>
        if exprReadsMem val then
          semaFail sp s!"Constant '{name}' initializer cannot read runtime 'mem' arrays"
        let (valT, _) ← inferExprType val env (assocKeys env) none [] false false
        if let some tAnn := typeAnn then
          let expected ← resolvePhysType (some tAnn) sp true
          if valT != expected then
            semaFail sp s!"Constant '{name}' expected {formatZsType expected}, got {formatZsType valT}"
        let ci : ZsConstInfo := { name, ty := valT, value := val, span := sp, sourceFile := localSourceFile }
        modify fun s => { s with consts := assocSet s.consts name ci }
        env := assocSet env name valT
    | _ => pure ()

private def checkPreds (prog : ZsProgram) (initCheckedPreds : List String := []) : SemaM Unit := do
  let mut checkedPredNames : List String := initCheckedPreds
  for d in prog.decls do
    match d with
    | .predDecl name params body sp =>
        let st ← get
        let mut env : AssocList ZsTypeExpr := st.consts.map (fun (k, ci) => (k, ci.ty))
        let mut seenP : List String := []
        for p in params do
          if seenP.contains p.name then
            semaFail p.span s!"Duplicate parameter '{p.name}' in pred '{name}'"
          seenP := strSetAdd seenP p.name
          let pt ← resolvePhysType p.typeAnn p.span false
          env := assocSet env p.name pt
        let (bodyT, _) ← inferExprType body env (assocKeys env) none [] false false
        if bodyT != boolZsType then
          semaFail sp s!"Predicate '{name}' body must evaluate to 'bool', got '{formatZsType bodyT}'"
        for cal in exprCalledIdents body do
          if assocContains st.preds cal && !checkedPredNames.contains cal then
            semaFail sp s!"Cyclic or forward predicate dependency: pred '{name}' calls '{cal}' (predicates must form a strict top-down DAG)"
        checkedPredNames := strSetAdd checkedPredNames name
    | _ => pure ()

private def buildFnHeaders (prog : ZsProgram) (localSourceFile : Option String := none) : SemaM Unit := do
  for d in prog.decls do
    let (isExt, optHeader) :=
      match d with
      | .extFnDecl name ps ret wc sp => (true, some (name, ps, ret, wc, sp))
      | .fnDecl name ps ret wc _ sp => (false, some (name, ps, ret, wc, sp))
      | _ => (false, none)
    if let some (name, params, retOpt, whereClauses, sp) := optHeader then
      let mut seenP : List String := []
      let mut pPhys : List ZsTypeExpr := []
      let mut preconditions : List ZsExpr := []
      let mut postconditions : List ZsExpr := []
      for p in params do
        if seenP.contains p.name then
          semaFail p.span s!"Duplicate parameter '{p.name}' in fn '{name}'"
        match p.typeAnn with
        | some (.fnTy _ _ _) =>
            let ftS := formatZsType (p.typeAnn.getD u64ZsType)
            semaFail p.span s!"Parameter '{p.name}' cannot have bare unsized function type '{ftS}'; pass a function reference '({ftS})#' instead"
        | _ => pure ()
        seenP := strSetAdd seenP p.name
        if let some (.named kind args _) := p.typeAnn then
          if kind == "bytes" || kind == "mut_bytes" then
            let [.ident lengthName _] := args
              | semaFail p.span s!"Expected '{kind}(length_parameter)'"
            if !isExt then semaFail p.span "Byte buffers are only allowed on 'ext fn' parameters"
            let i := params.findIdx (·.name == lengthName)
            let some len := params[i]? | semaFail p.span s!"Unknown byte count '{lengthName}'"
            if (← resolvePhysType len.typeAnn len.span) != u64ZsType then
              semaFail len.span "Byte count must be u64"
            pPhys := pPhys ++ [.named kind [.intLit i "" {}] p.span]
            continue
        let pt ← resolvePhysType p.typeAnn p.span true
        pPhys := pPhys ++ [pt]
        let stNow ← get
        if let some predE := annotationPredicateExpr stNow (.ident p.name p.span) p.typeAnn then
          preconditions := preconditions ++ [predE]

      let mut retName : Option String := none
      let mut retPhys : Option ZsTypeExpr := none
      if let some retSpec := retOpt then
        retName := retSpec.name
        if let some rN := retName then
          if seenP.contains rN then
            semaFail retSpec.span s!"Return binding '{rN}' collides with parameter name in fn '{name}'"
        if retSpec.typeAnn.isSome || retSpec.name.isSome then
          let rP ← resolvePhysType retSpec.typeAnn retSpec.span true
          retPhys := some rP
          let targetIdent := ZsExpr.ident (retName.getD "__ret") retSpec.span
          let stNow ← get
          if let some predE := annotationPredicateExpr stNow targetIdent retSpec.typeAnn then
            postconditions := postconditions ++ [predE]

      if pPhys.any (fun pt => (byteView? pt).isSome) then
        if (pPhys ++ retPhys.toList).any (fun pt => match pt with | .named .. => false | _ => true) then
          semaFail sp "Byte I/O accepts scalar values and bounded buffers only"

      let stNow ← get
      let mut headerEnv : AssocList ZsTypeExpr := stNow.consts.map (fun (k, ci) => (k, ci.ty))
      for (p, pt) in List.zip params pPhys do
        headerEnv := assocSet headerEnv p.name pt
      if let some rP := retPhys then
        headerEnv := assocSet headerEnv (retName.getD "__ret") rP

      for wc in whereClauses do
        for (p, pt) in List.zip params pPhys do
          if (byteView? pt).isSome && (freeIdents wc).contains p.name then
            semaFail wc.span "Use the byte count, not the buffer pointer, in 'where'"
        let (wcT, _) ← inferExprType wc headerEnv (assocKeys headerEnv) none [] false false
        if wcT != boolZsType then
          semaFail wc.span s!"'where' clause '{formatZsExpr wc}' must evaluate to 'bool', got '{formatZsType wcT}'"
        let mentioned := freeIdents wc
        let mentionsRet :=
          (match retName with | some rn => mentioned.contains rn | none => false) ||
          mentioned.contains "__ret"
        if mentionsRet then
          postconditions := postconditions ++ [wc]
        else
          preconditions := preconditions ++ [wc]

      let initLocals : AssocList ZsTypeExpr :=
        (List.zip params pPhys).foldl (fun acc (p, pt) => assocSet acc p.name pt) []
      let contract : ZsFnContract :=
        { name
          isExt
          isImported := false
          params
          paramPhysTypes := pPhys
          retName
          retPhysType := retPhys
          preconditions
          postconditions
          localPhysTypes := initLocals
          span := sp
          sourceFile := localSourceFile }
      modify fun s => { s with contracts := assocSet s.contracts name contract }

private partial def scanExprImpurity (st : SemaState) (eOpt : Option ZsExpr)
    (callees : List String) : Bool × List String :=
  match eOpt with
  | none => (false, callees)
  | some (.intLit _ _ _) | some (.boolLit _ _) | some (.ident _ _) => (false, callees)
  | some (.unary op operand _) =>
      if op == "#" then
        match operand with
        | .index _ _ _ _ =>
            let (_, cs) := scanExprImpurity st (some operand) callees
            (true, cs)
        | .ident name _ =>
            let isStaticTag :=
              assocContains st.fns name || assocContains st.preds name ||
              name == "u64" || name == "Word" || name == "bool" || name == "Type"
            if !isStaticTag then (true, callees) else (false, callees)
        | _ => scanExprImpurity st (some operand) callees
      else
        scanExprImpurity st (some operand) callees
  | some (.binary _ l r _) =>
      let (w1, c1) := scanExprImpurity st (some l) callees
      let (w2, c2) := scanExprImpurity st (some r) c1
      (w1 || w2, c2)
  | some (.index b i _ _) =>
      let (w1, c1) := scanExprImpurity st (some b) callees
      let (w2, c2) := scanExprImpurity st (some i) c1
      (w1 || w2, c2)
  | some (.call callee args _) =>
      let (hasInd0, c1) :=
        match callee with
        | .ident cname _ =>
            if assocContains st.fns cname then (false, strSetAdd callees cname)
            else if assocContains st.preds cname then (false, callees)
            else (true, callees)
        | _ =>
            let (_, cs) := scanExprImpurity st (some callee) callees
            (true, cs)
      args.foldl
        (fun (wAcc, cAcc) a =>
          let (wA, cNext) := scanExprImpurity st (some a) cAcc
          (wAcc || wA, cNext))
        (hasInd0, c1)

private partial def scanStmtsImpurity (st : SemaState) (stmts : List ZsStmt)
    (callees : List String) : Bool × List String :=
  stmts.foldl
    (fun (wAcc, cAcc) s =>
      match s with
      | .letStmt _ _ init _ =>
          let (w, c1) := scanExprImpurity st init cAcc
          (wAcc || w, c1)
      | .assignStmt target value _ =>
          let nonIdent := match target with | .ident _ _ => false | _ => true
          let (w1, c1) := scanExprImpurity st (some target) cAcc
          let (w2, c2) := scanExprImpurity st (some value) c1
          (wAcc || nonIdent || w1 || w2, c2)
      | .mustStmt e _ _ _ =>
          let (w, c1) := scanExprImpurity st (some e) cAcc
          (wAcc || w, c1)
      | .ifStmt cond tB eB _ =>
          let (wC, c1) := scanExprImpurity st (some cond) cAcc
          let (wT, c2) := scanStmtsImpurity st tB c1
          let (wE, c3) := scanStmtsImpurity st eB c2
          (wAcc || wC || wT || wE, c3)
      | .whileStmt cond _ body _ =>
          let (wC, c1) := scanExprImpurity st (some cond) cAcc
          let (wB, c2) := scanStmtsImpurity st body c1
          (wAcc || wC || wB, c2)
      | .returnStmt val _ =>
          let (w, c1) := scanExprImpurity st val cAcc
          (wAcc || w, c1)
      | .exprStmt e _ =>
          let (w, c1) := scanExprImpurity st (some e) cAcc
          (wAcc || w, c1))
    (false, callees)

private partial def computeImpureFns : SemaM Unit := do
  let st ← get
  let mut impure : List String := []
  let mut directCallees : AssocList (List String) := []
  for (fname, fdecl) in st.fns do
    if let some fc := assocFind? st.contracts fname then
      match fdecl with
      | .extFnDecl _ _ _ _ _ =>
          impure := strSetAdd impure fname
          directCallees := assocSet directCallees fname []
      | .fnDecl _ _ _ _ body _ =>
          let hasRefSig :=
            fc.paramPhysTypes.any (fun pt => match pt with | .refTy _ _ => true | _ => false) ||
            (match fc.retPhysType with | some (.refTy _ _) => true | _ => false)
          if hasRefSig then
            impure := strSetAdd impure fname
          let (writes, cs) := scanStmtsImpurity st body []
          if writes then
            impure := strSetAdd impure fname
          directCallees := assocSet directCallees fname cs
      | _ => pure ()

  let mut changed := true
  while changed do
    changed := false
    for (fname, cs) in directCallees do
      if !impure.contains fname && !(strSetInter cs impure).isEmpty then
        impure := strSetAdd impure fname
        changed := true

  modify fun s => { s with impureFns := impure }

private def checkFnBody (fnName : String) (params : List ZsParam) (body : List ZsStmt)
    (fnSpan : ZsSpan) : SemaM Unit := do
  let st ← get
  let some initC := assocFind? st.contracts fnName
    | semaFail fnSpan s!"Internal error: missing contract header for '{fnName}'"
  let mut env : AssocList ZsTypeExpr := st.consts.map (fun (k, ci) => (k, ci.ty))
  for (p, pt) in List.zip params initC.paramPhysTypes do
    env := assocSet env p.name pt
  let paramNames := params.map (·.name)
  let constNames := assocKeys st.consts
  let allowedPreIds := strSetUnion paramNames constNames
  let assigned := assocKeys env

  let mut curC := initC
  let mut restBody := body
  while true do
    match restBody with
    | (.mustStmt msExpr _ _ msSp) :: tail =>
        let mentioned := freeIdents msExpr
        if strSetSubset mentioned allowedPreIds && msExpr != .boolLit false {} then
          let (t, c1Opt) ← inferExprType msExpr env assigned (some curC) [] false false
          curC := c1Opt.getD curC
          if t != boolZsType then
            semaFail msSp s!"'must' condition must evaluate to 'bool', got '{formatZsType t}'"
          if !(curC.preconditions.any (· == msExpr)) then
            curC := { curC with preconditions := curC.preconditions ++ [msExpr] }
          restBody := tail
        else
          break
    | _ => break

  modify fun s => { s with curObCount := 0 }
  let (_, terminated, _, finalC) ← checkStmtSeq restBody env assigned curC curC.preconditions
  if let some rTy := finalC.retPhysType then
    if !terminated then
      semaFail fnSpan s!"Function '{fnName}' declares return type '{formatZsType rTy}' but not all control-flow paths return a value"
  modify fun s => { s with contracts := assocSet s.contracts fnName finalC }

/- =========================================================================
   Compositional Multi-Module (`import`) Symbol Merging & Semantic Analysis
   ========================================================================= -/

private inductive ConstEvalVal where
  | word (w : Zensin.Word)
  | bool (b : Bool)
  deriving DecidableEq

private partial def evalPureConstVal? (consts : AssocList ZsConstInfo) (fuel : Nat := 64) :
    ZsExpr → Option ConstEvalVal
  | .intLit val _ _ => some (.word (BitVec.ofNat 64 val))
  | .boolLit b _ => some (.bool b)
  | .ident name _ =>
      match fuel, assocFind? consts name with
      | fuel' + 1, some ci => evalPureConstVal? consts fuel' ci.value
      | _, _ => none
  | .unary op operand _ =>
      match op, evalPureConstVal? consts fuel operand with
      | "-", some (.word w) => some (.word (-w))
      | "~", some (.word w) => some (.word (~~~w))
      | "!", some (.bool b) => some (.bool (!b))
      | _, _ => none
  | .binary op l r _ =>
      match evalPureConstVal? consts fuel l, evalPureConstVal? consts fuel r with
      | some (.word a), some (.word b) =>
          match op with
          | "+"  => some (.word (a + b))
          | "-"  => some (.word (a - b))
          | "*"  => some (.word (a * b))
          | "/"  => if b == 0#64 then none else some (.word (a / b))
          | "%"  => if b == 0#64 then none else some (.word (a % b))
          | "&"  => some (.word (a &&& b))
          | "|"  => some (.word (a ||| b))
          | "^"  => some (.word (a ^^^ b))
          | "<<" => if b < 64#64 then some (.word (a <<< b)) else none
          | ">>" => if b < 64#64 then some (.word (a >>> b)) else none
          | "==" => some (.bool (a == b))
          | "!=" => some (.bool (a != b))
          | "<"  => some (.bool (a < b))
          | "<=" => some (.bool (a <= b))
          | ">"  => some (.bool (b < a))
          | ">=" => some (.bool (b <= a))
          | _    => none
      | some (.bool a), some (.bool b) =>
          match op with
          | "&&" => some (.bool (a && b))
          | "||" => some (.bool (a || b))
          | "==" => some (.bool (a == b))
          | "!=" => some (.bool (a != b))
          | _    => none
      | _, _ => none
  | _ => none

private def predParamPhysName (p : ZsParam) : String :=
  match p.typeAnn with
  | none => "u64"
  | some t => formatZsType t

private def alphaNormalizePredBody (consts : AssocList ZsConstInfo) (params : List ZsParam)
    (body : ZsExpr) : ZsExpr :=
  let paramRename : AssocList ZsExpr :=
    (List.zip (List.range params.length) params).map fun (idx, p) =>
      (p.name, .ident s!"__p{idx}" {})
  let constFold : AssocList ZsExpr :=
    consts.foldl
      (fun acc (cname, ci) =>
        if params.any (fun p => p.name == cname) then acc
        else
          match evalPureConstVal? consts 64 ci.value with
          | some (.word w) => assocSet acc cname (.intLit w.toNat "" {})
          | some (.bool b) => assocSet acc cname (.boolLit b {})
          | none => acc)
      paramRename
  substZsExpr body constFold

private def predsEquivalent
    (constsA : AssocList ZsConstInfo) (piA : ZsPredInfo)
    (constsB : AssocList ZsConstInfo) (piB : ZsPredInfo) : Bool :=
  piA.params.length == piB.params.length &&
  (List.zip piA.params piB.params).all (fun (p1, p2) => predParamPhysName p1 == predParamPhysName p2) &&
  alphaNormalizePredBody constsA piA.params piA.body ==
    alphaNormalizePredBody constsB piB.params piB.body

private def extContractsEquivalent (cA cB : ZsFnContract) : Bool :=
  cA.isExt && cB.isExt &&
  cA.params.length == cB.params.length &&
  cA.paramPhysTypes == cB.paramPhysTypes &&
  cA.retPhysType == cB.retPhysType &&
  (let pMap : AssocList ZsExpr :=
     (List.zip (List.range cA.params.length) cB.params).map fun (i, p) => (p.name, .ident s!"__p{i}" {})
   let pMapA : AssocList ZsExpr :=
     (List.zip (List.range cA.params.length) cA.params).map fun (i, p) => (p.name, .ident s!"__p{i}" {})
   let rMapA := assocSet pMapA (cA.retName.getD "__ret") (.ident "__ret" {})
   let rMapB := assocSet pMap (cB.retName.getD "__ret") (.ident "__ret" {})
   cA.preconditions.map (fun e => substZsExpr e pMapA) ==
     cB.preconditions.map (fun e => substZsExpr e pMap) &&
   cA.postconditions.map (fun e => substZsExpr e rMapA) ==
     cB.postconditions.map (fun e => substZsExpr e rMapB))

/-- Analyzes `prog` against topologically ordered, already-analyzed imported `.zs` modules
    `deps = [(modName, stem, depChecked), ...]`. Enforces cross-module collision checks,
    coalesces diamond/shared identical pure `const`/`pred`/`ext fn` declarations, checks
    `CALL_PRECOND` and memory-effect assumptions across imported boundaries, and extracts
    proof obligations exclusively for `prog`'s own local functions. -/
def analyzeProgramWithImports
    (prog : ZsProgram)
    (deps : List (String × String × CheckedZsProgram) := [])
    (localSourceLabel : Option String := none) : Except String CheckedZsProgram := do
  let mut initState : SemaState := {}
  let mut origins : AssocList String := []
  let mut originsConsts : AssocList (String × AssocList ZsConstInfo) := []
  let mut linkedImportedDecls : List ZsTopDecl := []
  let mut importedSummaries : List ImportedZsModule := []

  for (depModName, depStem, depChecked) in deps do
    if !importedSummaries.any (fun m => m.moduleName == depModName) then
      importedSummaries := importedSummaries ++ [{
        moduleName := depModName
        stem := depStem
        sourceLabel := depChecked.sourceLabel
        decls := depChecked.program.decls
        consts := depChecked.consts
        mems := depChecked.mems
        preds := depChecked.preds
        fnContracts := depChecked.fnContracts
      }]

    -- Merge dependency declarations in exact declaration order
    for d in depChecked.localProgram.decls do
      match d with
      | .constDecl cname _ _ _ =>
          if let some ciNew := assocFind? depChecked.consts cname then
            let ciTagged := { ciNew with sourceFile := ciNew.sourceFile.orElse (fun _ => depChecked.sourceLabel) }
            if let some prevMod := assocFind? origins cname then
              if let some ciPrev := assocFind? initState.consts cname then
                let (_, prevDepConsts) := (assocFind? originsConsts cname).getD (prevMod, initState.consts)
                let sameVal :=
                  match evalPureConstVal? prevDepConsts 64 ciPrev.value,
                        evalPureConstVal? depChecked.consts 64 ciTagged.value with
                  | some v1, some v2 => v1 == v2
                  | _, _ => ciPrev.value == ciTagged.value
                if ciPrev.ty != ciTagged.ty || !sameVal then
                  throw s!"Semantic error: Conflicting cross-module 'const {cname}' definitions between '{prevMod}' and '{depModName}'"
              else
                throw s!"Semantic error: Cross-module symbol collision on '{cname}' between '{prevMod}' and '{depModName}'"
            else
              origins := assocSet origins cname depModName
              originsConsts := assocSet originsConsts cname (depModName, depChecked.consts)
              initState := { initState with consts := assocSet initState.consts cname ciTagged }
              linkedImportedDecls := linkedImportedDecls ++ [d]

      | .structDecl name fields _ =>
          if let some prev := assocFind? origins name then
            throw s!"Semantic error: Cross-module struct collision on '{name}' between '{prev}' and '{depModName}'"
          origins := assocSet origins name depModName
          initState := { initState with layouts := assocSet initState.layouts name fields }
          linkedImportedDecls := linkedImportedDecls ++ [d]

      | .memDecl mname _ _ _ =>
          if let some prevMod := assocFind? origins mname then
            throw s!"Semantic error: Cross-module memory collision on 'mem {mname}' between '{prevMod}' and '{depModName}'"
          if let some miNew := assocFind? depChecked.mems mname then
            let miTagged := { miNew with sourceFile := miNew.sourceFile.orElse (fun _ => depChecked.sourceLabel) }
            origins := assocSet origins mname depModName
            initState := { initState with mems := assocSet initState.mems mname miTagged }
            linkedImportedDecls := linkedImportedDecls ++ [d]

      | .predDecl pname _ _ _ =>
          if let some piNew := assocFind? depChecked.preds pname then
            if let some prevMod := assocFind? origins pname then
              if let some piPrev := assocFind? initState.preds pname then
                let (_, prevDepConsts) := (assocFind? originsConsts pname).getD (prevMod, initState.consts)
                if !predsEquivalent prevDepConsts piPrev depChecked.consts piNew then
                  throw s!"Semantic error: Conflicting cross-module 'pred {pname}' definitions between '{prevMod}' and '{depModName}'"
              else
                throw s!"Semantic error: Cross-module symbol collision on '{pname}' between '{prevMod}' and '{depModName}'"
            else
              origins := assocSet origins pname depModName
              originsConsts := assocSet originsConsts pname (depModName, depChecked.consts)
              initState := { initState with preds := assocSet initState.preds pname piNew }
              linkedImportedDecls := linkedImportedDecls ++ [d]

      | .extFnDecl ename _ _ _ _ =>
          if let some fcNew := assocFind? depChecked.fnContracts ename then
            let fcImp : ZsFnContract :=
              { fcNew with
                isImported := true
                obligations := []
                sourceFile := fcNew.sourceFile.orElse (fun _ => depChecked.sourceLabel) }
            if let some prevMod := assocFind? origins ename then
              if let some fcPrev := assocFind? initState.contracts ename then
                if !extContractsEquivalent fcPrev fcImp then
                  throw s!"Semantic error: Conflicting cross-module 'ext fn {ename}' declarations between '{prevMod}' and '{depModName}'"
              else
                throw s!"Semantic error: Cross-module symbol collision on '{ename}' between '{prevMod}' and '{depModName}'"
            else
              origins := assocSet origins ename depModName
              initState := {
                initState with
                fns := assocSet initState.fns ename d
                contracts := assocSet initState.contracts ename fcImp
              }
              linkedImportedDecls := linkedImportedDecls ++ [d]

      | .fnDecl fname _ _ _ _ _ =>
          if let some prevMod := assocFind? origins fname then
            throw s!"Semantic error: Cross-module function collision on 'fn {fname}' between '{prevMod}' and '{depModName}'"
          if let some fcNew := assocFind? depChecked.fnContracts fname then
            let fcImp : ZsFnContract :=
              { fcNew with
                isImported := true
                obligations := []
                sourceFile := fcNew.sourceFile.orElse (fun _ => depChecked.sourceLabel) }
            origins := assocSet origins fname depModName
            initState := {
              initState with
              fns := assocSet initState.fns fname d
              contracts := assocSet initState.contracts fname fcImp
            }
            linkedImportedDecls := linkedImportedDecls ++ [d]

  let initConstEnv : AssocList ZsTypeExpr := initState.consts.map (fun (k, ci) => (k, ci.ty))
  let initPredNames : List String := assocKeys initState.preds

  let act : SemaM CheckedZsProgram := do
    collectTopDecls prog origins localSourceLabel
    checkConsts prog initConstEnv localSourceLabel
    checkPreds prog initPredNames
    buildFnHeaders prog localSourceLabel
    computeImpureFns
    for d in prog.decls do
      match d with
      | .fnDecl name params _ _ body sp => checkFnBody name params body sp
      | _ => pure ()
    let st ← get
    let linkedProg : ZsProgram :=
      { imports := prog.imports
        decls := linkedImportedDecls ++ prog.decls }
    return {
      program := linkedProg
      localProgram := prog
      consts := st.consts
      mems := st.mems
      layouts := st.layouts
      preds := st.preds
      fnContracts := st.contracts
      importedModules := importedSummaries
      sourceLabel := localSourceLabel
    }
  let (checked, _) ← act.run initState
  return checked

def analyzeProgram (prog : ZsProgram) : Except String CheckedZsProgram :=
  analyzeProgramWithImports prog [] none

def parseAndAnalyze (source : String) : Except String CheckedZsProgram := do
  let prog ← parseProgram source
  if !prog.imports.isEmpty then
    let firstImp := prog.imports.head!
    throw s!"Semantic error at {firstImp.span}: Module imports '{firstImp.moduleName}' — resolve imports on disk via multi-file build or analyzeProgramWithImports"
  analyzeProgram prog

/- =========================================================================
   Verified `Zensin.ModuleIR` Lowering (`lowerToModuleIR`)
   ========================================================================= -/

instance : Inhabited Zensin.PhysType := ⟨.u64⟩
instance : Inhabited Zensin.Expr := ⟨.wordLit 0#64⟩
instance : Inhabited Zensin.SurfaceExpr := ⟨.wordLit 0#64⟩
instance : Inhabited Zensin.SurfaceStmt := ⟨.skip⟩

partial def lowerPhysType : ZsTypeExpr → Zensin.PhysType
  | .named "u8" _ _ => .u8
  | .named "bytes" _ _ => .ptr .constU8
  | .named "mut_bytes" _ _ => .ptr .u8
  | .named "bool" _ _ => .bool
  | .named _ _ _ => .u64
  | .refTy (.named "Type" _ _) _ => .u64
  | .refTy (.fnTy ps ret _) _ => .fnPtr (ps.map lowerPhysType) (ret.map lowerPhysType)
  | .refTy target _ => .ptr (lowerPhysType target)
  | .fnTy ps ret _ => .fnPtr (ps.map lowerPhysType) (ret.map lowerPhysType)

private def buildTypeIdTable (checked : CheckedZsProgram) : AssocList Nat :=
  let base : AssocList Nat := [("u64", 1), ("Word", 1), ("bool", 2)]
  let (tbl, _) :=
    checked.preds.foldl
      (fun (acc, nextId) (pName, _) => (assocSet acc pName nextId, nextId + 1))
      (base, 3)
  tbl

private def mapBinOp? : String → Option Zensin.BinOp
  | "+"  => some .add
  | "-"  => some .sub
  | "*"  => some .mul
  | "/"  => some .div
  | "%"  => some .mod
  | "&"  => some .bitAnd
  | "|"  => some .bitOr
  | "^"  => some .bitXor
  | "<<" => some .shl
  | ">>" => some .shr
  | "==" => some .eq
  | "!=" => some .ne
  | "<"  => some .lt
  | "<=" => some .le
  | "&&" => some .logAnd
  | "||" => some .logOr
  | _    => none

/-- Lowers pure `const` and `pred` expressions directly into Core `Zensin.Expr`. -/
partial def lowerPureCoreExpr (checked : CheckedZsProgram) (typeIds : AssocList Nat)
    (constNames : List String) (e : ZsExpr) : Zensin.Expr :=
  match e with
  | .intLit val _ _ => .wordLit (BitVec.ofNat 64 val)
  | .boolLit b _ => .boolLit b
  | .ident name _ =>
      if constNames.contains name then .constVar name else .var name
  | .unary "#" operand _ =>
      match operand with
      | .ident name _ =>
          if let some tid := assocFind? typeIds name then
            .wordLit (BitVec.ofNat 64 tid)
          else if assocContains checked.fnContracts name then
            .fnRef name
          else
            .refVar name
      | .index (.ident r _) idx _ field =>
          .refMem r (lowerPureCoreExpr checked typeIds constNames (slotIndex checked r idx field))
      | _ => .wordLit 0#64
  | .unary "@" operand _ => .deref (lowerPureCoreExpr checked typeIds constNames operand)
  | .unary "-" operand _ => .unary .neg (lowerPureCoreExpr checked typeIds constNames operand)
  | .unary "~" operand _ => .unary .bitNot (lowerPureCoreExpr checked typeIds constNames operand)
  | .unary "!" operand _ => .unary .logNot (lowerPureCoreExpr checked typeIds constNames operand)
  | .unary _ operand _ => lowerPureCoreExpr checked typeIds constNames operand
  | .binary ">" l r _ =>
      .binary .lt (lowerPureCoreExpr checked typeIds constNames r)
                  (lowerPureCoreExpr checked typeIds constNames l)
  | .binary ">=" l r _ =>
      .binary .le (lowerPureCoreExpr checked typeIds constNames r)
                  (lowerPureCoreExpr checked typeIds constNames l)
  | .binary op l r _ =>
      let bop := (mapBinOp? op).getD .add
      .binary bop (lowerPureCoreExpr checked typeIds constNames l)
                  (lowerPureCoreExpr checked typeIds constNames r)
  | .index (.ident r _) idx _ field =>
      let load := Zensin.Expr.memLoad r (lowerPureCoreExpr checked typeIds constNames (slotIndex checked r idx field))
      if (assocFind? checked.mems r).any (·.isByte) then .binary .bitAnd load (.wordLit 255#64) else load
  | .index _ _ _ _ => .wordLit 0#64
  | .call (.ident cname _) args _ =>
      .predCall cname (args.map (lowerPureCoreExpr checked typeIds constNames))
  | .call _ _ _ => .wordLit 0#64

/-- Infers physical `Zensin.PhysType` of an expression inside function `fc`. -/
partial def exprPhysType (checked : CheckedZsProgram) (typeIds : AssocList Nat)
    (fc : ZsFnContract) (e : ZsExpr) : Zensin.PhysType :=
  match e with
  | .intLit _ _ _ => .u64
  | .boolLit _ _ => .bool
  | .ident name _ =>
      if let some lt := assocFind? fc.localPhysTypes name then lowerPhysType lt
      else if let some ci := assocFind? checked.consts name then lowerPhysType ci.ty
      else .u64
  | .unary "!" _ _ => .bool
  | .unary "-" _ _ | .unary "~" _ _ => .u64
  | .unary "#" operand _ =>
      match operand with
      | .ident name _ =>
          if assocContains typeIds name then .u64
          else if let some targetFc := assocFind? checked.fnContracts name then
            .fnPtr (targetFc.paramPhysTypes.map lowerPhysType) (targetFc.retPhysType.map lowerPhysType)
          else
            .ptr (exprPhysType checked typeIds fc operand)
      | .index (.ident r _) _ _ _ =>
          let elemTy := match assocFind? checked.mems r with
            | some m => lowerPhysType m.elemType
            | none => .u64
          .ptr elemTy
      | _ => .ptr .u64
  | .unary "@" operand _ =>
      match exprPhysType checked typeIds fc operand with
      | .ptr inner => inner
      | _ => .u64
  | .unary _ _ _ => .u64
  | .binary op _ _ _ =>
      if isComparisonOp op || op == "&&" || op == "||" then .bool else .u64
  | .index (.ident r _) _ _ _ =>
      match assocFind? checked.mems r with
      | some m => if m.isByte then .u64 else lowerPhysType m.elemType
      | none => .u64
  | .index _ _ _ _ => .u64
  | .call (.ident cname _) _ _ =>
      if assocContains checked.preds cname then .bool
      else match assocFind? checked.fnContracts cname with
        | some targetFc => (targetFc.retPhysType.map lowerPhysType).getD .u64
        | none => .u64
  | .call (.unary "@" ptrOp _) _ _ =>
      match exprPhysType checked typeIds fc ptrOp with
      | .fnPtr _ (some rt) => rt
      | _ => .u64
  | .call _ _ _ => .u64

/-- Lowers a function-body `ZsExpr` into `Zensin.SurfaceExpr`, preserving strict
    left-to-right call evaluation order (including on `>` and `>=`). -/
partial def lowerFnSurfaceExpr (checked : CheckedZsProgram) (typeIds : AssocList Nat)
    (fc : ZsFnContract) (e : ZsExpr) : Zensin.SurfaceExpr :=
  match e with
  | .intLit val _ _ => .wordLit (BitVec.ofNat 64 val)
  | .boolLit b _ => .boolLit b
  | .ident name _ =>
      if let some lt := assocFind? fc.localPhysTypes name then
        .var name (lowerPhysType lt)
      else if let some ci := assocFind? checked.consts name then
        .constVar name (lowerPhysType ci.ty)
      else
        .var name .u64
  | .unary "#" operand _ =>
      match operand with
      | .ident name _ =>
          if let some tid := assocFind? typeIds name then
            .wordLit (BitVec.ofNat 64 tid)
          else if let some targetFc := assocFind? checked.fnContracts name then
            .fnRef name (targetFc.paramPhysTypes.map lowerPhysType)
                        (targetFc.retPhysType.map lowerPhysType)
          else
            .refVar name (exprPhysType checked typeIds fc operand)
      | .index (.ident r _) idx _ field =>
          let elemTy := match assocFind? checked.mems r with
            | some m => lowerPhysType m.elemType
            | none => .u64
          .refMem r (lowerFnSurfaceExpr checked typeIds fc (slotIndex checked r idx field)) elemTy
      | _ => .wordLit 0#64
  | .unary "@" operand _ =>
      let valTy := exprPhysType checked typeIds fc e
      .deref (lowerFnSurfaceExpr checked typeIds fc operand) valTy
  | .unary "-" operand _ => .unary .neg (lowerFnSurfaceExpr checked typeIds fc operand)
  | .unary "~" operand _ => .unary .bitNot (lowerFnSurfaceExpr checked typeIds fc operand)
  | .unary "!" operand _ => .unary .logNot (lowerFnSurfaceExpr checked typeIds fc operand)
  | .unary _ operand _ => lowerFnSurfaceExpr checked typeIds fc operand
  | .binary ">" l r _ =>
      let sL := lowerFnSurfaceExpr checked typeIds fc l
      let sR := lowerFnSurfaceExpr checked typeIds fc r
      if sL.hasCall || sR.hasCall then
        .unary .logNot (.binary .le sL sR)
      else
        .binary .lt sR sL
  | .binary ">=" l r _ =>
      let sL := lowerFnSurfaceExpr checked typeIds fc l
      let sR := lowerFnSurfaceExpr checked typeIds fc r
      if sL.hasCall || sR.hasCall then
        .unary .logNot (.binary .lt sL sR)
      else
        .binary .le sR sL
  | .binary op l r _ =>
      let bop := (mapBinOp? op).getD .add
      .binary bop (lowerFnSurfaceExpr checked typeIds fc l)
                  (lowerFnSurfaceExpr checked typeIds fc r)
  | .index (.ident r _) idx _ field =>
      let elemTy := match assocFind? checked.mems r with
        | some m => lowerPhysType m.elemType
        | none => .u64
      let load := Zensin.SurfaceExpr.memLoad r (lowerFnSurfaceExpr checked typeIds fc (slotIndex checked r idx field)) elemTy
      if elemTy == .u8 then .binary .bitAnd load (.wordLit 255#64) else load
  | .index _ _ _ _ => .wordLit 0#64
  | .call (.ident cname _) args _ =>
      let sArgs := args.map (lowerFnSurfaceExpr checked typeIds fc)
      if assocContains checked.preds cname then
        .predCall cname sArgs
      else
        let retTy := match assocFind? checked.fnContracts cname with
          | some targetFc => (targetFc.retPhysType.map lowerPhysType).getD .u64
          | none => .u64
        .call retTy (.direct cname) sArgs
  | .call (.unary "@" ptrOp _) args _ =>
      let sPtr := lowerFnSurfaceExpr checked typeIds fc ptrOp
      let ptrTy := exprPhysType checked typeIds fc ptrOp
      let retTy := match ptrTy with | .fnPtr _ (some rt) => rt | _ => .u64
      .call retTy (.indirect sPtr ptrTy) (args.map (lowerFnSurfaceExpr checked typeIds fc))
  | .call _ _ _ => .wordLit 0#64

private def lowerCallCallee (checked : CheckedZsProgram) (typeIds : AssocList Nat)
    (fc : ZsFnContract) (callE : ZsExpr) : Option (Option Zensin.PhysType × Zensin.SurfaceCallee × List Zensin.SurfaceExpr) :=
  match callE with
  | .call (.ident cname _) args _ =>
      let retTy := match assocFind? checked.fnContracts cname with
        | some tfc => tfc.retPhysType.map lowerPhysType
        | none => none
      some (retTy, .direct cname, args.map (lowerFnSurfaceExpr checked typeIds fc))
  | .call (.unary "@" ptrOp _) args _ =>
      let ptrTy := exprPhysType checked typeIds fc ptrOp
      let retTy := match ptrTy with | .fnPtr _ rOpt => rOpt | _ => none
      let sPtr := lowerFnSurfaceExpr checked typeIds fc ptrOp
      some (retTy, .indirect sPtr ptrTy, args.map (lowerFnSurfaceExpr checked typeIds fc))
  | _ => none

private def withLineMarker (line : Nat) (st : Zensin.SurfaceStmt) : List Zensin.SurfaceStmt :=
  if line > 0 then [.srcLine line, st] else [st]

partial def lowerFnStmts (checked : CheckedZsProgram) (typeIds : AssocList Nat)
    (fc : ZsFnContract) (stmts : List ZsStmt) : Zensin.SurfaceStmt :=
  let loweredList : List Zensin.SurfaceStmt :=
    stmts.foldl
      (fun acc st =>
        match st with
        | .letStmt name _ initOpt sp =>
            let ty := match assocFind? fc.localPhysTypes name with
              | some lt => lowerPhysType lt
              | none => .u64
            let sInit : Zensin.SurfaceExpr :=
              match initOpt with
              | some initE => lowerFnSurfaceExpr checked typeIds fc initE
              | none =>
                  match ty with
                  | .bool => .boolLit false
                  | _ => .wordLit 0#64
            acc ++ withLineMarker sp.line (.letBind name sInit ty)
        | .assignStmt target value sp =>
            let sVal := lowerFnSurfaceExpr checked typeIds fc value
            match target with
            | .ident name _ =>
                acc ++ withLineMarker sp.line (.assignVar name sVal)
            | .index (.ident r _) idx _ field =>
                let sIdx := lowerFnSurfaceExpr checked typeIds fc (slotIndex checked r idx field)
                acc ++ withLineMarker sp.line (.storeMem r sIdx sVal)
            | .unary "@" ptrOp _ =>
                let sPtr := lowerFnSurfaceExpr checked typeIds fc ptrOp
                let ptrTy := exprPhysType checked typeIds fc ptrOp
                acc ++ withLineMarker sp.line (.storeDeref sPtr ptrTy sVal)
            | _ => acc
        | .mustStmt expr _ _ sp =>
            if expr == .boolLit false {} then
              acc ++ withLineMarker sp.line (.must (.boolLit false))
            else
              -- Proven `must(...)` gates erase to 0 instructions (emit no orphan `#line`)
              acc ++ [.must (lowerFnSurfaceExpr checked typeIds fc expr)]
        | .ifStmt cond tB eB sp =>
            let sCond := lowerFnSurfaceExpr checked typeIds fc cond
            let sThen := lowerFnStmts checked typeIds fc tB
            let sElse := lowerFnStmts checked typeIds fc eB
            acc ++ withLineMarker sp.line (.ite sCond sThen sElse)
        | .whileStmt cond _ body sp =>
            let sCond := lowerFnSurfaceExpr checked typeIds fc cond
            let sBody := lowerFnStmts checked typeIds fc body
            acc ++ withLineMarker sp.line (.whileLoop sCond sBody)
        | .returnStmt valOpt sp =>
            let sOpt := valOpt.map (lowerFnSurfaceExpr checked typeIds fc)
            acc ++ withLineMarker sp.line (.ret sOpt)
        | .exprStmt callE sp =>
            match lowerCallCallee checked typeIds fc callE with
            | some (rTy, cal, sArgs) =>
                acc ++ withLineMarker sp.line (.exprCall rTy cal sArgs)
            | none => acc)
      []
  Zensin.SurfaceStmt.ofList loweredList

/-- Lowers a semantically verified `CheckedZsProgram` directly into `Zensin.ModuleIR`
    for Freestanding C11 compilation via `Zensin.CompileC.emitVerifiedC11`. -/
def lowerToModuleIR (checked : CheckedZsProgram) : Zensin.ModuleIR :=
  let typeIds := buildTypeIdTable checked
  let constNames := assocKeys checked.consts
  let constDecls : List Zensin.ConstDecl :=
    checked.consts.map fun (_, ci) =>
      { name := ci.name
        ty := lowerPhysType ci.ty
        value := lowerPureCoreExpr checked typeIds constNames ci.value
        line := ci.span.line
        sourceFile := ci.sourceFile }
  let memDecls : List Zensin.MemDecl :=
    checked.mems.map fun (_, mi) =>
      { name := mi.name
        size := BitVec.ofNat 64 mi.capacity
        elemType := lowerPhysType mi.elemType
        line := mi.span.line
        sourceFile := mi.sourceFile }
  let predDecls : List Zensin.PredDecl :=
    checked.preds.map fun (_, pi) =>
      let pIR : List Zensin.ParamIR :=
        pi.params.map fun p =>
          let pTy := match p.typeAnn with
            | some (.named "bool" _ _) => Zensin.PhysType.bool
            | some t => lowerPhysType t
            | none => Zensin.PhysType.u64
          { name := p.name, ty := pTy }
      { name := pi.name
        params := pIR
        body := lowerPureCoreExpr checked typeIds constNames pi.body }
  let extDecls : List Zensin.ExtFnDecl :=
    checked.program.decls.filterMap fun d =>
      match d with
      | .extFnDecl name _ _ _ _ =>
          match assocFind? checked.fnContracts name with
          | some fc =>
              let pIR : List Zensin.ParamIR :=
                (List.zip fc.params fc.paramPhysTypes).map fun (p, pt) =>
                  { name := p.name, ty := lowerPhysType pt }
              let preOpt :=
                if fc.preconditions.isEmpty then none
                else some (lowerPureCoreExpr checked typeIds constNames (conjunctExprs fc.preconditions fc.span))
              let postOpt :=
                if fc.postconditions.isEmpty then none
                else some (lowerPureCoreExpr checked typeIds constNames (conjunctExprs fc.postconditions fc.span))
              some {
                name := fc.name
                params := pIR
                retName := fc.retName.orElse (fun _ => fc.retPhysType.map (fun _ => "__ret"))
                retType := fc.retPhysType.map lowerPhysType
                preCond := preOpt
                postCond := postOpt
                buffers := fc.paramPhysTypes.zipIdx.filterMap fun (pt, pointer) =>
                  (byteView? pt).map fun (writable, count) => { pointer, count, writable }
              }
          | none => none
      | _ => none
  let fnDecls : List Zensin.FnIR :=
    checked.program.decls.filterMap fun d =>
      match d with
      | .fnDecl name _ _ _ body sp =>
          match assocFind? checked.fnContracts name with
          | some fc =>
              let pIR : List Zensin.ParamIR :=
                (List.zip fc.params fc.paramPhysTypes).map fun (p, pt) =>
                  { name := p.name, ty := lowerPhysType pt }
              let surfBody := lowerFnStmts checked typeIds fc body
              let (anfBody, _) := Zensin.anfStmtOpt 0 surfBody
              some {
                name := fc.name
                params := pIR
                retName := fc.retName
                retType := fc.retPhysType.map lowerPhysType
                body := anfBody
                line := sp.line
                sourceFile := fc.sourceFile
              }
          | none => none
      | _ => none
  { consts := constDecls
    mems := memDecls
    preds := predDecls
    extFns := extDecls
    fns := fnDecls }

end Zensin.Frontend
