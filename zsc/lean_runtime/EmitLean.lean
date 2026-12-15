/- Lean-Hosted Formal Model (`Gen/<Module>.lean`) and Kernel Verification Gate
   (`Gate/<Module>Gate.lean`) Emitter for Zensin (`Zs-0`).

   Generates:
   1. `build/lean/Gen/<Module>.lean`: Pure `BitVec 64` `abbrev` defs, stateful `MemState` /
      `MemRef` / `ExecStep` / `ExtEnv` transitions, `-- @zs-span` source maps, `<ob>_Prop`
      verification obligations, and `structure ProofSuite : Prop`.
   2. `build/lean/Gate/<Module>Gate.lean`: `zs_discharge` / `zs_discharge_or` obligation
      proofs, `verified_module`, and compile-time `Zensin.AxiomAudit.cliAuditGate`. -/

import Zensin.Sema

namespace Zensin.Frontend

private def builtinTypeTag? : String → Option Nat
  | "u64"  => some 1
  | "Word" => some 1
  | "bool" => some 2
  | "Type" => some 3
  | _      => none

private def hexLower (n : Nat) : String :=
  (String.ofList (Nat.toDigits 16 n)).toLower

private def fmtBitVec64 (n : Nat) : String :=
  if n >= 16 then s!"(0x{hexLower n}#64)" else s!"({n}#64)"

private def applyUnaryStr (op inner : String) : String :=
  if op == "-" then s!"(-{inner})"
  else if op == "~" then s!"(~~~{inner})"
  else if op == "!" then s!"(!{inner})"
  else inner

private def applyBinaryStr (op l r : String) : String :=
  if op == ">" then s!"({r} < {l})"
  else if op == ">=" then s!"({r} <= {l})"
  else
    let leanOp :=
      match op with
      | "+"  => "+"
      | "-"  => "-"
      | "*"  => "*"
      | "/"  => "/"
      | "%"  => "%"
      | "&"  => "&&&"
      | "|"  => "|||"
      | "^"  => "^^^"
      | "<<" => "<<<"
      | ">>" => ">>>"
      | "==" => "=="
      | "!=" => "!="
      | "<"  => "<"
      | "<=" => "<="
      | "&&" => "&&"
      | "||" => "||"
      | _    => op
    s!"({l} {leanOp} {r})"

/- =========================================================================
   Type & Pure Expression Rendering (`leanType`, `execType`, `emitPureExpr`)
   ========================================================================= -/

partial def paramPhys (checked : CheckedZsProgram) (tOpt : Option ZsTypeExpr) : ZsTypeExpr :=
  match tOpt with
  | none => u64ZsType
  | some (.named name _ _) =>
      match assocFind? checked.preds name with
      | some pred =>
          let firstAnn := match pred.params.head? with | some p => p.typeAnn | none => none
          paramPhys checked firstAnn
      | none => tOpt.getD u64ZsType
  | some t => t

partial def leanType (checked : CheckedZsProgram) (tOpt : Option ZsTypeExpr) : String :=
  match tOpt with
  | none => "Unit"
  | some (.named name _ _) =>
      if name == "u64" || name == "Word" then "Word"
      else if name == "bool" then "Bool"
      else if name == "Type" then "Nat"
      else if assocContains checked.preds name then
        leanType checked (some (paramPhys checked tOpt))
      else "Word"
  | some (.refTy (.fnTy ps ret _) _) =>
      let pts :=
        if ps.isEmpty then "Unit"
        else String.intercalate " → " (ps.map (fun pt => leanType checked (some pt)))
      let rt := leanType checked ret
      s!"({pts} → {rt})"
  | some (.refTy target _) =>
      leanType checked (some target)
  | some (.fnTy _ _ _) => "Word"

partial def execType (checked : CheckedZsProgram) (tOpt : Option ZsTypeExpr) : String :=
  match tOpt with
  | some (.named "bytes" _ _) => "ByteSlice"
  | some (.named "mut_bytes" _ _) => "MutByteSlice"
  | none => "Unit"
  | some (.named name _ _) =>
      if name == "u64" || name == "Word" then "Word"
      else if name == "bool" then "Bool"
      else if name == "Type" then "Nat"
      else if assocContains checked.preds name then
        execType checked (some (paramPhys checked tOpt))
      else "Word"
  | some (.refTy (.fnTy ps ret _) _) =>
      let pts := "MemState" :: ps.map (fun pt => execType checked (some (paramPhys checked (some pt))))
      let rt :=
        match ret with
        | some r => execType checked (some (paramPhys checked (some r)))
        | none => "Unit"
      let dom := String.intercalate " → " pts
      s!"({dom} → Option ({rt} × MemState))"
  | some (.refTy target _) =>
      let inner := execType checked (some (paramPhys checked (some target)))
      s!"(MemRef MemState {inner})"
  | some (.fnTy _ _ _) => "Word"

partial def defaultExecVal (checked : CheckedZsProgram) (tOpt : Option ZsTypeExpr) : String :=
  match tOpt with
  | none => "()"
  | some (.named name _ _) =>
      if name == "bool" then "false"
      else if name == "Type" then "0"
      else if assocContains checked.preds name then
        defaultExecVal checked (some (paramPhys checked tOpt))
      else "(0#64)"
  | some (.refTy (.fnTy ps _ _) _) =>
      let nArgs := 1 + ps.length
      let underscores := String.intercalate " " (List.replicate nArgs "_")
      s!"(fun {underscores} => none)"
  | some (.refTy target _) =>
      let innerDef := defaultExecVal checked (some (paramPhys checked (some target)))
      s!"\{ get := fun _ => {innerDef}, set := fun m _ => m }"
  | some (.fnTy _ _ _) => "(0#64)"

private def renderLoad (checked : CheckedZsProgram) (name idx : String) : String :=
  let load := s!"(mem.{name} {idx})"
  if (assocFind? checked.mems name).any (·.isByte) then s!"({load} &&& (255#64))" else load

partial def emitPureExpr (checked : CheckedZsProgram) (expr : ZsExpr) : String :=
  match expr with
  | .intLit val _ _ => fmtBitVec64 val
  | .boolLit true _ => "true"
  | .boolLit false _ => "false"
  | .ident name _ => name
  | .unary op operand _ =>
      if op == "#" then
        match operand with
        | .ident name _ =>
            if let some tag := builtinTypeTag? name then toString tag
            else if assocContains checked.preds name then "10"
            else emitPureExpr checked operand
        | _ => emitPureExpr checked operand
      else if op == "@" then
        emitPureExpr checked operand
      else
        applyUnaryStr op (emitPureExpr checked operand)
  | .binary op l r _ =>
      applyBinaryStr op (emitPureExpr checked l) (emitPureExpr checked r)
  | .index (.ident mName _) idx _ field =>
      renderLoad checked mName (emitPureExpr checked (slotIndex checked mName idx field))
  | .index _ _ _ _ => "(0#64)"
  | .call (.ident cname _) args _ =>
      let argsS := String.intercalate " " (args.map (emitPureExpr checked))
      if argsS.isEmpty then s!"({cname})" else s!"({cname} {argsS})"
  | .call callee args _ =>
      let ptrS := emitPureExpr checked callee
      let argsS := String.intercalate " " (args.map (emitPureExpr checked))
      if argsS.isEmpty then s!"({ptrS})" else s!"({ptrS} {argsS})"

/- =========================================================================
   Control-Flow & Call-Graph Queries for Lean Spec Emission
   ========================================================================= -/

partial def branchAlwaysReturns (stmts : List ZsStmt) : Bool :=
  match stmts.getLast? with
  | none => false
  | some (.returnStmt _ _) => true
  | some (.mustStmt e _ _ _) => e == .boolLit false {}
  | some (.ifStmt _ tB eB _) =>
      !eB.isEmpty && branchAlwaysReturns tB && branchAlwaysReturns eB
  | some _ => false

partial def stmtsHaveWhile (stmts : List ZsStmt) : Bool :=
  stmts.any fun st =>
    match st with
    | .whileStmt _ _ _ _ => true
    | .ifStmt _ tB eB _ => stmtsHaveWhile tB || stmtsHaveWhile eB
    | _ => false

partial def stmtsNeedExecStep : List ZsStmt → Bool
  | [] => false
  | st :: rest =>
      let curNeeds :=
        match st with
        | .whileStmt _ _ _ _ => true
        | .ifStmt _ tB eB _ =>
            if stmtsNeedExecStep tB || stmtsNeedExecStep eB then true
            else if !rest.isEmpty then
              let isEarlyGuard := eB.isEmpty && branchAlwaysReturns tB
              let bothRet := !eB.isEmpty && branchAlwaysReturns tB && branchAlwaysReturns eB
              !isEarlyGuard && !bothRet
            else false
        | _ => false
      curNeeds || stmtsNeedExecStep rest

partial def assignedVarsInStmts (stmts : List ZsStmt) : List String :=
  stmts.foldl
    (fun acc st =>
      match st with
      | .assignStmt (.ident name _) _ _ => strSetAdd acc name
      | .ifStmt _ tB eB _ =>
          strSetUnion acc (strSetUnion (assignedVarsInStmts tB) (assignedVarsInStmts eB))
      | .whileStmt _ _ body _ =>
          strSetUnion acc (assignedVarsInStmts body)
      | _ => acc)
    []

partial def calledDirectFns (expr : ZsExpr) : List String :=
  match expr with
  | .intLit _ _ _ | .boolLit _ _ | .ident _ _ => []
  | .unary _ op _ => calledDirectFns op
  | .binary _ l r _ => strSetUnion (calledDirectFns l) (calledDirectFns r)
  | .index _ idx _ _ => calledDirectFns idx
  | .call callee args _ =>
      let base :=
        match callee with
        | .ident cname _ => [cname]
        | _ => calledDirectFns callee
      args.foldl (fun acc a => strSetUnion acc (calledDirectFns a)) base

partial def stmtsDirectCallees (stmts : List ZsStmt) : List String :=
  stmts.foldl
    (fun acc st =>
      match st with
      | .letStmt _ _ (some initE) _ => strSetUnion acc (calledDirectFns initE)
      | .assignStmt t v _ => strSetUnion acc (strSetUnion (calledDirectFns t) (calledDirectFns v))
      | .mustStmt e _ _ _ => strSetUnion acc (calledDirectFns e)
      | .exprStmt e _ => strSetUnion acc (calledDirectFns e)
      | .returnStmt (some v) _ => strSetUnion acc (calledDirectFns v)
      | .ifStmt cond tB eB _ =>
          strSetUnion acc
            (strSetUnion (calledDirectFns cond)
              (strSetUnion (stmtsDirectCallees tB) (stmtsDirectCallees eB)))
      | .whileStmt cond _ body _ =>
          strSetUnion acc (strSetUnion (calledDirectFns cond) (stmtsDirectCallees body))
      | _ => acc)
    []

partial def calledOrRefFns (checked : CheckedZsProgram) (expr : ZsExpr) : List String :=
  match expr with
  | .intLit _ _ _ | .boolLit _ _ | .ident _ _ => []
  | .unary op operand _ =>
      let base :=
        match op, operand with
        | "#", .ident name _ =>
            if assocContains checked.fnContracts name then [name] else []
        | _, _ => []
      strSetUnion base (calledOrRefFns checked operand)
  | .binary _ l r _ => strSetUnion (calledOrRefFns checked l) (calledOrRefFns checked r)
  | .index _ idx _ _ => calledOrRefFns checked idx
  | .call callee args _ =>
      let base :=
        match callee with
        | .ident cname _ => [cname]
        | _ => calledOrRefFns checked callee
      args.foldl (fun acc a => strSetUnion acc (calledOrRefFns checked a)) base

partial def stmtsCalleesOrFnRefs (checked : CheckedZsProgram) (stmts : List ZsStmt) : List String :=
  stmts.foldl
    (fun acc st =>
      match st with
      | .letStmt _ _ (some initE) _ => strSetUnion acc (calledOrRefFns checked initE)
      | .assignStmt t v _ => strSetUnion acc (strSetUnion (calledOrRefFns checked t) (calledOrRefFns checked v))
      | .mustStmt e _ _ _ => strSetUnion acc (calledOrRefFns checked e)
      | .exprStmt e _ => strSetUnion acc (calledOrRefFns checked e)
      | .returnStmt (some v) _ => strSetUnion acc (calledOrRefFns checked v)
      | .ifStmt cond tB eB _ =>
          strSetUnion acc
            (strSetUnion (calledOrRefFns checked cond)
              (strSetUnion (stmtsCalleesOrFnRefs checked tB) (stmtsCalleesOrFnRefs checked eB)))
      | .whileStmt cond _ body _ =>
          strSetUnion acc (strSetUnion (calledOrRefFns checked cond) (stmtsCalleesOrFnRefs checked body))
      | _ => acc)
    []

private def programUsesRefs (checked : CheckedZsProgram) : Bool :=
  checked.fnContracts.any fun (_, c) =>
    c.paramPhysTypes.any (fun pt => match pt with | .refTy _ _ => true | _ => false) ||
    (match c.retPhysType with | some (.refTy _ _) => true | _ => false) ||
    c.localPhysTypes.any (fun (_, lt) => match lt with | .refTy _ _ => true | _ => false)

/- =========================================================================
   Pure Function & Stateful Transition Emission
   ========================================================================= -/

private def padSpaces (indent : Nat) : String :=
  String.ofList (List.replicate (indent * 2) ' ')

partial def tryEmitPureStmts (checked : CheckedZsProgram) (stmts : List ZsStmt)
    (indent : Nat) : Option String :=
  let pad := padSpaces indent
  match stmts with
  | [] => some s!"{pad}()"
  | (.mustStmt expr _ _ _) :: rest =>
      if expr == .boolLit false {} then none
      else tryEmitPureStmts checked rest indent
  | (.letStmt name typeAnn (some initE) _) :: rest =>
      match typeAnn with
      | some (.refTy _ _) => none
      | _ =>
          match tryEmitPureStmts checked rest indent with
          | some restS => some s!"{pad}let {name} := {emitPureExpr checked initE}\n{restS}"
          | none => none
  | (.returnStmt valOpt _) :: _ =>
      match valOpt with
      | none => some s!"{pad}()"
      | some v => some s!"{pad}{emitPureExpr checked v}"
  | (.ifStmt cond thenB elseB _) :: rest =>
      if !elseB.isEmpty && rest.isEmpty then
        match tryEmitPureStmts checked thenB (indent + 1),
              tryEmitPureStmts checked elseB (indent + 1) with
        | some tS, some eS =>
            some s!"{pad}if {emitPureExpr checked cond} = true then\n{tS}\n{pad}else\n{eS}"
        | _, _ => none
      else if elseB.isEmpty && !rest.isEmpty && branchAlwaysReturns thenB then
        match tryEmitPureStmts checked thenB (indent + 1),
              tryEmitPureStmts checked rest (indent + 1) with
        | some tS, some eS =>
            some s!"{pad}if {emitPureExpr checked cond} = true then\n{tS}\n{pad}else\n{eS}"
        | _, _ => none
      else none
  | _ => none

def tryEmitPureFn (checked : CheckedZsProgram) (emittedPureFns : List String)
    (fnName : String) (params : List ZsParam) (body : List ZsStmt)
    (c : ZsFnContract) : Option String :=
  if !c.readsMem.isEmpty || !c.writesMem.isEmpty ||
     !c.referencedLocals.isEmpty || !c.indirectCalls.isEmpty then
    none
  else if c.paramPhysTypes.any (fun pt => match pt with | .refTy _ _ => true | _ => false) then
    none
  else if (match c.retPhysType with | some (.refTy _ _) => true | _ => false) then
    none
  else if stmtsHaveWhile body then
    none
  else
    let callees := stmtsDirectCallees body
    if callees.any (fun cal => !emittedPureFns.contains cal) then
      none
    else
      match tryEmitPureStmts checked body 1 with
      | none => none
      | some bodyS =>
          let paramsS :=
            String.intercalate " "
              ((List.zip params c.paramPhysTypes).map fun (p, pt) =>
                s!"({p.name} : {leanType checked (some pt)})")
          let retS := leanType checked c.retPhysType
          let header :=
            if paramsS.isEmpty then s!"abbrev {fnName} : {retS} :="
            else s!"abbrev {fnName} {paramsS} : {retS} :="
          some s!"{header}\n{bodyS}"

private structure ExecEmitCtx where
  checked        : CheckedZsProgram
  emittedPureFns : List String
  fuelFns        : List String
  extFns         : List String
  curRefLocals   : List String
  curFnHasFuel   : Bool
  curFnHasExt    : Bool

private abbrev ExecEmitM := StateM Nat

private def freshId (prefixName : String) : ExecEmitM String := do
  let n ← get
  set (n + 1)
  return s!"__{prefixName}_{n}"

private partial def exprHasStatefulCall (ctx : ExecEmitCtx) (expr : ZsExpr) : Bool :=
  match expr with
  | .intLit _ _ _ | .boolLit _ _ | .ident _ _ => false
  | .unary _ op _ => exprHasStatefulCall ctx op
  | .binary _ l r _ => exprHasStatefulCall ctx l || exprHasStatefulCall ctx r
  | .index _ idx _ _ => exprHasStatefulCall ctx idx
  | .call (.ident cname _) args _ =>
      if !ctx.emittedPureFns.contains cname && !assocContains ctx.checked.preds cname then
        true
      else
        args.any (exprHasStatefulCall ctx)
  | .call _ _ _ => true

private def renderMemRef (checked : CheckedZsProgram) (region idx : String) : String :=
  let proj := if (assocFind? checked.mems region).any (·.isByte) then "slice" else "ref"
  s!"(MemState.{proj}_{region} {idx})"

private partial def emitExecSyncExpr (ctx : ExecEmitCtx) (expr : ZsExpr) : String :=
  match expr with
  | .intLit val _ _ => fmtBitVec64 val
  | .boolLit true _ => "true"
  | .boolLit false _ => "false"
  | .ident name _ =>
      if ctx.curRefLocals.contains name then s!"({name}_ref.get mem)" else name
  | .unary op operand _ =>
      if op == "#" then
        match operand with
        | .index (.ident mName _) idx _ field =>
            renderMemRef ctx.checked mName (emitExecSyncExpr ctx (slotIndex ctx.checked mName idx field))
        | .ident name _ =>
            if let some tag := builtinTypeTag? name then toString tag
            else if assocContains ctx.checked.preds name then "10"
            else if ctx.curRefLocals.contains name then s!"{name}_ref"
            else if let some fc := assocFind? ctx.checked.fnContracts name then
              let nParams := fc.paramPhysTypes.length
              let pNames := (List.range nParams).map (fun i => s!"__a{i}")
              let pBinders :=
                String.intercalate " "
                  ((List.zip (List.range nParams) fc.paramPhysTypes).map fun (i, pt) =>
                    s!"(__a{i} : {execType ctx.checked (some pt)})")
              let argsJoin := if pNames.isEmpty then "" else " " ++ String.intercalate " " pNames
              let headB := if pBinders.isEmpty then "(m : MemState)" else s!"(m : MemState) {pBinders}"
              if ctx.emittedPureFns.contains name then
                s!"(fun {headB} => some ({name}{argsJoin}, m))"
              else
                let extArg := if ctx.extFns.contains name then " ext" else ""
                let fuelArg := if ctx.fuelFns.contains name then " 1024" else ""
                s!"(fun {headB} => {name}{extArg} m{argsJoin}{fuelArg})"
            else "(0#64)"
        | _ => "(0#64)"
      else if op == "@" then
        let ptrS := emitExecSyncExpr ctx operand
        s!"(({ptrS}).get mem)"
      else
        applyUnaryStr op (emitExecSyncExpr ctx operand)
  | .binary op l r _ =>
      applyBinaryStr op (emitExecSyncExpr ctx l) (emitExecSyncExpr ctx r)
  | .index (.ident mName _) idx _ field =>
      renderLoad ctx.checked mName (emitExecSyncExpr ctx (slotIndex ctx.checked mName idx field))
  | .index _ _ _ _ => "(0#64)"
  | .call (.ident cname _) args _ =>
      let argsS := String.intercalate " " (args.map (emitExecSyncExpr ctx))
      if argsS.isEmpty then s!"({cname})" else s!"({cname} {argsS})"
  | .call _ _ _ => "(0#64)"

mutual
private partial def emitExecExpr (ctx : ExecEmitCtx) (expr : ZsExpr) (indent : Nat)
    (fuelVar : String) (cont : String → Nat → ExecEmitM String) : ExecEmitM String := do
  if !exprHasStatefulCall ctx expr then
    cont (emitExecSyncExpr ctx expr) indent
  else
    match expr with
    | .unary op operand _ =>
        if op == "#" then
          match operand with
          | .index (.ident arr _) idx _ field =>
              emitExecExpr ctx (slotIndex ctx.checked arr idx field) indent fuelVar fun idxS ind =>
                cont (renderMemRef ctx.checked arr idxS) ind
          | _ => cont (emitExecSyncExpr ctx expr) indent
        else
          emitExecExpr ctx operand indent fuelVar fun innerS ind => do
            let applied := if op == "@" then s!"(({innerS}).get mem)" else applyUnaryStr op innerS
            cont applied ind
    | .binary "&&" left right _ =>
        emitExecExpr ctx left indent fuelVar fun lS ind1 => do
          let p := padSpaces ind1
          let rBranch ← emitExecExpr ctx right (ind1 + 1) fuelVar cont
          let fBranch ← cont "false" (ind1 + 1)
          return s!"{p}if {lS} = true then\n{rBranch}\n{p}else\n{fBranch}"
    | .binary "||" left right _ =>
        emitExecExpr ctx left indent fuelVar fun lS ind1 => do
          let p := padSpaces ind1
          let tBranch ← cont "true" (ind1 + 1)
          let rBranch ← emitExecExpr ctx right (ind1 + 1) fuelVar cont
          return s!"{p}if {lS} = true then\n{tBranch}\n{p}else\n{rBranch}"
    | .binary op left right _ =>
        emitExecExpr ctx left indent fuelVar fun lS ind1 =>
          emitExecExpr ctx right ind1 fuelVar fun rS ind2 =>
            cont (applyBinaryStr op lS rS) ind2
    | .index (.ident arr _) idx _ field =>
        emitExecExpr ctx (slotIndex ctx.checked arr idx field) indent fuelVar fun idxS ind =>
          cont (renderLoad ctx.checked arr idxS) ind
    | .call _ args _ =>
        emitExecArgs ctx args [] indent fuelVar fun argStrs indArgs =>
          emitExecCallSite ctx expr argStrs indArgs fuelVar cont
    | _ =>
        cont (emitExecSyncExpr ctx expr) indent

private partial def emitExecArgs (ctx : ExecEmitCtx) (remaining : List ZsExpr)
    (acc : List String) (indent : Nat) (fuelVar : String)
    (cont : List String → Nat → ExecEmitM String) : ExecEmitM String := do
  match remaining with
  | [] => cont acc indent
  | head :: tail =>
      emitExecExpr ctx head indent fuelVar fun hS ind1 =>
        emitExecArgs ctx tail (acc ++ [hS]) ind1 fuelVar cont

private partial def emitExecCallSite (ctx : ExecEmitCtx) (expr : ZsExpr)
    (argStrs : List String) (indent : Nat) (fuelVar : String)
    (cont : String → Nat → ExecEmitM String) : ExecEmitM String := do
  let pad := padSpaces indent
  let argsS := if argStrs.isEmpty then "" else " " ++ String.intercalate " " argStrs
  match expr with
  | .call (.ident cname _) _ _ =>
      if ctx.emittedPureFns.contains cname || assocContains ctx.checked.preds cname then
        cont s!"({cname}{argsS})" indent
      else
        let some fc := assocFind? ctx.checked.fnContracts cname
          | cont "(0#64)" indent
        let resPat ← if fc.retPhysType.isNone then pure "()" else freshId "res"
        let resVal := if fc.retPhysType.isNone then "()" else resPat
        if fc.isExt then
          let extArgs := (List.zip fc.paramPhysTypes argStrs).map fun (pt, arg) =>
            match byteView? pt with
            | some (writable, i) =>
                let view := s!"({arg} {argStrs[i]!})"
                if writable then view else s!"{view}.toByteSlice"
            | none => arg
          let argsS := if extArgs.isEmpty then "" else " " ++ String.intercalate " " extArgs
          let nextS ← cont resVal indent
          return s!"{pad}let ({resPat}, mem) := ext.{cname} mem{argsS}\n{nextS}"
        else
          let extArg := if ctx.extFns.contains cname then " ext" else ""
          let fuelArg :=
            if ctx.fuelFns.contains cname && ctx.curFnHasFuel then s!" {fuelVar}"
            else if ctx.fuelFns.contains cname then " 1024"
            else ""
          let callS := s!"{cname}{extArg} mem{argsS}{fuelArg}"
          let nextS ← cont resVal (indent + 1)
          return String.intercalate "\n"
            [ s!"{pad}match {callS} with"
            , s!"{pad}| none => none"
            , s!"{pad}| some ({resPat}, mem) =>"
            , nextS ]
  | .call callee _ _ =>
      let calleeExpr :=
        match callee with
        | .unary "@" op _ => op
        | _ => callee
      emitExecExpr ctx calleeExpr indent fuelVar fun fnPtrS indP => do
        let p2 := padSpaces indP
        let tmpRes ← freshId "ires"
        let nextS ← cont tmpRes (indP + 1)
        return String.intercalate "\n"
          [ s!"{p2}match ({fnPtrS}) mem{argsS} with"
          , s!"{p2}| none => none"
          , s!"{p2}| some ({tmpRes}, mem) =>"
          , nextS ]
  | _ => cont "(0#64)" indent
end

private def stateTupleType (checked : CheckedZsProgram)
    (carried : List (String × Option ZsTypeExpr)) : String :=
  let tys := "MemState" :: carried.map (fun (_, vt) => execType checked vt)
  match tys with
  | [single] => single
  | _ => "(" ++ String.intercalate " × " tys ++ ")"

private def stateTupleExpr (carried : List (String × Option ZsTypeExpr)) : String :=
  let names := "mem" :: carried.map (·.1)
  match names with
  | [single] => single
  | _ => "(" ++ String.intercalate ", " names ++ ")"

mutual
private partial def emitExecStmts (ctx : ExecEmitCtx) (stmts : List ZsStmt)
    (c : ZsFnContract) (inScope : List (String × Option ZsTypeExpr))
    (retPair : String) (indent : Nat) (fuelVar : String)
    (onFallthrough : Nat → String) : ExecEmitM String := do
  let pad := padSpaces indent
  match stmts with
  | [] => return onFallthrough indent
  | first :: rest =>
      match first with
      | .mustStmt expr _ _ _ =>
          if expr == .boolLit false {} then
            return s!"{pad}none"
          else
            emitExecExpr ctx expr indent fuelVar fun condS ind => do
              let p := padSpaces ind
              let nextS ← emitExecStmts ctx rest c inScope retPair ind fuelVar onFallthrough
              return s!"{p}if !({condS} = true) then none else\n{nextS}"

      | .letStmt name typeAnn initOpt _ =>
          let fallbackPt :=
            match typeAnn with
            | some t => paramPhys ctx.checked (some t)
            | none => u64ZsType
          let pt := (assocFind? c.localPhysTypes name).getD fallbackPt
          let lt := execType ctx.checked (some pt)
          let bindLet (valS : String) (ind : Nat) : ExecEmitM String := do
            let p := padSpaces ind
            if ctx.curRefLocals.contains name then
              let cellV := s!"{name}_cell"
              let refV := s!"{name}_ref"
              let nextS ← emitExecStmts ctx rest c inScope retPair ind fuelVar onFallthrough
              return String.intercalate "\n"
                [ s!"{p}let {cellV} : Nat := mem._next_cell"
                , s!"{p}let {refV} : MemRef MemState {lt} :="
                , s!"{p}  \{ get := fun m => m._cells {cellV}"
                , s!"{p}  , set := fun m v => \{ m with _cells := fun k => if k == {cellV} then v else m._cells k } }"
                , s!"{p}let mem : MemState := \{ ({refV}.set mem {valS}) with _next_cell := {cellV} + 1 }"
                , nextS ]
            else
              let newScope := inScope ++ [(name, some pt)]
              let nextS ← emitExecStmts ctx rest c newScope retPair ind fuelVar onFallthrough
              return s!"{p}let {name} : {lt} := {valS}\n{nextS}"
          match initOpt with
          | none => bindLet (defaultExecVal ctx.checked (some pt)) indent
          | some initE => emitExecExpr ctx initE indent fuelVar bindLet

      | .assignStmt (.ident tgtName _) value _ =>
          let pt := (assocFind? c.localPhysTypes tgtName).getD u64ZsType
          let lt := execType ctx.checked (some pt)
          emitExecExpr ctx value indent fuelVar fun valS ind => do
            let p := padSpaces ind
            let headLine :=
              if ctx.curRefLocals.contains tgtName then
                s!"{p}let mem : MemState := {tgtName}_ref.set mem {valS}"
              else
                s!"{p}let {tgtName} : {lt} := {valS}"
            let nextS ← emitExecStmts ctx rest c inScope retPair ind fuelVar onFallthrough
            return s!"{headLine}\n{nextS}"

      | .assignStmt (.index (.ident arrName _) idxE _ field) value _ =>
          emitExecExpr ctx (slotIndex ctx.checked arrName idxE field) indent fuelVar fun idxS ind1 =>
            emitExecExpr ctx value ind1 fuelVar fun valS ind2 => do
              let p := padSpaces ind2
              let nextS ← emitExecStmts ctx rest c inScope retPair ind2 fuelVar onFallthrough
              return s!"{p}let mem : MemState := mem.set_{arrName} {idxS} {valS}\n{nextS}"

      | .assignStmt (.unary "@" ptrOp _) value _ =>
          emitExecExpr ctx ptrOp indent fuelVar fun ptrS ind1 =>
            emitExecExpr ctx value ind1 fuelVar fun valS ind2 => do
              let p := padSpaces ind2
              let nextS ← emitExecStmts ctx rest c inScope retPair ind2 fuelVar onFallthrough
              return s!"{p}let mem : MemState := ({ptrS}).set mem {valS}\n{nextS}"

      | .assignStmt _ _ _ => return onFallthrough indent

      | .exprStmt expr _ =>
          emitExecExpr ctx expr indent fuelVar fun _ ind =>
            emitExecStmts ctx rest c inScope retPair ind fuelVar onFallthrough

      | .returnStmt valOpt _ =>
          match valOpt with
          | none => return s!"{pad}some ((), mem)"
          | some v =>
              emitExecExpr ctx v indent fuelVar fun valS ind =>
                return s!"{padSpaces ind}some ({valS}, mem)"

      | .ifStmt cond thenB elseB _ =>
          if rest.isEmpty then
            emitExecExpr ctx cond indent fuelVar fun condS ind => do
              let p := padSpaces ind
              let tS ← emitExecStmts ctx thenB c inScope retPair (ind + 1) fuelVar onFallthrough
              let eS ← emitExecStmts ctx elseB c inScope retPair (ind + 1) fuelVar onFallthrough
              return s!"{p}if {condS} = true then\n{tS}\n{p}else\n{eS}"
          else if elseB.isEmpty && branchAlwaysReturns thenB then
            emitExecExpr ctx cond indent fuelVar fun condS ind => do
              let p := padSpaces ind
              let tS ← emitExecStmts ctx thenB c inScope retPair (ind + 1) fuelVar
                (fun iDead => s!"{padSpaces iDead}none")
              let eS ← emitExecStmts ctx rest c inScope retPair (ind + 1) fuelVar onFallthrough
              return s!"{p}if {condS} = true then\n{tS}\n{p}else\n{eS}"
          else if !elseB.isEmpty && branchAlwaysReturns thenB && branchAlwaysReturns elseB then
            emitExecExpr ctx cond indent fuelVar fun condS ind => do
              let p := padSpaces ind
              let tS ← emitExecStmts ctx thenB c inScope retPair (ind + 1) fuelVar
                (fun iDead => s!"{padSpaces iDead}none")
              let eS ← emitExecStmts ctx elseB c inScope retPair (ind + 1) fuelVar
                (fun iDead => s!"{padSpaces iDead}none")
              return s!"{p}if {condS} = true then\n{tS}\n{p}else\n{eS}"
          else
            let mutated := strSetUnion (assignedVarsInStmts thenB) (assignedVarsInStmts elseB)
            let carried := inScope.filter (fun (vn, _) => mutated.contains vn)
            let stateTy := stateTupleType ctx.checked carried
            let stateVal := stateTupleExpr carried
            emitExecExpr ctx cond indent fuelVar fun condS ind => do
              let p := padSpaces ind
              let stepK := fun iEnd => s!"{padSpaces iEnd}some (ExecStep.next {stateVal})"
              let thenS ← emitExecStmtsStep ctx thenB c inScope retPair stateTy (ind + 2) fuelVar stepK
              let elseS ← emitExecStmtsStep ctx elseB c inScope retPair stateTy (ind + 2) fuelVar stepK
              let restS ← emitExecStmts ctx rest c inScope retPair (ind + 1) fuelVar onFallthrough
              return String.intercalate "\n"
                [ s!"{p}match ("
                , s!"{p}  if {condS} = true then"
                , thenS
                , s!"{p}  else"
                , elseS
                , s!"{p}) with"
                , s!"{p}| none => none"
                , s!"{p}| some (ExecStep.done __ret) => some __ret"
                , s!"{p}| some (ExecStep.next {stateVal}) =>"
                , restS ]

      | .whileStmt cond _ body _ =>
          let loopFn ← freshId "loop"
          let nextFuel ← freshId "fuel"
          let mutated := assignedVarsInStmts body
          let carried := inScope.filter (fun (vn, _) => mutated.contains vn)
          let stateTy := stateTupleType ctx.checked carried
          let stateVal := stateTupleExpr carried
          let extParam := if ctx.curFnHasExt then ["(ext : ExtEnv)"] else []
          let extArgL := if ctx.curFnHasExt then ["ext"] else []
          let loopParams :=
            s!"({nextFuel}_in : Nat)" ::
            (extParam ++ ["(mem : MemState)"] ++
             carried.map (fun (vn, vt) => s!"({vn} : {execType ctx.checked vt})"))
          let loopArgsInit := String.intercalate " " (fuelVar :: (extArgL ++ ["mem"] ++ carried.map (·.1)))
          let loopArgsRec := String.intercalate " " (nextFuel :: (extArgL ++ ["mem"] ++ carried.map (·.1)))
          let stepK := fun iEnd => s!"{padSpaces iEnd}some (ExecStep.next {stateVal})"
          let bodyStepS ← emitExecStmtsStep ctx body c inScope retPair stateTy (indent + 4) nextFuel stepK
          let condCheckS ← emitExecExpr ctx cond (indent + 3) nextFuel fun condS indC => do
            let pc := padSpaces indC
            return String.intercalate "\n"
              [ s!"{pc}if {condS} = true then"
              , s!"{pc}  match ("
              , bodyStepS
              , s!"{pc}  ) with"
              , s!"{pc}  | none => none"
              , s!"{pc}  | some (ExecStep.done __ret) => some (ExecStep.done __ret)"
              , s!"{pc}  | some (ExecStep.next {stateVal}) => {loopFn} {loopArgsRec}"
              , s!"{pc}else"
              , s!"{pc}  some (ExecStep.next {stateVal})" ]
          let restS ← emitExecStmts ctx rest c inScope retPair (indent + 1) fuelVar onFallthrough
          return String.intercalate "\n"
            [ s!"{pad}let rec {loopFn} {String.intercalate " " loopParams} : Option (ExecStep {retPair} {stateTy}) :="
            , s!"{pad}  match {nextFuel}_in with"
            , s!"{pad}  | 0 => none"
            , s!"{pad}  | {nextFuel} + 1 =>"
            , condCheckS
            , s!"{pad}match {loopFn} {loopArgsInit} with"
            , s!"{pad}| none => none"
            , s!"{pad}| some (ExecStep.done __ret) => some __ret"
            , s!"{pad}| some (ExecStep.next {stateVal}) =>"
            , restS ]

private partial def emitExecStmtsStep (ctx : ExecEmitCtx) (stmts : List ZsStmt)
    (c : ZsFnContract) (inScope : List (String × Option ZsTypeExpr))
    (retPair outerStateTy : String) (indent : Nat) (fuelVar : String)
    (onFallthrough : Nat → String) : ExecEmitM String := do
  let pad := padSpaces indent
  match stmts with
  | [] => return onFallthrough indent
  | first :: rest =>
      match first with
      | .returnStmt valOpt _ =>
          match valOpt with
          | none => return s!"{pad}some (ExecStep.done ((), mem))"
          | some v =>
              emitExecExpr ctx v indent fuelVar fun valS ind =>
                return s!"{padSpaces ind}some (ExecStep.done ({valS}, mem))"

      | .mustStmt expr _ _ _ =>
          if expr == .boolLit false {} then
            return s!"{pad}none"
          else
            emitExecExpr ctx expr indent fuelVar fun condS ind => do
              let p := padSpaces ind
              let nextS ← emitExecStmtsStep ctx rest c inScope retPair outerStateTy ind fuelVar onFallthrough
              return s!"{p}if !({condS} = true) then none else\n{nextS}"

      | .letStmt name typeAnn initOpt _ =>
          let fallbackPt :=
            match typeAnn with
            | some t => paramPhys ctx.checked (some t)
            | none => u64ZsType
          let pt := (assocFind? c.localPhysTypes name).getD fallbackPt
          let lt := execType ctx.checked (some pt)
          let bindLet (valS : String) (ind : Nat) : ExecEmitM String := do
            let p := padSpaces ind
            if ctx.curRefLocals.contains name then
              let cellV := s!"{name}_cell"
              let refV := s!"{name}_ref"
              let nextS ← emitExecStmtsStep ctx rest c inScope retPair outerStateTy ind fuelVar onFallthrough
              return String.intercalate "\n"
                [ s!"{p}let {cellV} : Nat := mem._next_cell"
                , s!"{p}let {refV} : MemRef MemState {lt} :="
                , s!"{p}  \{ get := fun m => m._cells {cellV}"
                , s!"{p}  , set := fun m v => \{ m with _cells := fun k => if k == {cellV} then v else m._cells k } }"
                , s!"{p}let mem : MemState := \{ ({refV}.set mem {valS}) with _next_cell := {cellV} + 1 }"
                , nextS ]
            else
              let newScope := inScope ++ [(name, some pt)]
              let nextS ← emitExecStmtsStep ctx rest c newScope retPair outerStateTy ind fuelVar onFallthrough
              return s!"{p}let {name} : {lt} := {valS}\n{nextS}"
          match initOpt with
          | none => bindLet (defaultExecVal ctx.checked (some pt)) indent
          | some initE => emitExecExpr ctx initE indent fuelVar bindLet

      | .assignStmt (.ident tgtName _) value _ =>
          let pt := (assocFind? c.localPhysTypes tgtName).getD u64ZsType
          let lt := execType ctx.checked (some pt)
          emitExecExpr ctx value indent fuelVar fun valS ind => do
            let p := padSpaces ind
            let headLine :=
              if ctx.curRefLocals.contains tgtName then
                s!"{p}let mem : MemState := {tgtName}_ref.set mem {valS}"
              else
                s!"{p}let {tgtName} : {lt} := {valS}"
            let nextS ← emitExecStmtsStep ctx rest c inScope retPair outerStateTy ind fuelVar onFallthrough
            return s!"{headLine}\n{nextS}"

      | .assignStmt (.index (.ident arrName _) idxE _ field) value _ =>
          emitExecExpr ctx (slotIndex ctx.checked arrName idxE field) indent fuelVar fun idxS ind1 =>
            emitExecExpr ctx value ind1 fuelVar fun valS ind2 => do
              let p := padSpaces ind2
              let nextS ← emitExecStmtsStep ctx rest c inScope retPair outerStateTy ind2 fuelVar onFallthrough
              return s!"{p}let mem : MemState := mem.set_{arrName} {idxS} {valS}\n{nextS}"

      | .assignStmt (.unary "@" ptrOp _) value _ =>
          emitExecExpr ctx ptrOp indent fuelVar fun ptrS ind1 =>
            emitExecExpr ctx value ind1 fuelVar fun valS ind2 => do
              let p := padSpaces ind2
              let nextS ← emitExecStmtsStep ctx rest c inScope retPair outerStateTy ind2 fuelVar onFallthrough
              return s!"{p}let mem : MemState := ({ptrS}).set mem {valS}\n{nextS}"

      | .assignStmt _ _ _ => return onFallthrough indent

      | .exprStmt expr _ =>
          emitExecExpr ctx expr indent fuelVar fun _ ind =>
            emitExecStmtsStep ctx rest c inScope retPair outerStateTy ind fuelVar onFallthrough

      | .ifStmt cond thenB elseB _ =>
          if rest.isEmpty then
            emitExecExpr ctx cond indent fuelVar fun condS ind => do
              let p := padSpaces ind
              let tS ← emitExecStmtsStep ctx thenB c inScope retPair outerStateTy (ind + 1) fuelVar onFallthrough
              let eS ← emitExecStmtsStep ctx elseB c inScope retPair outerStateTy (ind + 1) fuelVar onFallthrough
              return s!"{p}if {condS} = true then\n{tS}\n{p}else\n{eS}"
          else if elseB.isEmpty && branchAlwaysReturns thenB then
            emitExecExpr ctx cond indent fuelVar fun condS ind => do
              let p := padSpaces ind
              let tS ← emitExecStmtsStep ctx thenB c inScope retPair outerStateTy (ind + 1) fuelVar
                (fun iDead => s!"{padSpaces iDead}none")
              let eS ← emitExecStmtsStep ctx rest c inScope retPair outerStateTy (ind + 1) fuelVar onFallthrough
              return s!"{p}if {condS} = true then\n{tS}\n{p}else\n{eS}"
          else
            let mutated := strSetUnion (assignedVarsInStmts thenB) (assignedVarsInStmts elseB)
            let carried := inScope.filter (fun (vn, _) => mutated.contains vn)
            let stateTy := stateTupleType ctx.checked carried
            let stateVal := stateTupleExpr carried
            emitExecExpr ctx cond indent fuelVar fun condS ind => do
              let p := padSpaces ind
              let stepK := fun iEnd => s!"{padSpaces iEnd}some (ExecStep.next {stateVal})"
              let thenS ← emitExecStmtsStep ctx thenB c inScope retPair stateTy (ind + 2) fuelVar stepK
              let elseS ← emitExecStmtsStep ctx elseB c inScope retPair stateTy (ind + 2) fuelVar stepK
              let restS ← emitExecStmtsStep ctx rest c inScope retPair outerStateTy (ind + 1) fuelVar onFallthrough
              return String.intercalate "\n"
                [ s!"{p}match ("
                , s!"{p}  if {condS} = true then"
                , thenS
                , s!"{p}  else"
                , elseS
                , s!"{p}) with"
                , s!"{p}| none => none"
                , s!"{p}| some (ExecStep.done __ret) => some (ExecStep.done __ret)"
                , s!"{p}| some (ExecStep.next {stateVal}) =>"
                , restS ]

      | .whileStmt cond _ body _ =>
          let loopFn ← freshId "loop"
          let nextFuel ← freshId "fuel"
          let mutated := assignedVarsInStmts body
          let carried := inScope.filter (fun (vn, _) => mutated.contains vn)
          let stateTy := stateTupleType ctx.checked carried
          let stateVal := stateTupleExpr carried
          let extParam := if ctx.curFnHasExt then ["(ext : ExtEnv)"] else []
          let extArgL := if ctx.curFnHasExt then ["ext"] else []
          let loopParams :=
            s!"({nextFuel}_in : Nat)" ::
            (extParam ++ ["(mem : MemState)"] ++
             carried.map (fun (vn, vt) => s!"({vn} : {execType ctx.checked vt})"))
          let loopArgsInit := String.intercalate " " (fuelVar :: (extArgL ++ ["mem"] ++ carried.map (·.1)))
          let loopArgsRec := String.intercalate " " (nextFuel :: (extArgL ++ ["mem"] ++ carried.map (·.1)))
          let stepK := fun iEnd => s!"{padSpaces iEnd}some (ExecStep.next {stateVal})"
          let bodyStepS ← emitExecStmtsStep ctx body c inScope retPair stateTy (indent + 4) nextFuel stepK
          let condCheckS ← emitExecExpr ctx cond (indent + 3) nextFuel fun condS indC => do
            let pc := padSpaces indC
            return String.intercalate "\n"
              [ s!"{pc}if {condS} = true then"
              , s!"{pc}  match ("
              , bodyStepS
              , s!"{pc}  ) with"
              , s!"{pc}  | none => none"
              , s!"{pc}  | some (ExecStep.done __ret) => some (ExecStep.done __ret)"
              , s!"{pc}  | some (ExecStep.next {stateVal}) => {loopFn} {loopArgsRec}"
              , s!"{pc}else"
              , s!"{pc}  some (ExecStep.next {stateVal})" ]
          let restS ← emitExecStmtsStep ctx rest c inScope retPair outerStateTy (indent + 1) fuelVar onFallthrough
          return String.intercalate "\n"
            [ s!"{pad}let rec {loopFn} {String.intercalate " " loopParams} : Option (ExecStep {retPair} {stateTy}) :="
            , s!"{pad}  match {nextFuel}_in with"
            , s!"{pad}  | 0 => none"
            , s!"{pad}  | {nextFuel} + 1 =>"
            , condCheckS
            , s!"{pad}match {loopFn} {loopArgsInit} with"
            , s!"{pad}| none => none"
            , s!"{pad}| some (ExecStep.done __ret) => some (ExecStep.done __ret)"
            , s!"{pad}| some (ExecStep.next {stateVal}) =>"
            , restS ]
end

private def emitStatefulFn (checked : CheckedZsProgram) (emittedPureFns fuelFns extFns : List String)
    (fnName : String) (params : List ZsParam) (body : List ZsStmt)
    (c : ZsFnContract) : String :=
  let hasFuel := fuelFns.contains fnName
  let hasExt := extFns.contains fnName
  let ctx : ExecEmitCtx :=
    { checked
      emittedPureFns
      fuelFns
      extFns
      curRefLocals := c.referencedLocals
      curFnHasFuel := hasFuel
      curFnHasExt := hasExt }
  let binders0 : List String :=
    (if hasExt then ["(ext : ExtEnv)"] else []) ++
    ["(mem : MemState)"] ++
    (List.zip params c.paramPhysTypes).map (fun (p, pt) =>
      s!"({p.name} : {execType checked (some pt)})") ++
    (if hasFuel then ["(fuel : Nat := 1024)"] else [])
  let retExec := execType checked c.retPhysType
  let retPair := s!"({retExec} × MemState)"
  let header := s!"def {fnName} {String.intercalate " " binders0} : Option {retPair} :="

  let (inScope, prefixLines) :=
    (List.zip params c.paramPhysTypes).foldl
      (fun (sc, pl) (p, pt) =>
        if c.referencedLocals.contains p.name then
          let cellV := s!"{p.name}_cell"
          let refV := s!"{p.name}_ref"
          let et := execType checked (some pt)
          let extra :=
            [ s!"  let {cellV} : Nat := mem._next_cell"
            , s!"  let {refV} : MemRef MemState {et} :="
            , s!"    \{ get := fun m => m._cells {cellV}"
            , s!"    , set := fun m v => \{ m with _cells := fun k => if k == {cellV} then v else m._cells k } }"
            , s!"  let mem : MemState := \{ ({refV}.set mem {p.name}) with _next_cell := {cellV} + 1 }" ]
          (sc, pl ++ extra)
        else
          (sc ++ [(p.name, some pt)], pl))
      ([], [])

  let topK (ind : Nat) : String :=
    let p := padSpaces ind
    if c.retPhysType.isNone then s!"{p}some ((), mem)" else s!"{p}none"

  let (bodyS, _) := (emitExecStmts ctx body c inScope retPair 1 "fuel" topK).run 0
  if prefixLines.isEmpty then
    s!"{header}\n{bodyS}"
  else
    String.intercalate "\n" ([header] ++ prefixLines ++ [bodyS])

/- =========================================================================
   Proof Obligation (`Prop`) Rendering
   ========================================================================= -/

private partial def exprUsesMem : ZsExpr → Bool
  | .index _ _ _ _ => true
  | .unary _ op _ => exprUsesMem op
  | .binary _ l r _ => exprUsesMem l || exprUsesMem r
  | .call _ args _ => args.any exprUsesMem
  | _ => false

private def obUsesMem (ob : ZsProofObligation) : Bool :=
  exprUsesMem ob.condition || ob.pathAssumptions.any exprUsesMem

private def sortStrings (xs : List String) : List String :=
  (xs.toArray.qsort (· < ·)).toList

private def emitObligationProp (checked : CheckedZsProgram) (emittedPureFns : List String)
    (ob : ZsProofObligation) (c : ZsFnContract) : String :=
  let rawNeeded :=
    ob.pathAssumptions.foldl (fun acc a => strSetUnion acc (freeIdents a)) (freeIdents ob.condition)
  let needed :=
    rawNeeded.filter fun idName =>
      !assocContains checked.consts idName &&
      !assocContains checked.preds idName &&
      !assocContains checked.fnContracts idName

  let memBinder : List String :=
    if (checked.mems.any (fun (m, _) => needed.contains m) || !c.readsMem.isEmpty) &&
       !checked.mems.isEmpty && obUsesMem ob then
      ["(mem : MemState)"]
    else
      []

  let rawCalled :=
    ob.pathAssumptions.foldl (fun acc a => strSetUnion acc (calledDirectFns a)) (calledDirectFns ob.condition)
  let fnBinders : List String :=
    (sortStrings rawCalled).filterMap fun fnSym =>
      if assocContains checked.fnContracts fnSym && !emittedPureFns.contains fnSym then
        match assocFind? checked.fnContracts fnSym with
        | some fc =>
            let dom := String.intercalate " → " (fc.paramPhysTypes.map (fun pt => leanType checked (some pt)))
            let cod := leanType checked fc.retPhysType
            let sig := if dom.isEmpty then cod else s!"{dom} → {cod}"
            some s!"({fnSym} : {sig})"
        | none => none
      else none

  let (orderedVars0, seen0) :=
    (List.zip c.params c.paramPhysTypes).foldl
      (fun (acc, seen) (p, pt) =>
        if needed.contains p.name then (acc ++ [(p.name, pt)], strSetAdd seen p.name)
        else (acc, seen))
      ([], [])
  let (orderedVars, _) :=
    c.localPhysTypes.foldl
      (fun (acc, seen) (vname, vt) =>
        if needed.contains vname && !seen.contains vname then
          (acc ++ [(vname, vt)], strSetAdd seen vname)
        else (acc, seen))
      (orderedVars0, seen0)

  let varBinders := orderedVars.map fun (vname, vt) => s!"({vname} : {leanType checked (some vt)})"
  let binders := memBinder ++ fnBinders ++ varBinders

  let emitProp (e : ZsExpr) : String := s!"({emitPureExpr checked e} = true)"
  let goal := if ob.condition == .boolLit false {} then "False" else emitProp ob.condition
  let arrowChain := String.intercalate " → " ((ob.pathAssumptions.map emitProp) ++ [goal])
  if binders.isEmpty then
    s!"abbrev {ob.id}_Prop : Prop :=\n  {arrowChain}"
  else
    s!"abbrev {ob.id}_Prop : Prop :=\n  ∀ {String.intercalate " " binders},\n    {arrowChain}"

/- =========================================================================
   Public `emitLeanSpec` (`Gen/<Module>.lean`) & `emitLeanGate` (`Gate/<Module>Gate.lean`)
   ========================================================================= -/

private def computeProgramMemFlags (checked : CheckedZsProgram) :
    (List String × List String × List String × List String × AssocList String × Bool × Bool × Bool) :=
  Id.run do
    let mut emittedPureFns : List String := []
    let mut statefulFns : List String := []
    let mut fuelFns : List String := []
    let mut extFns : List String :=
      checked.fnContracts.foldl
        (fun acc (nm, c) => if c.isExt then strSetAdd acc nm else acc)
        []
    let mut pureDefs : AssocList String := []

    for d in checked.program.decls do
      match d with
      | .fnDecl fnName params _ _ body _ =>
          if let some c := assocFind? checked.fnContracts fnName then
            match tryEmitPureFn checked emittedPureFns fnName params body c with
            | some pdef =>
                emittedPureFns := strSetAdd emittedPureFns fnName
                pureDefs := assocSet pureDefs fnName pdef
            | none =>
                statefulFns := strSetAdd statefulFns fnName
                if stmtsHaveWhile body then
                  fuelFns := strSetAdd fuelFns fnName
      | _ => pure ()

    let mut changed := true
    while changed do
      changed := false
      for d in checked.program.decls do
        match d with
        | .fnDecl fnName _ _ _ body _ =>
            if statefulFns.contains fnName && !fuelFns.contains fnName then
              let callees := stmtsDirectCallees body
              if callees.any (fun cal => fuelFns.contains cal) then
                fuelFns := strSetAdd fuelFns fnName
                changed := true
            if statefulFns.contains fnName && !extFns.contains fnName then
              let refs := stmtsCalleesOrFnRefs checked body
              if refs.any (fun cal => extFns.contains cal) then
                extFns := strSetAdd extFns fnName
                changed := true
        | _ => pure ()

    let hasLocalCells := checked.fnContracts.any (fun (_, c) => !c.referencedLocals.isEmpty)
    let hasExtFns := checked.fnContracts.any (fun (_, c) => c.isExt)
    let hasRefTypes := programUsesRefs checked
    let hasMemState :=
      !checked.mems.isEmpty || hasLocalCells || hasExtFns || hasRefTypes || !statefulFns.isEmpty
    return (emittedPureFns, statefulFns, fuelFns, extFns, pureDefs, hasLocalCells, hasExtFns, hasMemState)

partial def emitLeanSpec
    (checked : CheckedZsProgram)
    (moduleName : String := "ZsModule")
    (sourceLabel : Option String := none)
    (sourceSha256 : Option String := none) : String :=
  Id.run do
    let cleanLabel := sourceLabel.map (fun s => s.replace "\\" "/")
    let (emittedPureFns, statefulFns, fuelFns, extFns, pureDefs, hasLocalCells, hasExtFns, hasMemState) :=
      computeProgramMemFlags checked

    let needsExecStep :=
      checked.program.decls.any fun d =>
        match d with
        | .fnDecl fnName _ _ _ body _ =>
            statefulFns.contains fnName && stmtsNeedExecStep body
        | _ => false

    let mut lines : List String :=
      [ s!"/- Auto-generated Lean 4 formal model, stateful semantics, and proof obligations for `{moduleName}`."
      , "   Every `must(...)`, contract boundary, and UB-safety check in `.zs` becomes"
      , "   an explicit Lean 4 theorem obligation below. -/" ]

    if cleanLabel.isSome || sourceSha256.isSome then
      lines := lines ++ ["/- @generated by zsc — DO NOT EDIT"]
      if let some lbl := cleanLabel then
        lines := lines ++ [s!"   source : {lbl}"]
      if let some sha := sourceSha256 then
        lines := lines ++ [s!"   sha256 : {sha}"]
      lines := lines ++ ["-/"]

    if !checked.importedModules.isEmpty then
      for imp in checked.importedModules do
        lines := lines ++ [s!"import Gen.{imp.moduleName}"]

    lines := lines ++
      [ ""
      , s!"namespace {moduleName}"
      , ""
      , "set_option linter.unusedVariables false"
      , ""
      , "abbrev Word := BitVec 64"
      , "" ]

    if hasMemState then
      lines := lines ++
        [ "/-- First-class functional lens for Zs `#` / `@` references (`u64#`). -/"
        , "structure MemRef (M : Type) (α : Type) where"
        , "  get : M → α"
        , "  set : M → α → M"
        , "" ]

    if needsExecStep then
      lines := lines ++
        [ "/-- Structured control-flow outcome for join-points and fuel-bounded loops. -/"
        , "inductive ExecStep (R : Type) (S : Type) where"
        , "  | next : S → ExecStep R S"
        , "  | done : R → ExecStep R S"
        , "" ]

    for d in checked.program.decls do
      match d with
      | .constDecl cname _ val _ =>
          if let some ci := assocFind? checked.consts cname then
            let lt := leanType checked (some ci.ty)
            lines := lines ++ [s!"abbrev {cname} : {lt} := {emitPureExpr checked val}"]
      | _ => pure ()
    if !checked.consts.isEmpty then
      lines := lines ++ [""]

    if hasMemState then
      lines := lines ++
        [ "/-- Contiguous module memory state record. -/"
        , "structure MemState where" ]
      if checked.mems.isEmpty && !hasLocalCells then
        lines := lines ++ ["  _unit : Unit := ()"]
      for (_, m) in checked.mems do
        let et := leanType checked (some m.elemType)
        lines := lines ++ [s!"  {m.name} : Word → {et}"]
      if hasLocalCells then
        lines := lines ++
          [ "  _cells : Nat → Word := fun _ => (0#64)"
          , "  _next_cell : Nat := 0" ]
      lines := lines ++ [""]

      for (_, m) in checked.mems do
        let et := leanType checked (some m.elemType)
        lines := lines ++
          [ s!"@[simp] def MemState.set_{m.name} (m : MemState) (idx : Word) (val : {et}) : MemState :="
          , s!"  \{ m with {m.name} := fun i => if i == idx then val else m.{m.name} i }"
          , ""
          , s!"@[simp] def MemState.ref_{m.name} (idx : Word) : MemRef MemState {et} :="
          , s!"  \{ get := fun m => m.{m.name} idx, set := fun m v => m.set_{m.name} idx v }"
          , "" ]

      if checked.fnContracts.any (fun (_, fc) => fc.paramPhysTypes.any (fun t => (byteView? t).isSome)) then
        lines := lines ++
          [ "structure ByteSlice where"
          , "  get : MemState → Word → Option Word"
          , ""
          , "structure MutByteSlice extends ByteSlice where"
          , "  set : MemState → Word → Word → Option MemState"
          , "" ]
        for (_, m) in checked.mems do
          if m.isByte then
            lines := lines ++
              [ s!"def MemState.slice_{m.name} (off len : Word) : MutByteSlice :="
              , s!"  \{ get := fun m i => if i < len then some (m.{m.name} (off + i) &&& (255#64)) else none"
              , s!"    set := fun m i v => if i < len && v < 256 then some (m.set_{m.name} (off + i) v) else none }"
              , "" ]

      let totalHostFields :=
        checked.mems.length + (if hasLocalCells then 2 else if checked.mems.isEmpty then 1 else 0)
      for imp in checked.importedModules do
        let impProg : CheckedZsProgram :=
          { program := { decls := imp.decls }
            consts := imp.consts
            mems := imp.mems
            preds := imp.preds
            fnContracts := imp.fnContracts }
        let (_, _, _, _, _, impHasLocalCells, _, impHasMemState) := computeProgramMemFlags impProg
        if impHasMemState then
          let depMemTy := s!"Gen.{imp.moduleName}.MemState"
          if imp.mems.isEmpty && !impHasLocalCells then
            lines := lines ++
              [ s!"@[simp] def MemState.to{imp.moduleName} (_m : MemState) : {depMemTy} :="
              , "  { _unit := () }"
              , ""
              , s!"@[simp] def MemState.with{imp.moduleName} (m : MemState) (_sub : {depMemTy}) : MemState :="
              , "  m"
              , "" ]
          else
            let projAssigns :=
              imp.mems.map (fun (mn, _) => s!"{mn} := m.{mn}") ++
              (if impHasLocalCells then ["_cells := m._cells", "_next_cell := m._next_cell"] else [])
            let injAssigns :=
              imp.mems.map (fun (mn, _) => s!"{mn} := sub.{mn}") ++
              (if impHasLocalCells then ["_cells := sub._cells", "_next_cell := sub._next_cell"] else [])
            let injBody :=
              if injAssigns.length >= totalHostFields then
                s!"  \{ {String.intercalate ", " injAssigns} }"
              else
                s!"  \{ m with {String.intercalate ", " injAssigns} }"
            lines := lines ++
              [ s!"@[simp] def MemState.to{imp.moduleName} (m : MemState) : {depMemTy} :="
              , s!"  \{ {String.intercalate ", " projAssigns} }"
              , ""
              , s!"@[simp] def MemState.with{imp.moduleName} (m : MemState) (sub : {depMemTy}) : MemState :="
              , injBody
              , "" ]

    if hasExtFns then
      lines := lines ++
        [ "/-- External hardware / assembly hook environment (`ext fn` boundary). -/"
        , "structure ExtEnv where" ]
      for d in checked.program.decls do
        match d with
        | .extFnDecl ename _ _ _ _ =>
            if let some ec := assocFind? checked.fnContracts ename then
              let pts := "MemState" :: ec.paramPhysTypes.map (fun pt => execType checked (some pt))
              let rt := execType checked ec.retPhysType
              let dom := String.intercalate " → " pts
              lines := lines ++ [s!"  {ename} : {dom} → ({rt} × MemState)"]
        | _ => pure ()
      lines := lines ++ [""]

    for d in checked.program.decls do
      match d with
      | .predDecl pname params body _ =>
          let paramsS :=
            String.intercalate " "
              (params.map fun p =>
                s!"({p.name} : {leanType checked (some (paramPhys checked p.typeAnn))})")
          lines := lines ++
            [ s!"abbrev {pname} {paramsS} : Bool :="
            , s!"  {emitPureExpr checked body}"
            , "" ]
      | _ => pure ()

    for d in checked.program.decls do
      match d with
      | .fnDecl fnName params _ _ body sp =>
          let fnOptC := assocFind? checked.fnContracts fnName
          let fnSrcLbl :=
            (fnOptC.bind (·.sourceFile)).map (fun s => s.replace "\\" "/") |>.orElse (fun _ => cleanLabel)
          if let some lbl := fnSrcLbl then
            if sp.line > 0 then
              lines := lines ++ [s!"-- @zs-span {lbl}:{sp.line}:{sp.col} fn {fnName}"]
          if let some pdef := assocFind? pureDefs fnName then
            lines := lines ++ [pdef, ""]
          else if let some c := fnOptC then
            lines := lines ++
              [ emitStatefulFn checked emittedPureFns fuelFns extFns fnName params body c
              , "" ]
      | _ => pure ()

    let allObs : List ZsProofObligation :=
      checked.fnContracts.foldl (fun acc (_, c) => acc ++ c.obligations) []

    lines := lines ++
      [ "/- ========================================================================="
      , "   Extracted Proof Obligations (`must`, Preconditions, Postconditions, UB-Free)"
      , "   ========================================================================= -/"
      , "" ]

    for ob in allObs do
      if let some c := assocFind? checked.fnContracts ob.fnName then
        if let some lbl := cleanLabel then
          if ob.span.line > 0 then
            lines := lines ++ [s!"-- @zs-span {lbl}:{ob.span.line}:{ob.span.col} [{ob.kind}] {ob.id}"]
        lines := lines ++
          [ s!"/-- [{ob.kind}] at {ob.span}: {ob.description} -/"
          , emitObligationProp checked emittedPureFns ob c
          , "" ]

    lines := lines ++
      [ "/-- Complete module proof gate: every obligation must be inhabited without `sorry`. -/"
      , "structure ProofSuite : Prop where" ]
    if checked.importedModules.isEmpty && allObs.isEmpty then
      lines := lines ++ ["  trivial_gate : True"]
    else
      for imp in checked.importedModules do
        lines := lines ++ [s!"  dep_{imp.moduleName}_verified : Gen.{imp.moduleName}.ProofSuite"]
      for ob in allObs do
        lines := lines ++ [s!"  {ob.id}_holds : {ob.id}_Prop"]
    lines := lines ++ ["", s!"end {moduleName}"]
    return String.intercalate "\n" lines ++ "\n"

structure GateEmitOptions where
  specModule              : Option String := none
  gateModule              : Option String := none
  authoredProofImport     : Option String := none
  authoredProofNamespaces : List String := []
  extraProofModules       : List String := []
  sourceLabel             : Option String := none
  sourceSha256            : Option String := none

def emitLeanGate
    (checked : CheckedZsProgram)
    (moduleName : String)
    (opts : GateEmitOptions := {}) : String :=
  Id.run do
    let specMod := opts.specModule.getD s!"Gen.{moduleName}"
    let gateMod := opts.gateModule.getD s!"Gate.{moduleName}Gate"
    let cleanSrc :=
      match opts.sourceLabel with
      | some s => s.replace "\\" "/"
      | none => s!"{moduleName}.zs"

    let allObs : List ZsProofObligation :=
      checked.fnContracts.foldl (fun acc (_, c) => acc ++ c.obligations) []

    let mut candidateNs : List String := []
    for ns in opts.authoredProofNamespaces do
      if !ns.isEmpty && !candidateNs.contains ns then
        candidateNs := candidateNs ++ [ns]
    for defNs in [s!"Proofs.{moduleName}", s!"{moduleName}Proofs"] do
      if !candidateNs.contains defNs then
        candidateNs := candidateNs ++ [defNs]

    let mut lines : List String :=
      [ "/- @generated by zsc build — DO NOT EDIT"
      , s!"   source : {cleanSrc}" ]
    if let some sha := opts.sourceSha256 then
      lines := lines ++ [s!"   sha256 : {sha}"]
    lines := lines ++
      [ "-/"
      , "import Std.Tactic.BVDecide"
      , "import Zensin.Tactics"
      , "import Zensin.AxiomAudit"
      , s!"import {specMod}" ]

    for imp in checked.importedModules do
      let depGate := s!"Gate.{imp.moduleName}Gate"
      if depGate != gateMod then
        lines := lines ++ [s!"import {depGate}"]

    for depMod in opts.extraProofModules do
      if !depMod.isEmpty && some depMod != opts.authoredProofImport && depMod != specMod then
        lines := lines ++ [s!"import {depMod}"]
    if let some authImp := opts.authoredProofImport then
      lines := lines ++ [s!"import {authImp}"]

    lines := lines ++
      [ ""
      , s!"namespace {gateMod}"
      , s!"open {specMod}"
      , "open Zensin.Tactics"
      , ""
      , "set_option maxHeartbeats 800000"
      , "" ]

    for ob in allObs do
      if ob.span.line > 0 then
        lines := lines ++ [s!"-- @zs-span {cleanSrc}:{ob.span.line}:{ob.span.col} [{ob.kind}] {ob.id}"]
      lines := lines ++
        [ s!"/-- Discharges [{ob.kind}] ({ob.span}): {ob.description} -/"
        , s!"theorem {ob.id}_gate : {specMod}.{ob.id}_Prop := by" ]
      if opts.authoredProofImport.isSome then
        let candIdents :=
          (candidateNs.map (fun ns => s!"{ns}.{ob.id}_proof")) ++ [s!"{ob.id}_proof"]
        lines := lines ++ [s!"  zs_discharge_or {String.intercalate " " candIdents}"]
      else
        lines := lines ++ ["  zs_discharge"]
      lines := lines ++ [""]

    lines := lines ++ [s!"theorem verified_module : {specMod}.ProofSuite where"]
    if checked.importedModules.isEmpty && allObs.isEmpty then
      lines := lines ++ ["  trivial_gate := True.intro"]
    else
      for imp in checked.importedModules do
        lines := lines ++ [s!"  dep_{imp.moduleName}_verified := Gate.{imp.moduleName}Gate.verified_module"]
      for ob in allObs do
        lines := lines ++ [s!"  {ob.id}_holds := {ob.id}_gate"]
    lines := lines ++ [""]

    for depMod in opts.extraProofModules do
      if !depMod.isEmpty && some depMod != opts.authoredProofImport then
        lines := lines ++
          [ s!"#eval show Lean.Meta.MetaM Unit from do let _ ← Zensin.AxiomAudit.verifyModuleAxioms `{depMod} true; pure ()" ]

    let proofModArg :=
      match opts.authoredProofImport with
      | some authImp => s!"(some `{authImp})"
      | none => "none"
    lines := lines ++
      [ s!"#eval show Lean.Meta.MetaM Unit from Zensin.AxiomAudit.cliAuditGate ``verified_module {proofModArg} true"
      , ""
      , s!"end {gateMod}" ]
    return String.intercalate "\n" lines ++ "\n"

end Zensin.Frontend
