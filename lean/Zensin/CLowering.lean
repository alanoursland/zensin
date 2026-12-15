/- Executable Freestanding C11 Target IR, Lowering Pass (`compileModule`), and
   Direct C11 Translation-Unit Renderer (`emitVerifiedC11`, `emitVerifiedModuleC11`).

   All definitions here are proven sound in `Zensin.CompileC` (`compileExpr_correct`,
   `compileStmt_simulation`, `verified_c_compilation_sound`, `anf_c_left_to_right_sound`)
   and linked directly into the `lake exe zensin` compiler executable. -/

import Zensin.AST

namespace Zensin

/- =========================================================================
   Freestanding C11 Target IR (`CExpr`, `CCallee`, `CStmt`, `CFn`, `CModule`)
   ========================================================================= -/

/-- Pure (call-free) Freestanding C11 Target Expression AST.
    Because `CExpr` contains zero function calls, C11 unsequenced side-effect UB is
    structurally impossible; all calls execute at sequenced `CStmt.cCall` boundaries. -/
inductive CExpr where
  | u64Lit      (w : Word)
  | boolLit     (b : Bool)
  | var         (name : String)
  | tmp         (idx : Nat)
  | constVar    (name : String)
  | arrayIdx    (arr : String) (idx : CExpr)
  | addrOfVar   (name : String)                -- `(&x)`
  | addrOfArr   (arr : String) (idx : CExpr)   -- `(&arr[idx])`
  | fnAddr      (fnName : String)              -- `(&fn)`
  | deref       (ptr : CExpr)                  -- `(*ptr)`
  | neg64       (e : CExpr)                    -- `((uint64_t)(0ULL - e))`
  | bitNot64    (e : CExpr)                    -- `((uint64_t)(~e))`
  | logNot      (e : CExpr)                    -- `(!e)`
  | shlSafe64   (a sh : CExpr)                 -- `zs_shl64(a, sh)`
  | shrSafe64   (a sh : CExpr)                 -- `zs_shr64(a, sh)`
  | binOp       (op : BinOp) (lhs rhs : CExpr)
  | invalidExpr                                -- unreachable on verified programs
  deriving Repr

inductive CCallee where
  | direct   (fnName : String)
  | indirect (ptr : CExpr)
  deriving Repr

/-- Deterministic Freestanding C11 Target Statement AST (`must` and `pred` erased). -/
inductive CStmt where
  | cSkip
  | cLine       (line : Nat)
  | cSeq        (c1 c2 : CStmt)
  | cDeclAssign (name : String) (ty : PhysType) (rhs : CExpr)
  | cDeclTmp    (idx : Nat) (ty : PhysType) (rhs : CExpr)
  | cAssign     (name : String) (rhs : CExpr)
  | cAssignTmp  (idx : Nat) (rhs : CExpr)
  | cArrayStore (arr : String) (idx rhs : CExpr)
  | cDerefStore (ptr rhs : CExpr)
  | cCall       (dest : CallDest) (callee : CCallee) (args : List CExpr)
  | cIf         (cond : CExpr) (thenBr elseBr : CStmt)
  | cWhile      (cond : CExpr) (body : CStmt)
  | cReturn     (val : Option CExpr)
  | cUnreachable
  deriving Repr

structure CFn where
  name    : String
  params  : List ParamIR
  retType : Option PhysType
  body    : CStmt
  deriving Repr

/-- Compiled Freestanding C11 translation unit (`preds` and `must` completely erased). -/
structure CModule where
  consts : List (String × PhysType × CExpr) := []
  mems   : List MemDecl := []
  extFns : List ExtFnDecl := []
  fns    : List CFn := []
  deriving Repr

def CModule.findFn (cMod : CModule) (name : String) : Option CFn :=
  cMod.fns.find? (fun f => f.name == name)

def CModule.findExtFn (cMod : CModule) (name : String) : Option ExtFnDecl :=
  cMod.extFns.find? (fun f => f.name == name)

/- =========================================================================
   Verified Lowering Passes (`substCExpr`, `compileExpr`, `compileStmt`, `compileModule`)
   ========================================================================= -/

/-- Pure expression substitution used to inline `pred` calls at compile time so `pred`
    declarations emit zero C functions / symbols in the target object file. -/
def substCExpr (env : String → Option CExpr) : CExpr → CExpr
  | .u64Lit w => .u64Lit w
  | .boolLit b => .boolLit b
  | .var x =>
      match env x with
      | some ce => ce
      | none    => .invalidExpr
  | .tmp _ => .invalidExpr
  | .constVar c => .constVar c
  | .arrayIdx r idx => .arrayIdx r (substCExpr env idx)
  | .addrOfVar _ => .invalidExpr
  | .addrOfArr r idx => .addrOfArr r (substCExpr env idx)
  | .fnAddr f => .fnAddr f
  | .deref ptr => .deref (substCExpr env ptr)
  | .neg64 e => .neg64 (substCExpr env e)
  | .bitNot64 e => .bitNot64 (substCExpr env e)
  | .logNot e => .logNot (substCExpr env e)
  | .shlSafe64 a sh => .shlSafe64 (substCExpr env a) (substCExpr env sh)
  | .shrSafe64 a sh => .shrSafe64 (substCExpr env a) (substCExpr env sh)
  | .binOp op l r => .binOp op (substCExpr env l) (substCExpr env r)
  | .invalidExpr => .invalidExpr

mutual
def compileExprAux (pFuel : Nat) (mod : ModuleIR) : Expr → CExpr
  | .wordLit w => .u64Lit w
  | .boolLit b => .boolLit b
  | .var x => .var x
  | .tmp idx => .tmp idx
  | .constVar c => .constVar c
  | .memLoad r idx => .arrayIdx r (compileExprAux pFuel mod idx)
  | .refVar x => .addrOfVar x
  | .refMem r idx => .addrOfArr r (compileExprAux pFuel mod idx)
  | .fnRef fnName => .fnAddr fnName
  | .deref ptr => .deref (compileExprAux pFuel mod ptr)
  | .unary .neg e => .neg64 (compileExprAux pFuel mod e)
  | .unary .bitNot e => .bitNot64 (compileExprAux pFuel mod e)
  | .unary .logNot e => .logNot (compileExprAux pFuel mod e)
  | .binary .shl l r => .shlSafe64 (compileExprAux pFuel mod l) (compileExprAux pFuel mod r)
  | .binary .shr l r => .shrSafe64 (compileExprAux pFuel mod l) (compileExprAux pFuel mod r)
  | .binary op l r => .binOp op (compileExprAux pFuel mod l) (compileExprAux pFuel mod r)
  | .predCall pName args =>
      let cArgs := compileExprListAux pFuel mod args
      match pFuel, mod.findPred pName with
      | pFuel' + 1, some pDecl =>
          if pDecl.params.length == args.length then
            let pNames := pDecl.params.map (·.name)
            substCExpr (bindParamList pNames cArgs) (compileExprAux pFuel' mod pDecl.body)
          else
            .invalidExpr
      | _, _ => .invalidExpr
termination_by e => (pFuel, sizeOf e)

def compileExprListAux (pFuel : Nat) (mod : ModuleIR) : List Expr → List CExpr
  | [] => []
  | e :: es => compileExprAux pFuel mod e :: compileExprListAux pFuel mod es
termination_by es => (pFuel, sizeOf es)
end

def compileExpr (mod : ModuleIR) (e : Expr) : CExpr :=
  compileExprAux (mod.preds.length + 1) mod e

def compileExprList (mod : ModuleIR) (es : List Expr) : List CExpr :=
  compileExprListAux (mod.preds.length + 1) mod es

def compileCallee (mod : ModuleIR) : Callee → CCallee
  | .direct fnName => .direct fnName
  | .indirect ptrE => .indirect (compileExpr mod ptrE)

/-- Verified statement compiler from `Zs-0` `Stmt` to Freestanding C11 `CStmt`.
    Erases `must(...)` to `cSkip` (0 instructions) and `must(false)` to `cUnreachable`. -/
def compileStmt (mod : ModuleIR) : Stmt → CStmt
  | .skip => .cSkip
  | .srcLine line => .cLine line
  | .seq s1 s2 => .cSeq (compileStmt mod s1) (compileStmt mod s2)
  | .letBind x e ty => .cDeclAssign x ty (compileExpr mod e)
  | .letTmp idx e ty => .cDeclTmp idx ty (compileExpr mod e)
  | .assignVar x e => .cAssign x (compileExpr mod e)
  | .assignTmp idx e => .cAssignTmp idx (compileExpr mod e)
  | .storeMem r idx rhs => .cArrayStore r (compileExpr mod idx) (compileExpr mod rhs)
  | .storeDeref ptr rhs => .cDerefStore (compileExpr mod ptr) (compileExpr mod rhs)
  | .callStmt dest callee args =>
      .cCall dest (compileCallee mod callee) (compileExprList mod args)
  | .must (.boolLit false) => .cUnreachable
  | .must _ => .cSkip
  | .ite c tBr eBr => .cIf (compileExpr mod c) (compileStmt mod tBr) (compileStmt mod eBr)
  | .whileLoop c body => .cWhile (compileExpr mod c) (compileStmt mod body)
  | .ret none => .cReturn none
  | .ret (some e) => .cReturn (some (compileExpr mod e))

def compileFn (mod : ModuleIR) (fn : FnIR) : CFn :=
  { name := fn.name
    params := fn.params
    retType := fn.retType
    body := compileStmt mod fn.body }

def compileModule (mod : ModuleIR) : CModule :=
  { consts := mod.consts.map (fun c => (c.name, c.ty, compileExpr mod c.value))
    mems   := mod.mems
    extFns := mod.extFns
    fns    := mod.fns.map (compileFn mod) }

/- =========================================================================
   Direct Freestanding C11 Translation-Unit Renderer Inside Lean 4
   ========================================================================= -/

abbrev FnTypedefTable := List (PhysType × String)

structure C11EmitMeta where
  lineDirectives : Bool := false
  sourceLabel    : Option String := none
  sourceSha256   : Option String := none
  gateModule     : Option String := none
  deriving Repr

mutual
def rawFnPtrsInType : PhysType → List PhysType
  | .u64 | .u8 | .constU8 | .bool => []
  | .ptr target => rawFnPtrsInType target
  | .fnPtr ps ret =>
      let l1 := rawFnPtrsInTypeList ps
      let l2 := match ret with | none => [] | some r => rawFnPtrsInType r
      l1 ++ l2 ++ [PhysType.fnPtr ps ret]

def rawFnPtrsInTypeList : List PhysType → List PhysType
  | [] => []
  | t :: ts => rawFnPtrsInType t ++ rawFnPtrsInTypeList ts
end

def dedupPhysTypes (ts : List PhysType) : List PhysType :=
  ts.foldl (fun acc t => if acc.any (· == t) then acc else acc ++ [t]) []

def collectFnPtrInType (acc : List PhysType) (ty : PhysType) : List PhysType :=
  dedupPhysTypes (acc ++ rawFnPtrsInType ty)

def collectFnPtrInOptType (acc : List PhysType) : Option PhysType → List PhysType
  | none => acc
  | some t => collectFnPtrInType acc t

def collectFnPtrInCStmt (acc : List PhysType) : CStmt → List PhysType
  | .cSkip | .cLine _ | .cAssign _ _ | .cAssignTmp _ _
  | .cArrayStore _ _ _ | .cDerefStore _ _ | .cReturn _ | .cUnreachable => acc
  | .cSeq c1 c2 => collectFnPtrInCStmt (collectFnPtrInCStmt acc c1) c2
  | .cDeclAssign _ ty _ => collectFnPtrInType acc ty
  | .cDeclTmp _ ty _ => collectFnPtrInType acc ty
  | .cCall (.letVar _ ty) _ _ => collectFnPtrInType acc ty
  | .cCall (.letTmp _ ty) _ _ => collectFnPtrInType acc ty
  | .cCall _ _ _ => acc
  | .cIf _ tBr eBr => collectFnPtrInCStmt (collectFnPtrInCStmt acc tBr) eBr
  | .cWhile _ body => collectFnPtrInCStmt acc body

def buildFnTypedefTable (cMod : CModule) : FnTypedefTable :=
  let acc0 : List PhysType := []
  let acc1 := cMod.consts.foldl (fun a (_, ty, _) => collectFnPtrInType a ty) acc0
  let acc2 := cMod.mems.foldl (fun a m => collectFnPtrInType a m.elemType) acc1
  let acc3 := cMod.extFns.foldl (fun a e =>
    let aP := e.params.foldl (fun ap p => collectFnPtrInType ap p.ty) a
    collectFnPtrInOptType aP e.retType) acc2
  let acc4 := cMod.fns.foldl (fun a f =>
    let aP := f.params.foldl (fun ap p => collectFnPtrInType ap p.ty) a
    let aR := collectFnPtrInOptType aP f.retType
    collectFnPtrInCStmt aR f.body) acc3
  let rec number (idx : Nat) : List PhysType → FnTypedefTable
    | [] => []
    | t :: ts => (t, s!"zs_fnptr_{idx}_t") :: number (idx + 1) ts
  number 0 acc4

def renderPhysTypeWith (tds : FnTypedefTable) : PhysType → String
  | .u64 => "uint64_t"
  | .u8 => "uint8_t"
  | .constU8 => "const uint8_t"
  | .bool => "bool"
  | .ptr target => s!"{renderPhysTypeWith tds target} *"
  | .fnPtr ps ret =>
      let self := PhysType.fnPtr ps ret
      match tds.find? (fun (t, _) => t == self) with
      | some (_, tdName) => tdName
      | none => "void *"

def renderPhysType : PhysType → String :=
  renderPhysTypeWith []

def renderOptRetTypeWith (tds : FnTypedefTable) : Option PhysType → String
  | none => "void"
  | some t => renderPhysTypeWith tds t

def renderOptRetType : Option PhysType → String :=
  renderOptRetTypeWith []

def renderFnTypedefDecls (tds : FnTypedefTable) : List String :=
  tds.map fun (ty, tdName) =>
    match ty with
    | .fnPtr ps ret =>
        let retC := renderOptRetTypeWith tds ret
        let paramsC :=
          if ps.isEmpty then "void"
          else String.intercalate ", " (ps.map (renderPhysTypeWith tds))
        s!"typedef {retC} (*{tdName})({paramsC});"
    | _ => ""

def renderBinOp : BinOp → String
  | .add => "+" | .sub => "-" | .mul => "*" | .div => "/" | .mod => "%"
  | .bitAnd => "&" | .bitOr => "|" | .bitXor => "^"
  | .shl => "<<" | .shr => ">>"
  | .eq => "==" | .ne => "!=" | .lt => "<" | .le => "<="
  | .logAnd => "&&" | .logOr => "||"

def renderHexNat (n : Nat) : String :=
  String.ofList (Nat.toDigits 16 n)

def renderU64Lit (w : Word) : String :=
  let n := w.toNat
  if n >= 16 then s!"0x{renderHexNat n}ULL" else s!"{n}ULL"

def renderCExpr : CExpr → String
  | .u64Lit w => renderU64Lit w
  | .boolLit true => "true"
  | .boolLit false => "false"
  | .var x => x
  | .tmp idx => s!"__zs_t{idx}"
  | .constVar c => c
  | .arrayIdx arr idx => s!"{arr}[{renderCExpr idx}]"
  | .addrOfVar x => s!"(&{x})"
  | .addrOfArr arr idx => s!"(&{arr}[{renderCExpr idx}])"
  | .fnAddr fnName => s!"(&{fnName})"
  | .deref ptr => s!"(*{renderCExpr ptr})"
  | .neg64 e => s!"((uint64_t)(0ULL - {renderCExpr e}))"
  | .bitNot64 e => s!"((uint64_t)(~{renderCExpr e}))"
  | .logNot e => s!"(!{renderCExpr e})"
  | .shlSafe64 a sh => s!"zs_shl64({renderCExpr a}, {renderCExpr sh})"
  | .shrSafe64 a sh => s!"zs_shr64({renderCExpr a}, {renderCExpr sh})"
  | .binOp op l r => s!"({renderCExpr l} {renderBinOp op} {renderCExpr r})"
  | .invalidExpr => "0ULL"

def renderCCallee : CCallee → String
  | .direct fnName => fnName
  | .indirect ptr => s!"(*{renderCExpr ptr})"

private def escapeCSourceLabel (lbl : String) : String :=
  (lbl.replace "\\" "/").replace "\"" "\\\""

private def formatLineDirective (cfg : C11EmitMeta) (line : Nat) : Option String :=
  if cfg.lineDirectives && line > 0 then
    match cfg.sourceLabel with
    | some lbl => some s!"#line {line} \"{escapeCSourceLabel lbl}\""
    | none => none
  else
    none

private def isPtrLikePhysType : PhysType → Bool
  | .ptr _ | .fnPtr _ _ => true
  | _ => false

def renderCStmtWith (tds : FnTypedefTable) (cfg : C11EmitMeta) (indent : String) : CStmt → String
  | .cSkip => ""
  | .cLine line =>
      match formatLineDirective cfg line with
      | some ld => ld
      | none => ""
  | .cSeq c1 c2 =>
      let s1 := renderCStmtWith tds cfg indent c1
      let s2 := renderCStmtWith tds cfg indent c2
      if s1.isEmpty then s2 else if s2.isEmpty then s1 else s!"{s1}\n{s2}"
  | .cDeclAssign x ty (.u64Lit 0#64) =>
      let rhsS := if isPtrLikePhysType ty then "NULL" else "0ULL"
      s!"{indent}{renderPhysTypeWith tds ty} ZS_UNUSED {x} = {rhsS};"
  | .cDeclAssign x ty rhs =>
      s!"{indent}{renderPhysTypeWith tds ty} ZS_UNUSED {x} = {renderCExpr rhs};"
  | .cDeclTmp idx ty rhs =>
      s!"{indent}{renderPhysTypeWith tds ty} ZS_UNUSED __zs_t{idx} = {renderCExpr rhs};"
  | .cAssign x rhs => s!"{indent}{x} = {renderCExpr rhs};"
  | .cAssignTmp idx rhs => s!"{indent}__zs_t{idx} = {renderCExpr rhs};"
  | .cArrayStore arr idx rhs => s!"{indent}{arr}[{renderCExpr idx}] = {renderCExpr rhs};"
  | .cDerefStore ptr rhs => s!"{indent}(*{renderCExpr ptr}) = {renderCExpr rhs};"
  | .cCall dest callee args =>
      let callS := s!"{renderCCallee callee}({String.intercalate ", " (args.map renderCExpr)})"
      match dest with
      | .none => s!"{indent}{callS};"
      | .letVar x ty => s!"{indent}{renderPhysTypeWith tds ty} ZS_UNUSED {x} = {callS};"
      | .assignVar x => s!"{indent}{x} = {callS};"
      | .letTmp idx ty => s!"{indent}{renderPhysTypeWith tds ty} ZS_UNUSED __zs_t{idx} = {callS};"
  | .cIf cond tBr eBr =>
      let ts := renderCStmtWith tds cfg (indent ++ "    ") tBr
      let es := renderCStmtWith tds cfg (indent ++ "    ") eBr
      if es.isEmpty then
        s!"{indent}if ({renderCExpr cond}) \{\n{ts}\n{indent}}"
      else
        s!"{indent}if ({renderCExpr cond}) \{\n{ts}\n{indent}} else \{\n{es}\n{indent}}"
  | .cWhile cond body =>
      let bs := renderCStmtWith tds cfg (indent ++ "    ") body
      s!"{indent}while ({renderCExpr cond}) \{\n{bs}\n{indent}}"
  | .cReturn none => s!"{indent}return;"
  | .cReturn (some e) => s!"{indent}return {renderCExpr e};"
  | .cUnreachable => s!"{indent}__builtin_unreachable();"

def renderCStmt (indent : String) (cst : CStmt) : String :=
  renderCStmtWith [] {} indent cst

def renderParamListWith (tds : FnTypedefTable) (params : List ParamIR) : String :=
  if params.isEmpty then
    "void"
  else
    String.intercalate ", " (params.map (fun p => s!"{renderPhysTypeWith tds p.ty} ZS_UNUSED {p.name}"))

def renderParamList (params : List ParamIR) : String :=
  renderParamListWith [] params

def emitVerifiedC11WithMeta (mod : ModuleIR) (tds : FnTypedefTable) (cfg : C11EmitMeta) (fn : FnIR) : String :=
  let fnCfg : C11EmitMeta :=
    match fn.sourceFile with
    | some sf => { cfg with sourceLabel := some sf }
    | none    => cfg
  let cFn := compileFn mod fn
  let retS := renderOptRetTypeWith tds cFn.retType
  let pStr := renderParamListWith tds cFn.params
  let cBody := renderCStmtWith tds fnCfg "    " cFn.body
  let sigLine := s!"{retS} {cFn.name}({pStr}) \{\n{cBody}\n}\n"
  match formatLineDirective fnCfg fn.line with
  | some ld => s!"{ld}\n{sigLine}"
  | none => sigLine

def emitVerifiedC11 (mod : ModuleIR) (fn : FnIR) : String :=
  let tds := buildFnTypedefTable (compileModule mod)
  emitVerifiedC11WithMeta mod tds {} fn

def freestandingC11Preamble : String :=
  "/* Verified Freestanding C11 output emitted directly by Lean 4 (Zensin.CompileC) */\n" ++
  "#include <stdint.h>\n#include <stdbool.h>\n#include <stddef.h>\n\n" ++
  "#if defined(__GNUC__) || defined(__clang__)\n" ++
  "#define ZS_UNUSED __attribute__((unused))\n" ++
  "#else\n" ++
  "#define ZS_UNUSED\n" ++
  "#endif\n\n" ++
  "typedef uint64_t zs_type_id_t;\n\n" ++
  "static inline uint64_t zs_shl64(uint64_t a, uint64_t sh) {\n" ++
  "    return (sh < 64ULL) ? (a << sh) : 0ULL;\n}\n\n" ++
  "static inline uint64_t zs_shr64(uint64_t a, uint64_t sh) {\n" ++
  "    return (sh < 64ULL) ? (a >> sh) : 0ULL;\n}\n"

/-- Renders a complete verified `ModuleIR` (`const`, `mem`, `ext fn`, `fn`, with all `pred`
    and `must` declarations completely erased) as a standalone Freestanding C11 file,
    invoking `emitVerifiedC11WithMeta` on every function and optionally embedding `#line`
    source-span maps and SHA-256 / Lean gate provenance metadata. -/
def emitVerifiedModuleC11WithMeta (mod : ModuleIR) (cfg : C11EmitMeta := {}) : String :=
  let cMod := compileModule mod
  let tds := buildFnTypedefTable cMod
  let bannerLines : List String :=
    if cfg.sourceSha256.isSome || cfg.gateModule.isSome then
      let l0 := ["/* @generated by zsc build — DO NOT EDIT (Lean 4 Zensin.CompileC)"]
      let l1 := match cfg.sourceLabel with | some s => [s!" * source : {s.replace "\\" "/"}"] | none => []
      let l2 := match cfg.sourceSha256 with | some h => [s!" * sha256 : {h}"] | none => []
      let l3 := match cfg.gateModule with | some g => [s!" * gate   : {g} (Lean 4 kernel verified)"] | none => []
      l0 ++ l1 ++ l2 ++ l3 ++ [" */"]
    else
      []
  let tdLines := renderFnTypedefDecls tds
  let constLines := (List.zip mod.consts cMod.consts).map fun (origC, (name, ty, ce)) =>
    let decl := s!"static const {renderPhysTypeWith tds ty} ZS_UNUSED {name} = {renderCExpr ce};"
    let cCfg := match origC.sourceFile with | some sf => { cfg with sourceLabel := some sf } | none => cfg
    match formatLineDirective cCfg origC.line with
    | some ld => s!"{ld}\n{decl}"
    | none => decl
  let memLines := cMod.mems.map fun m =>
    let decl := s!"{renderPhysTypeWith tds m.elemType} {m.name}[{m.size.toNat}] = \{0};"
    let mCfg := match m.sourceFile with | some sf => { cfg with sourceLabel := some sf } | none => cfg
    match formatLineDirective mCfg m.line with
    | some ld => s!"{ld}\n{decl}"
    | none => decl
  let extLines := cMod.extFns.map fun e =>
    s!"extern {renderOptRetTypeWith tds e.retType} {e.name}({renderParamListWith tds e.params});"
  let protoLines := cMod.fns.map fun f =>
    s!"{renderOptRetTypeWith tds f.retType} {f.name}({renderParamListWith tds f.params});"
  let fnBodies := mod.fns.map (emitVerifiedC11WithMeta mod tds cfg)
  let sections :=
    (if bannerLines.isEmpty then [] else [String.intercalate "\n" bannerLines]) ++
    [freestandingC11Preamble] ++
    (if tdLines.isEmpty then [] else ["/* Function reference (`Fn#`) typedefs */\n" ++ String.intercalate "\n" tdLines]) ++
    (if constLines.isEmpty then [] else [String.intercalate "\n" constLines]) ++
    (if memLines.isEmpty then [] else [String.intercalate "\n" memLines]) ++
    (if extLines.isEmpty && protoLines.isEmpty then []
     else ["/* Function declarations */\n" ++ String.intercalate "\n" (extLines ++ protoLines)]) ++
    fnBodies
  String.intercalate "\n\n" sections

def emitVerifiedModuleC11 (mod : ModuleIR) : String :=
  emitVerifiedModuleC11WithMeta mod {}

end Zensin
