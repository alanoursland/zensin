/- Fail closed on control flow outside the countdown fragment. Use the same
   parser as the compiler and follow the entry module's actual imports. -/
import Zensin.Parser
import LspServer

open Zensin.Frontend Proofs.LspServer

namespace LspCheck

abbrev Functions := List (String × Plan)

private def counter (name : String) : Bool := name.startsWith "ticks"

private def lookup (fns : Functions) (name : String) : Except String Plan :=
  match fns.lookup name with
  | some p => .ok p
  | none => .error s!"recursive, forward or unknown call '{name}'"

-- Charge both operands, even when Zensin short circuits an expression.
private partial def expr (fns : Functions) : ZsExpr → Except String Plan
  | .ident name _ => do
      if counter name then throw s!"countdown '{name}' escapes its loop"
      return .op
  | .intLit .. | .boolLit .. => .ok .op
  | .unary _ e _ => do return .seq .op (← expr fns e)
  | .binary _ a b _ | .index a b _ _ => do return .seq (← expr fns a) (← expr fns b)
  | .call (.ident name _) args _ => do
      let body ← lookup fns name
      let params ← args.mapM (expr fns)
      return .seq (params.foldr Plan.seq .op) body
  | .call .. => .error "indirect call in bounded server"

private def test (fns : Functions) (name : String) (guard : ZsExpr) : Except String Plan := do
  let positive := ZsExpr.binary ">" (.ident name {}) (.intLit 0 "" {}) {}
  if guard == positive then return .op
  if let .binary "&&" lhs rhs _ := guard then
    if lhs == positive then return .seq .op (← expr fns rhs)
  throw s!"loop must first test {name} > 0"

-- Counters are fresh, unaliased locals. No expression in either the body
-- or the rest of the program may read, take their address, or assign them.
private partial def block (fns : Functions) (code : List ZsStmt) : Except String Plan := do
  match code with
  | [] => return .op
  | .letStmt name _ (some (.intLit n ..)) _ :: .whileStmt guard inv body sp :: rest =>
    if !(counter name) || n > 2097152 then throw s!"invalid loop budget at {sp.line}"
    let g ← test fns name guard
    let some (.assignStmt (.ident dst _) (.binary "-" (.ident src _) (.intLit 1 ..) _) _) :=
      body.head? | throw s!"missing decrement at {sp.line}"
    unless dst == name && src == name do throw s!"wrong decrement at {sp.line}"
    for e in inv do discard <| expr fns e
    let b ← block fns body.tail
    let loop := Plan.loop (BitVec.ofNat 64 n) g (.seq .op b)
    return .seq .op (.seq loop (← block fns rest))
  | stmt :: rest =>
    let p ← match stmt with
      | .whileStmt _ _ _ sp => throw s!"no literal countdown at {sp.line}"
      | .letStmt name _ init _ => do
        if counter name then throw s!"unpaired countdown {name}"
        pure ((← init.mapM (expr fns)).getD .op)
      | .assignStmt dst src _ => do pure (Plan.seq (← expr fns dst) (← expr fns src))
      | .exprStmt e _ | .mustStmt e .. => expr fns e
      | .returnStmt e _ => do pure ((← e.mapM (expr fns)).getD .op)
      | .ifStmt c y n _ => do
        pure (Plan.seq (← expr fns c) (.branch (← block fns y) (← block fns n)))
    return .seq p (← block fns rest)

private def checkDecl (fns : Functions) (d : ZsTopDecl) : Except String Functions := do
  match d with
  | .fnDecl name params _ _ body _ =>
    if params.any (fun p => counter p.name) then throw "reserved counter parameter"
    let p ← block fns body
    return (name, p) :: fns
  | .predDecl name _ e _ => return (name, ← expr fns e) :: fns
  | .extFnDecl name .. =>
    unless ["lsp_read", "lsp_write"].contains name do throw s!"unbounded host function: {name}"
    return (name, .op) :: fns
  | .constDecl _ _ e _ => discard (expr fns e); return fns
  | .memDecl .. | .structDecl .. => return fns

private partial def load (root : System.FilePath) (name : String)
    (seen : List String) (fns : Functions) : IO (List String × Functions) := do
  if seen.contains name then return (seen, fns)
  let src ← IO.FS.readFile (root / (name ++ ".zs"))
  let prog ← IO.ofExcept (parseProgram src)
  let mut result := (name :: seen, fns)
  for dep in prog.imports do
    result ← load root dep.moduleName result.1 result.2
  let mut defs := result.2
  for d in prog.decls do
    match checkDecl defs d with
    | .error msg => throw <| IO.userError s!"{name}.{d.name}: {msg}"
    | .ok updated => defs := updated
  return (result.1, defs)

-- The printed number must carry both proofs for the extracted entry plan.
private structure Certificate (entry : Plan) where
  limit : Nat
  finite : Acc (fun s' s => Step s s') [entry]
  bounded : ∀ m bytes cost, Session entry m bytes cost → cost ≤ (bytes + 1) * limit

private def certify (entry : Plan) : Certificate entry :=
  ⟨weight entry, Proofs.LspServer.well_founded.apply [entry], stream_bound entry⟩

def check (root : System.FilePath) : IO Unit := do
  let (seen, fns) ← load root "lsp_server" [] []
  let entry ← IO.ofExcept (lookup fns "lsp_step")
  let limit := (certify entry).limit
  IO.println s!"LSP_BOUND modules={seen.length} functions={fns.length} control_steps_per_read={limit}"

end LspCheck

def main (args : List String) : IO Unit := do
  let [root] := args | throw (IO.userError "expected LSP source directory")
  LspCheck.check root
