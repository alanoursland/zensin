/- Pure LL(1) / Pratt Zero-Backtracking Lexer, Recursive-Descent Parser, and
   Canonical AST Formatter for Zensin (`Zs-0`) in Lean 4.

   Disambiguates every declaration, statement, type, `#`/`@` reference expression,
   and contract clause strictly from local tokens with zero symbol-table lookups. -/

namespace Zensin.Frontend

structure ZsSpan where
  line : Nat := 0
  col  : Nat := 0
  deriving Repr, Inhabited, DecidableEq

instance : ToString ZsSpan where
  toString sp := s!"{sp.line}:{sp.col}"

/- =========================================================================
   Surface `Zs-0` AST (`ZsTypeExpr`, `ZsExpr`, `ZsStmt`, `ZsTopDecl`, `ZsProgram`)
   ========================================================================= -/

mutual
inductive ZsTypeExpr where
  | named (name : String) (args : List ZsExpr) (span : ZsSpan)
  | fnTy  (paramTypes : List ZsTypeExpr) (returnType : Option ZsTypeExpr) (span : ZsSpan)
  | refTy (target : ZsTypeExpr) (span : ZsSpan)

inductive ZsExpr where
  | intLit  (value : Nat) (raw : String) (span : ZsSpan)
  | boolLit (value : Bool) (span : ZsSpan)
  | ident   (name : String) (span : ZsSpan)
  | unary   (op : String) (operand : ZsExpr) (span : ZsSpan)
  | binary  (op : String) (left right : ZsExpr) (span : ZsSpan)
  | index   (base idx : ZsExpr) (span : ZsSpan) (field : Option String := none)
  | call    (callee : ZsExpr) (args : List ZsExpr) (span : ZsSpan)
end

instance : Inhabited ZsTypeExpr := ⟨.named "u64" [] {}⟩
instance : Inhabited ZsExpr := ⟨.intLit 0 "" {}⟩

def ZsTypeExpr.span : ZsTypeExpr → ZsSpan
  | .named _ _ sp => sp
  | .fnTy _ _ sp => sp
  | .refTy _ sp => sp

def ZsExpr.span : ZsExpr → ZsSpan
  | .intLit _ _ sp => sp
  | .boolLit _ sp => sp
  | .ident _ sp => sp
  | .unary _ _ sp => sp
  | .binary _ _ _ sp => sp
  | .index _ _ sp _ => sp
  | .call _ _ sp => sp

mutual
/-- Structural equality on `ZsTypeExpr` ignoring source spans (and `intLit.raw`). -/
partial def ZsTypeExpr.structEq : ZsTypeExpr → ZsTypeExpr → Bool
  | .named n1 a1 _, .named n2 a2 _ => n1 == n2 && ZsExpr.listStructEq a1 a2
  | .fnTy p1 r1 _, .fnTy p2 r2 _ =>
      ZsTypeExpr.listStructEq p1 p2 &&
      (match r1, r2 with
       | none, none => true
       | some t1, some t2 => ZsTypeExpr.structEq t1 t2
       | _, _ => false)
  | .refTy t1 _, .refTy t2 _ => ZsTypeExpr.structEq t1 t2
  | _, _ => false

partial def ZsTypeExpr.listStructEq : List ZsTypeExpr → List ZsTypeExpr → Bool
  | [], [] => true
  | t1 :: ts1, t2 :: ts2 => ZsTypeExpr.structEq t1 t2 && ZsTypeExpr.listStructEq ts1 ts2
  | _, _ => false

/-- Structural equality on `ZsExpr` ignoring source spans and raw integer spelling. -/
partial def ZsExpr.structEq : ZsExpr → ZsExpr → Bool
  | .intLit v1 _ _, .intLit v2 _ _ => v1 == v2
  | .boolLit b1 _, .boolLit b2 _ => b1 == b2
  | .ident n1 _, .ident n2 _ => n1 == n2
  | .unary op1 e1 _, .unary op2 e2 _ => op1 == op2 && ZsExpr.structEq e1 e2
  | .binary op1 l1 r1 _, .binary op2 l2 r2 _ =>
      op1 == op2 && ZsExpr.structEq l1 l2 && ZsExpr.structEq r1 r2
  | .index b1 i1 _ f1, .index b2 i2 _ f2 => f1 == f2 && ZsExpr.structEq b1 b2 && ZsExpr.structEq i1 i2
  | .call c1 a1 _, .call c2 a2 _ => ZsExpr.structEq c1 c2 && ZsExpr.listStructEq a1 a2
  | _, _ => false

partial def ZsExpr.listStructEq : List ZsExpr → List ZsExpr → Bool
  | [], [] => true
  | e1 :: es1, e2 :: es2 => ZsExpr.structEq e1 e2 && ZsExpr.listStructEq es1 es2
  | _, _ => false
end

instance : BEq ZsTypeExpr where
  beq := ZsTypeExpr.structEq

instance : BEq ZsExpr where
  beq := ZsExpr.structEq

inductive ZsStmt where
  | letStmt    (name : String) (typeAnn : Option ZsTypeExpr) (init : Option ZsExpr) (span : ZsSpan := {})
  | assignStmt (target value : ZsExpr) (span : ZsSpan := {})
  | mustStmt   (expr : ZsExpr) (subject : Option String := none)
               (predicateType : Option ZsTypeExpr := none) (span : ZsSpan := {})
  | ifStmt     (cond : ZsExpr) (thenBody elseBody : List ZsStmt) (span : ZsSpan := {})
  | whileStmt  (cond : ZsExpr) (invariants : List ZsExpr) (body : List ZsStmt) (span : ZsSpan := {})
  | returnStmt (value : Option ZsExpr) (span : ZsSpan := {})
  | exprStmt   (expr : ZsExpr) (span : ZsSpan := {})
  deriving Inhabited

def ZsStmt.span : ZsStmt → ZsSpan
  | .letStmt _ _ _ sp => sp
  | .assignStmt _ _ sp => sp
  | .mustStmt _ _ _ sp => sp
  | .ifStmt _ _ _ sp => sp
  | .whileStmt _ _ _ sp => sp
  | .returnStmt _ sp => sp
  | .exprStmt _ sp => sp

structure ZsParam where
  name    : String
  typeAnn : Option ZsTypeExpr := none
  span    : ZsSpan := {}
  deriving Inhabited

structure ZsReturnSpec where
  name    : Option String := none
  typeAnn : Option ZsTypeExpr := none
  span    : ZsSpan := {}
  deriving Inhabited

inductive ZsTopDecl where
  | structDecl (name : String) (fields : List ZsParam) (span : ZsSpan)
  | constDecl (name : String) (typeAnn : Option ZsTypeExpr) (value : ZsExpr) (span : ZsSpan)
  | memDecl   (name : String) (size : Nat) (elemType : ZsTypeExpr) (span : ZsSpan)
  | predDecl  (name : String) (params : List ZsParam) (body : ZsExpr) (span : ZsSpan)
  | extFnDecl (name : String) (params : List ZsParam) (ret : Option ZsReturnSpec)
              (whereClauses : List ZsExpr) (span : ZsSpan)
  | fnDecl    (name : String) (params : List ZsParam) (ret : Option ZsReturnSpec)
              (whereClauses : List ZsExpr) (body : List ZsStmt) (span : ZsSpan)
  deriving Inhabited

def ZsTopDecl.name : ZsTopDecl → String
  | .constDecl n _ _ _ => n
  | .structDecl n _ _ => n
  | .memDecl n _ _ _ => n
  | .predDecl n _ _ _ => n
  | .extFnDecl n _ _ _ _ => n
  | .fnDecl n _ _ _ _ _ => n

def ZsTopDecl.span : ZsTopDecl → ZsSpan
  | .constDecl _ _ _ sp => sp
  | .structDecl _ _ sp => sp
  | .memDecl _ _ _ sp => sp
  | .predDecl _ _ _ sp => sp
  | .extFnDecl _ _ _ _ sp => sp
  | .fnDecl _ _ _ _ _ sp => sp

structure ZsImportDecl where
  moduleName : String
  span       : ZsSpan := {}
  deriving Repr, Inhabited, DecidableEq

structure ZsProgram where
  imports : List ZsImportDecl := []
  decls   : List ZsTopDecl := []
  deriving Inhabited

/- =========================================================================
   Operator Precedence & Canonical Surface Formatting (`formatZsExpr`, `formatZsType`)
   ========================================================================= -/

def opPrecedence (op : String) : Option Nat :=
  match op with
  | "||" => some 1
  | "&&" => some 2
  | "==" | "!=" | "<" | "<=" | ">" | ">=" => some 3
  | "|"  => some 4
  | "^"  => some 5
  | "&"  => some 6
  | "<<" | ">>" => some 7
  | "+"  | "-"  => some 8
  | "*"  | "/" | "%" => some 9
  | _ => none

def isComparisonOp (op : String) : Bool :=
  op == "==" || op == "!=" || op == "<" || op == "<=" || op == ">" || op == ">="

def isPrefixOp (op : String) : Bool :=
  op == "-" || op == "~" || op == "!" || op == "#" || op == "@"

mutual
partial def formatZsType : ZsTypeExpr → String
  | .named name args _ =>
      if args.isEmpty then name
      else s!"{name}({String.intercalate ", " (args.map (fun a => formatZsExpr a 0 false))})"
  | .fnTy ps ret _ =>
      let psS := String.intercalate ", " (ps.map formatZsType)
      match ret with
      | none => s!"fn({psS}) -> ()"
      | some r => s!"fn({psS}) -> {formatZsType r}"
  | .refTy target _ =>
      match target with
      | .fnTy _ _ _ => s!"({formatZsType target})#"
      | _ => s!"{formatZsType target}#"

partial def formatZsExpr (expr : ZsExpr) (parentPrec : Nat := 0) (isRightChild : Bool := false) : String :=
  match expr with
  | .intLit val raw _ =>
      let low := raw.toLower
      if !raw.isEmpty && (low.startsWith "0x" || low.startsWith "0b") then raw
      else toString val
  | .boolLit true _ => "true"
  | .boolLit false _ => "false"
  | .ident name _ => name
  | .unary op operand _ =>
      let inner :=
        match operand with
        | .binary _ _ _ _ => s!"({formatZsExpr operand 0 false})"
        | _ => formatZsExpr operand 100 false
      s!"{op}{inner}"
  | .index base idx _ field =>
      let baseS :=
        match base with
        | .unary _ _ _ | .binary _ _ _ _ => s!"({formatZsExpr base 0 false})"
        | _ => formatZsExpr base 200 false
      s!"{baseS}[{formatZsExpr idx 0 false}]" ++ (field.map ("." ++ ·)).getD ""
  | .call callee args _ =>
      let rawCallee := formatZsExpr callee 0 false
      let calleeS :=
        match callee with
        | .ident _ _ | .index _ _ _ _ | .call _ _ _ => rawCallee
        | _ => s!"({rawCallee})"
      let argsS := String.intercalate ", " (args.map (fun a => formatZsExpr a 0 false))
      s!"{calleeS}({argsS})"
  | .binary op left right _ =>
      let myPrec := (opPrecedence op).getD 0
      let leftS := formatZsExpr left myPrec false
      let rightS := formatZsExpr right myPrec true
      let rendered := s!"{leftS} {op} {rightS}"
      let needParens := (myPrec < parentPrec) || (isRightChild && myPrec == parentPrec)
      if needParens then s!"({rendered})" else rendered
end

/- =========================================================================
   Zero-Backtracking Lexer (`tokenize`)
   ========================================================================= -/

structure ZsToken where
  kind  : String
  value : String
  span  : ZsSpan
  deriving Repr, Inhabited

def isKeyword (w : String) : Bool :=
  w == "struct" || w == "import" || w == "let" || w == "fn" || w == "pred" || w == "const" || w == "mem" ||
  w == "ext" || w == "must" || w == "where" || w == "invariant" ||
  w == "if" || w == "else" || w == "while" || w == "return" ||
  w == "true" || w == "false"

def isTwoCharToken (s : String) : Bool :=
  s == "->" || s == "==" || s == "!=" || s == "<=" || s == ">=" ||
  s == "<<" || s == ">>" || s == "&&" || s == "||"

def isOneCharToken (c : Char) : Bool :=
  c == '(' || c == ')' || c == '[' || c == ']' || c == '{' || c == '}' ||
  c == '.' || c == ':' || c == ',' || c == ';' || c == '=' || c == '+' || c == '-' ||
  c == '*' || c == '/' || c == '%' || c == '&' || c == '|' || c == '^' ||
  c == '~' || c == '!' || c == '<' || c == '>' || c == '#' || c == '@'

private def isAsciiAlpha (c : Char) : Bool :=
  ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z')

private def isAsciiDigit (c : Char) : Bool :=
  '0' ≤ c && c ≤ '9'

private def isAsciiAlnum (c : Char) : Bool :=
  isAsciiAlpha c || isAsciiDigit c

private def isHexDigit (c : Char) : Bool :=
  isAsciiDigit c || ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F')

private def emitNL (tokens : Array ZsToken) (parenDepth : Nat) (sp : ZsSpan) : Array ZsToken :=
  if parenDepth > 0 then
    tokens
  else
    match tokens.back? with
    | some last =>
        if last.kind == "NL" || last.kind == "{" then tokens
        else tokens.push { kind := "NL", value := "\\n", span := sp }
    | none => tokens

private def sliceChars (chars : Array Char) (start stop : Nat) : String :=
  Id.run do
    let mut acc : List Char := []
    let mut k := start
    while k < stop && k < chars.size do
      acc := chars[k]! :: acc
      k := k + 1
    return String.ofList acc.reverse

/-- Tokenizes a `.zs` source string into an array of tokens ending with `"EOF"`. -/
partial def tokenize (source : String) : Except String (Array ZsToken) := do
  let chars := source.toList.toArray
  let n := chars.size
  let mut tokens : Array ZsToken := #[]
  let mut i : Nat := 0
  let mut line : Nat := 1
  let mut col : Nat := 1
  let mut parenDepth : Nat := 0

  while i < n do
    let ch := chars[i]!
    if ch == '\n' then
      tokens := emitNL tokens parenDepth { line, col }
      i := i + 1
      line := line + 1
      col := 1
    else if ch == '\r' then
      i := i + 1
    else if ch == ' ' || ch == '\t' then
      i := i + 1
      col := col + 1
    else if ch == '/' && i + 1 < n && chars[i + 1]! == '/' then
      while i < n && chars[i]! != '\n' do
        i := i + 1
        col := col + 1
    else if ch == '/' && i + 1 < n && chars[i + 1]! == '*' then
      let startSpan : ZsSpan := { line, col }
      i := i + 2
      col := col + 2
      let mut depth : Nat := 1
      while i < n && depth > 0 do
        if chars[i]! == '/' && i + 1 < n && chars[i + 1]! == '*' then
          depth := depth + 1
          i := i + 2
          col := col + 2
        else if chars[i]! == '*' && i + 1 < n && chars[i + 1]! == '/' then
          depth := depth - 1
          i := i + 2
          col := col + 2
        else if chars[i]! == '\n' then
          i := i + 1
          line := line + 1
          col := 1
        else
          i := i + 1
          col := col + 1
      if depth != 0 then
        throw s!"Lex error at {startSpan}: Unterminated block comment"
    else
      let startSpan : ZsSpan := { line, col }
      if isAsciiDigit ch then
        let start := i
        if ch == '0' && i + 1 < n &&
            (chars[i + 1]! == 'x' || chars[i + 1]! == 'X' || chars[i + 1]! == 'b' || chars[i + 1]! == 'B') then
          let baseChar := chars[i + 1]!.toLower
          i := i + 2
          col := col + 2
          let mut digitsSeen : Nat := 0
          while i < n && (isAsciiAlnum chars[i]! || chars[i]! == '_') do
            let c := chars[i]!
            if c != '_' then
              let valid := if baseChar == 'b' then (c == '0' || c == '1') else isHexDigit c
              if !valid then
                throw s!"Lex error at {ZsSpan.mk line col}: Invalid digit '{c}' in base-{baseChar} literal"
              digitsSeen := digitsSeen + 1
            i := i + 1
            col := col + 1
          if digitsSeen == 0 then
            throw s!"Lex error at {startSpan}: Expected digits after integer base prefix"
        else
          while i < n && (isAsciiDigit chars[i]! || chars[i]! == '_') do
            i := i + 1
            col := col + 1
          if i < n && isAsciiAlpha chars[i]! then
            throw s!"Lex error at {ZsSpan.mk line col}: Unexpected trailing character '{chars[i]!}' in integer literal"
        let raw := sliceChars chars start i
        tokens := tokens.push { kind := "INT", value := raw, span := startSpan }
      else if isAsciiAlpha ch || ch == '_' then
        let start := i
        while i < n && (isAsciiAlnum chars[i]! || chars[i]! == '_') do
          i := i + 1
          col := col + 1
        let word := sliceChars chars start i
        let kind := if isKeyword word then word else "IDENT"
        tokens := tokens.push { kind, value := word, span := startSpan }
      else if i + 1 < n && isTwoCharToken (String.ofList [ch, chars[i + 1]!]) then
        let op := String.ofList [ch, chars[i + 1]!]
        tokens := tokens.push { kind := op, value := op, span := startSpan }
        i := i + 2
        col := col + 2
      else if isOneCharToken ch then
        if ch == '(' || ch == '[' then
          parenDepth := parenDepth + 1
        else if ch == ')' || ch == ']' then
          parenDepth := parenDepth - 1
        if ch == ';' then
          tokens := emitNL tokens parenDepth startSpan
        else
          let s := String.ofList [ch]
          tokens := tokens.push { kind := s, value := s, span := startSpan }
        i := i + 1
        col := col + 1
      else
        throw s!"Lex error at {startSpan}: Unexpected character '{ch}'"

  tokens := emitNL tokens parenDepth { line, col }
  tokens := tokens.push { kind := "EOF", value := "", span := { line, col } }
  return tokens

/- =========================================================================
   LL(1) / Pratt Recursive-Descent Parser (`parseTokens`, `parseProgram`)
   ========================================================================= -/

private structure ParserState where
  tokens : Array ZsToken
  pos    : Nat := 0

private abbrev ParseM := StateT ParserState (Except String)

private def parseFail {α : Type} (sp : ZsSpan) (msg : String) : ParseM α :=
  throw s!"Parse error at {sp}: {msg}"

private def peekTok (offset : Nat := 0) : ParseM ZsToken := do
  let st ← get
  let idx := st.pos + offset
  if idx < st.tokens.size then
    return st.tokens[idx]!
  else if st.tokens.size > 0 then
    return st.tokens[st.tokens.size - 1]!
  else
    return { kind := "EOF", value := "", span := { line := 1, col := 1 } }

private def advanceTok : ParseM ZsToken := do
  let tok ← peekTok 0
  if tok.kind != "EOF" then
    modify fun st => { st with pos := st.pos + 1 }
  return tok

private def matchTok (kinds : List String) : ParseM (Option ZsToken) := do
  let tok ← peekTok 0
  if kinds.contains tok.kind then
    let t ← advanceTok
    return some t
  return none

private def expectTok (kind : String) (customMsg : Option String := none) : ParseM ZsToken := do
  let tok ← peekTok 0
  if tok.kind != kind then
    let shown := if tok.value.isEmpty then tok.kind else tok.value
    let detail := customMsg.getD s!"Expected '{kind}', got '{shown}'"
    parseFail tok.span detail
  advanceTok

private partial def skipNewlines : ParseM Unit := do
  let tok ← peekTok 0
  if tok.kind == "NL" then
    let _ ← advanceTok
    skipNewlines

private def expectStmtEnd : ParseM Unit := do
  let tok ← peekTok 0
  if tok.kind == "NL" then
    let _ ← advanceTok
    skipNewlines
  else if tok.kind == "}" || tok.kind == "EOF" then
    return ()
  else
    let shown := if tok.value.isEmpty then tok.kind else tok.value
    parseFail tok.span s!"Expected newline or '}}' after statement, got '{shown}'"

private def hexCharVal (c : Char) : Nat :=
  if '0' ≤ c && c ≤ '9' then c.toNat - '0'.toNat
  else if 'a' ≤ c && c ≤ 'f' then c.toNat - 'a'.toNat + 10
  else if 'A' ≤ c && c ≤ 'F' then c.toNat - 'A'.toNat + 10
  else 0

private def parseIntValue (raw : String) : Nat :=
  let cleanChars := raw.toList.filter (· != '_')
  match cleanChars with
  | '0' :: ('x' :: rest) | '0' :: ('X' :: rest) =>
      rest.foldl (fun acc c => acc * 16 + hexCharVal c) 0
  | '0' :: ('b' :: rest) | '0' :: ('B' :: rest) =>
      rest.foldl (fun acc c => acc * 2 + (if c == '1' then 1 else 0)) 0
  | digits =>
      digits.foldl (fun acc c => acc * 10 + (c.toNat - '0'.toNat)) 0

private def maxU64Nat : Nat := 0xFFFFFFFFFFFFFFFF

private def isAssignablePlace : ZsExpr → Bool
  | .ident _ _ => true
  | .index _ _ _ _ => true
  | .unary "@" _ _ => true
  | _ => false

private def typeCheckToExpr (subject : ZsExpr) (predT : ZsTypeExpr) : ZsExpr :=
  match predT with
  | .named name args sp =>
      if name == "u64" || name == "Word" || name == "bool" then
        .boolLit true subject.span
      else
        .call (.ident name sp) (subject :: args) subject.span
  | _ => .boolLit true subject.span

mutual
private partial def parseExpr (minPrec : Nat := 1) : ParseM ZsExpr := do
  let mut left ← parseUnary
  while true do
    let opTok ← peekTok 0
    match opPrecedence opTok.kind with
    | none => break
    | some prec =>
        if prec < minPrec then
          break
        let _ ← advanceTok
        let right ← parseExpr (prec + 1)
        if isComparisonOp opTok.kind then
          match left with
          | .binary prevOp _ _ _ =>
              if isComparisonOp prevOp then
                parseFail opTok.span "Chained comparison operators are non-associative; combine with '&&'"
          | _ => pure ()
        left := .binary opTok.kind left right opTok.span
  return left

private partial def parseUnary : ParseM ZsExpr := do
  let tok ← peekTok 0
  if isPrefixOp tok.kind then
    let _ ← advanceTok
    let operand ← parseUnary
    return .unary tok.kind operand tok.span
  parsePostfix

private partial def parsePostfix : ParseM ZsExpr := do
  let mut expr ← parsePrimary
  while true do
    let next ← peekTok 0
    if next.kind == "(" then
      let callTok ← advanceTok
      let mut args : List ZsExpr := []
      if (← peekTok 0).kind != ")" then
        while true do
          let a ← parseExpr 1
          args := args ++ [a]
          if (← matchTok [","]).isNone then
            break
          if (← peekTok 0).kind == ")" then
            break
      let _ ← expectTok ")"
      expr := .call expr args callTok.span
    else if next.kind == "[" then
      let idxTok ← advanceTok
      let idxExpr ← parseExpr 1
      let _ ← expectTok "]"
      let field ←
        if (← matchTok ["."]).isSome then
          pure (some (← expectTok "IDENT" (some "Expected field name after '.'")).value)
        else pure none
      expr := .index expr idxExpr idxTok.span field
    else
      break
  return expr

private partial def parsePrimary : ParseM ZsExpr := do
  let tok ← peekTok 0
  if tok.kind == "INT" then
    let _ ← advanceTok
    let val := parseIntValue tok.value
    if val > maxU64Nat then
      parseFail tok.span s!"Integer literal {tok.value} exceeds 64-bit u64 range"
    return .intLit val tok.value tok.span
  if tok.kind == "true" then
    let _ ← advanceTok
    return .boolLit true tok.span
  if tok.kind == "false" then
    let _ ← advanceTok
    return .boolLit false tok.span
  if tok.kind == "IDENT" then
    let _ ← advanceTok
    return .ident tok.value tok.span
  if tok.kind == "(" then
    let _ ← advanceTok
    if (← peekTok 0).kind == ")" then
      parseFail tok.span "Empty '()' is only allowed in return signatures or 'return ()'"
    let inner ← parseExpr 1
    let _ ← expectTok ")"
    return inner
  let shown := if tok.value.isEmpty then tok.kind else tok.value
  parseFail tok.span s!"Expected expression, got '{shown}'"

private partial def parseType : ParseM ZsTypeExpr := do
  let tok ← peekTok 0
  let mut base : ZsTypeExpr ←
    if tok.kind == "(" then
      let _ ← advanceTok
      let inner ← parseType
      let _ ← expectTok ")"
      pure inner
    else if tok.kind == "fn" then
      let fnTok ← advanceTok
      let _ ← expectTok "("
      let mut pTypes : List ZsTypeExpr := []
      if (← peekTok 0).kind != ")" then
        while true do
          let pt ← parseType
          pTypes := pTypes ++ [pt]
          if (← matchTok [","]).isNone then
            break
          if (← peekTok 0).kind == ")" then
            break
      let _ ← expectTok ")"
      let mut retT : Option ZsTypeExpr := none
      if (← matchTok ["->"]).isSome then
        if (← peekTok 0).kind == "(" && (← peekTok 1).kind == ")" then
          let _ ← advanceTok
          let _ ← advanceTok
          retT := none
        else
          let rt ← parseBaseType
          retT := some rt
      pure (.fnTy pTypes retT fnTok.span)
    else
      parseBaseTypeAtom
  while (← peekTok 0).kind == "#" do
    let hashTok ← advanceTok
    base := .refTy base hashTok.span
  return base

private partial def parseBaseType : ParseM ZsTypeExpr := do
  let mut base ← parseBaseTypeAtom
  while (← peekTok 0).kind == "#" do
    let hashTok ← advanceTok
    base := .refTy base hashTok.span
  return base

private partial def parseBaseTypeAtom : ParseM ZsTypeExpr := do
  let nameTok ← expectTok "IDENT" (some "Expected type or predicate name")
  let mut args : List ZsExpr := []
  if (← matchTok ["("]).isSome then
    if (← peekTok 0).kind != ")" then
      while true do
        let a ← parseExpr 1
        args := args ++ [a]
        if (← matchTok [","]).isNone then
          break
        if (← peekTok 0).kind == ")" then
          break
    let _ ← expectTok ")"
  return .named nameTok.value args nameTok.span
end

private partial def parsePredicateOrExpr : ParseM ZsExpr := do
  if (← peekTok 0).kind == "IDENT" && (← peekTok 1).kind == ":" then
    let subjTok ← advanceTok
    let _ ← expectTok ":"
    let predT ← parseType
    return typeCheckToExpr (.ident subjTok.value subjTok.span) predT
  parseExpr 1

private partial def parseParamList : ParseM (List ZsParam) := do
  let _ ← expectTok "("
  let mut params : List ZsParam := []
  if (← peekTok 0).kind != ")" then
    while true do
      let pTok ← expectTok "IDENT" (some "Expected parameter name")
      let tAnn ←
        if (← matchTok [":"]).isSome then
          some <$> parseType
        else
          pure none
      params := params ++ [{ name := pTok.value, typeAnn := tAnn, span := pTok.span }]
      if (← matchTok [","]).isNone then
        break
      if (← peekTok 0).kind == ")" then
        break
  let _ ← expectTok ")"
  return params

private partial def parseOptionalReturnSpec : ParseM (Option ZsReturnSpec) := do
  if (← matchTok ["->"]).isNone then
    return none
  let sp := (← peekTok 0).span
  if (← matchTok ["("]).isSome then
    if (← matchTok [")"]).isSome then
      return some { name := none, typeAnn := none, span := sp }
    if (← peekTok 0).kind == "IDENT" && (← peekTok 1).kind == ":" then
      let rName := (← advanceTok).value
      let _ ← expectTok ":"
      let rType ← parseType
      let _ ← expectTok ")"
      return some { name := some rName, typeAnn := some rType, span := sp }
    if (← peekTok 0).kind == "IDENT" && (← peekTok 1).kind == ")" then
      let identTok ← advanceTok
      let _ ← expectTok ")"
      if identTok.value == "u64" || identTok.value == "Word" || identTok.value == "bool" then
        return some { name := none, typeAnn := some (.named identTok.value [] identTok.span), span := sp }
      return some { name := some identTok.value, typeAnn := none, span := sp }
    let rType ← parseType
    let _ ← expectTok ")"
    return some { name := none, typeAnn := some rType, span := sp }
  let rType ← parseType
  return some { name := none, typeAnn := some rType, span := sp }

private partial def parseOptionalWhere : ParseM (List ZsExpr) := do
  let savedPos := (← get).pos
  skipNewlines
  if (← matchTok ["where"]).isNone then
    modify fun st => { st with pos := savedPos }
    return []
  let _ ← expectTok "(" (some "Expected '(' after 'where'")
  let mut clauses : List ZsExpr := []
  if (← peekTok 0).kind != ")" then
    while true do
      let c ← parsePredicateOrExpr
      clauses := clauses ++ [c]
      if (← matchTok [","]).isNone then
        break
      if (← peekTok 0).kind == ")" then
        break
  let _ ← expectTok ")"
  return clauses

mutual
private partial def parseBlock : ParseM (List ZsStmt) := do
  let _ ← expectTok "{"
  skipNewlines
  let mut stmts : List ZsStmt := []
  while (← peekTok 0).kind != "}" && (← peekTok 0).kind != "EOF" do
    let st ← parseStmt
    stmts := stmts ++ [st]
    skipNewlines
  let _ ← expectTok "}"
  return stmts

private partial def parseStmt : ParseM ZsStmt := do
  let tok ← peekTok 0
  if tok.kind == "let" then
    parseLetStmt
  else if tok.kind == "must" then
    parseMustStmt
  else if tok.kind == "if" then
    parseIfStmt
  else if tok.kind == "while" then
    parseWhileStmt
  else if tok.kind == "return" then
    parseReturnStmt
  else
    parseAssignOrExprStmt

private partial def parseLetStmt : ParseM ZsStmt := do
  let kw ← expectTok "let"
  let nameTok ← expectTok "IDENT" (some "Expected variable name after 'let'")
  let tAnn ←
    if (← matchTok [":"]).isSome then
      some <$> parseType
    else
      pure none
  let init ←
    if (← matchTok ["="]).isSome then
      some <$> parseExpr 1
    else
      pure none
  expectStmtEnd
  return .letStmt nameTok.value tAnn init kw.span

private partial def parseMustStmt : ParseM ZsStmt := do
  let kw ← expectTok "must"
  let _ ← expectTok "(" (some "Expected '(' after 'must'")
  if (← peekTok 0).kind == "IDENT" && (← peekTok 1).kind == ":" then
    let subjTok ← advanceTok
    let _ ← expectTok ":"
    let predT ← parseType
    let _ ← expectTok ")"
    expectStmtEnd
    let desugared := typeCheckToExpr (.ident subjTok.value subjTok.span) predT
    return .mustStmt desugared (some subjTok.value) (some predT) kw.span
  let expr ← parseExpr 1
  let _ ← expectTok ")"
  expectStmtEnd
  return .mustStmt expr none none kw.span

private partial def parseIfStmt : ParseM ZsStmt := do
  let kw ← expectTok "if"
  let cond ← parseExpr 1
  skipNewlines
  let thenBody ← parseBlock
  let savedPos := (← get).pos
  skipNewlines
  let mut elseBody : List ZsStmt := []
  if (← matchTok ["else"]).isSome then
    skipNewlines
    if (← peekTok 0).kind == "if" then
      let nestedIf ← parseIfStmt
      elseBody := [nestedIf]
    else
      elseBody ← parseBlock
  else
    modify fun st => { st with pos := savedPos }
  return .ifStmt cond thenBody elseBody kw.span

private partial def parseWhileStmt : ParseM ZsStmt := do
  let kw ← expectTok "while"
  let cond ← parseExpr 1
  let mut invariants : List ZsExpr := []
  skipNewlines
  if (← matchTok ["invariant"]).isSome then
    let _ ← expectTok "(" (some "Expected '(' after 'invariant'")
    if (← peekTok 0).kind != ")" then
      while true do
        let inv ← parsePredicateOrExpr
        invariants := invariants ++ [inv]
        if (← matchTok [","]).isNone then
          break
        if (← peekTok 0).kind == ")" then
          break
    let _ ← expectTok ")"
    skipNewlines
  let body ← parseBlock
  return .whileStmt cond invariants body kw.span

private partial def parseReturnStmt : ParseM ZsStmt := do
  let kw ← expectTok "return"
  let nextKind := (← peekTok 0).kind
  if nextKind == "NL" || nextKind == "}" || nextKind == "EOF" then
    expectStmtEnd
    return .returnStmt none kw.span
  if nextKind == "(" && (← peekTok 1).kind == ")" then
    let _ ← advanceTok
    let _ ← advanceTok
    expectStmtEnd
    return .returnStmt none kw.span
  let val ← parseExpr 1
  expectStmtEnd
  return .returnStmt (some val) kw.span

private partial def parseAssignOrExprStmt : ParseM ZsStmt := do
  let startSpan := (← peekTok 0).span
  let expr ← parseExpr 1
  if (← matchTok ["="]).isSome then
    if !isAssignablePlace expr then
      parseFail startSpan "Invalid assignment target (must be variable, array element 'arr[i]', or dereference '@ref')"
    let rhs ← parseExpr 1
    expectStmtEnd
    return .assignStmt expr rhs startSpan
  match expr with
  | .call _ _ _ =>
      expectStmtEnd
      return .exprStmt expr startSpan
  | _ =>
      parseFail startSpan "Standalone expression is not a valid statement (expected call or assignment)"
end

private partial def parseConstDecl : ParseM ZsTopDecl := do
  let kw ← expectTok "const"
  let nameTok ← expectTok "IDENT" (some "Expected constant name after 'const'")
  let tAnn ←
    if (← matchTok [":"]).isSome then
      some <$> parseType
    else
      pure none
  let _ ← expectTok "=" (some "Expected '=' in const declaration")
  let val ← parseExpr 1
  expectStmtEnd
  return .constDecl nameTok.value tAnn val kw.span

private def parseStructDecl : ParseM ZsTopDecl := do
  let kw ← expectTok "struct"
  let name ← expectTok "IDENT"
  skipNewlines
  let _ ← expectTok "{"
  skipNewlines
  let mut fields : Array ZsParam := #[]
  while (← peekTok).kind != "}" do
    let f ← expectTok "IDENT" (some "Expected struct field name")
    let ty ← if (← matchTok [":"]).isSome then parseType else pure (.named "u64" [] f.span)
    fields := fields.push { name := f.value, typeAnn := some ty, span := f.span }
    if (← matchTok [","]).isSome then skipNewlines else expectStmtEnd
  let _ ← expectTok "}"
  return .structDecl name.value fields.toList kw.span

private partial def parseMemDecl : ParseM ZsTopDecl := do
  let kw ← expectTok "mem"
  let nameTok ← expectTok "IDENT" (some "Expected memory array name after 'mem'")
  let _ ← expectTok "[" (some "Expected '[' with array capacity in 'mem' declaration")
  let sizeTok ← expectTok "INT" (some "Expected integer capacity inside 'mem name[N]'")
  let size := parseIntValue sizeTok.value
  if size == 0 || size > maxU64Nat then
    parseFail sizeTok.span "Memory capacity must be > 0"
  let _ ← expectTok "]"
  let elemType ←
    if (← matchTok [":"]).isSome then
      parseType
    else
      pure (.named "u64" [] kw.span)
  expectStmtEnd
  return .memDecl nameTok.value size elemType kw.span

private partial def parsePredDecl : ParseM ZsTopDecl := do
  let kw ← expectTok "pred"
  let nameTok ← expectTok "IDENT" (some "Expected predicate name after 'pred'")
  let params ← parseParamList
  if params.isEmpty then
    parseFail kw.span "Predicate must take at least one parameter"
  skipNewlines
  let _ ← expectTok "{" (some "Expected '{' starting predicate body")
  skipNewlines
  if (← peekTok 0).kind == "return" then
    let _ ← advanceTok
  let body ← parseExpr 1
  skipNewlines
  let _ ← expectTok "}" (some "Expected '}' after predicate body expression")
  skipNewlines
  return .predDecl nameTok.value params body kw.span

private partial def parseExtDecl : ParseM ZsTopDecl := do
  let kw ← expectTok "ext"
  let _ ← expectTok "fn" (some "Expected 'fn' after 'ext'")
  let nameTok ← expectTok "IDENT" (some "Expected function name after 'ext fn'")
  let params ← parseParamList
  let ret ← parseOptionalReturnSpec
  let whereClauses ← parseOptionalWhere
  expectStmtEnd
  return .extFnDecl nameTok.value params ret whereClauses kw.span

private partial def parseFnDecl : ParseM ZsTopDecl := do
  let kw ← expectTok "fn"
  let nameTok ← expectTok "IDENT" (some "Expected function name after 'fn'")
  let params ← parseParamList
  let ret ← parseOptionalReturnSpec
  let whereClauses ← parseOptionalWhere
  skipNewlines
  let body ← parseBlock
  return .fnDecl nameTok.value params ret whereClauses body kw.span

private partial def parseImportDecl : ParseM ZsImportDecl := do
  let kw ← expectTok "import"
  let modTok ← expectTok "IDENT" (some "Expected module identifier after 'import'")
  expectStmtEnd
  return { moduleName := modTok.value, span := kw.span }

private partial def parseTopDecl : ParseM ZsTopDecl := do
  let tok ← peekTok 0
  if tok.kind == "import" then
    parseFail tok.span "'import' declarations must appear at the top of the module before other declarations"
  else if tok.kind == "const" then parseConstDecl
  else if tok.kind == "struct" then parseStructDecl
  else if tok.kind == "mem" then parseMemDecl
  else if tok.kind == "pred" then parsePredDecl
  else if tok.kind == "ext" then parseExtDecl
  else if tok.kind == "fn" then parseFnDecl
  else
    let shown := if tok.value.isEmpty then tok.kind else tok.value
    parseFail tok.span s!"Expected top-level declaration ('import', 'fn', 'pred', 'const', 'struct', 'mem', 'ext'), got '{shown}'"

private partial def parseProgramM : ParseM ZsProgram := do
  let mut imports : List ZsImportDecl := []
  let mut seenImports : List String := []
  skipNewlines
  while (← peekTok 0).kind == "import" do
    let imp ← parseImportDecl
    if seenImports.contains imp.moduleName then
      parseFail imp.span s!"Duplicate import '{imp.moduleName}'"
    seenImports := seenImports ++ [imp.moduleName]
    imports := imports ++ [imp]
    skipNewlines
  let mut decls : List ZsTopDecl := []
  while (← peekTok 0).kind != "EOF" do
    let d ← parseTopDecl
    decls := decls ++ [d]
    skipNewlines
  return { imports, decls }

def parseTokens (tokens : Array ZsToken) : Except String ZsProgram := do
  let (prog, _) ← parseProgramM.run { tokens, pos := 0 }
  return prog

def parseProgram (source : String) : Except String ZsProgram := do
  let toks ← tokenize source
  parseTokens toks

end Zensin.Frontend
