/- Native Lean 4 CLI Proving Compiler Driver (`lake exe zensin`).

   Implements the end-to-end Trusted Computing Base (TCB) inside Lean 4:
   1. Parses `.zs` via `Zensin.Frontend.parseProgram` (`Parser.lean`).
   2. Typechecks, verifies definite assignment, extracts obligations, and lowers to
      `Zensin.ModuleIR` via `Zensin.Frontend.analyzeProgram` / `lowerToModuleIR` (`Sema.lean`).
   3. Emits `build/lean/Gen/<Mod>.lean` and `build/lean/Gate/<Mod>Gate.lean` (`EmitLean.lean`).
   4. Invokes the Lean 4 kernel (`lake build +Gate.<Mod>Gate`) + `Zensin.AxiomAudit`.
   5. Unlocks and emits Freestanding C11 (`build/c/<stem>.c`) directly via
      `Zensin.emitVerifiedModuleC11WithMeta` / `emitVerifiedC11` (`CLowering.lean` / `CompileC.lean`),
      quarantining (unlinking) C11 outputs immediately whenever any obligation or axiom check fails. -/

import Zensin.AST
import Zensin.CLowering
import Zensin.Parser
import Zensin.Sema
import Zensin.EmitLean

namespace Zensin.CLI

open System
open Zensin.Frontend

/- =========================================================================
   Pure FIPS 180-4 SHA-256 Digest (LF-Normalized UTF-8)
   ========================================================================= -/

private def sha256K : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2
]

@[inline] private def rotr32 (x : UInt32) (n : UInt32) : UInt32 :=
  (x >>> n) ||| (x <<< (32 - n))

private def u32ToHex8 (x : UInt32) : String :=
  let hexDigits := #['0','1','2','3','4','5','6','7','8','9','a','b','c','d','e','f']
  Id.run do
    let mut chars : List Char := []
    for i in [0:8] do
      let shift : UInt32 := UInt32.ofNat ((7 - i) * 4)
      let nib := ((x >>> shift) &&& 0xf).toNat
      chars := chars ++ [hexDigits[nib]!]
    return String.ofList chars

def sha256Bytes (msg : ByteArray) : String :=
  Id.run do
    let bitLen : UInt64 := UInt64.ofNat msg.size * 8
    let mut padded := msg.push 0x80
    while padded.size % 64 != 56 do
      padded := padded.push 0x00
    for i in [0:8] do
      let shift : UInt64 := UInt64.ofNat ((7 - i) * 8)
      padded := padded.push ((bitLen >>> shift) &&& 0xff).toUInt8

    let mut h0 : UInt32 := 0x6a09e667
    let mut h1 : UInt32 := 0xbb67ae85
    let mut h2 : UInt32 := 0x3c6ef372
    let mut h3 : UInt32 := 0xa54ff53a
    let mut h4 : UInt32 := 0x510e527f
    let mut h5 : UInt32 := 0x9b05688c
    let mut h6 : UInt32 := 0x1f83d9ab
    let mut h7 : UInt32 := 0x5be0cd19

    let numBlocks := padded.size / 64
    for blk in [0:numBlocks] do
      let base := blk * 64
      let mut w : Array UInt32 := Array.replicate 64 0
      for t in [0:16] do
        let off := base + t * 4
        let b0 := padded[off]!.toUInt32
        let b1 := padded[off + 1]!.toUInt32
        let b2 := padded[off + 2]!.toUInt32
        let b3 := padded[off + 3]!.toUInt32
        w := w.set! t ((b0 <<< 24) ||| (b1 <<< 16) ||| (b2 <<< 8) ||| b3)
      for t in [16:64] do
        let w15 := w[t - 15]!
        let w2 := w[t - 2]!
        let s0 := rotr32 w15 7 ^^^ rotr32 w15 18 ^^^ (w15 >>> 3)
        let s1 := rotr32 w2 17 ^^^ rotr32 w2 19 ^^^ (w2 >>> 10)
        w := w.set! t (w[t - 16]! + s0 + w[t - 7]! + s1)

      let mut a := h0
      let mut b := h1
      let mut c := h2
      let mut d := h3
      let mut e := h4
      let mut f := h5
      let mut g := h6
      let mut h := h7

      for t in [0:64] do
        let s1 := rotr32 e 6 ^^^ rotr32 e 11 ^^^ rotr32 e 25
        let ch := (e &&& f) ^^^ ((~~~e) &&& g)
        let temp1 := h + s1 + ch + sha256K[t]! + w[t]!
        let s0 := rotr32 a 2 ^^^ rotr32 a 13 ^^^ rotr32 a 22
        let maj := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
        let temp2 := s0 + maj
        h := g
        g := f
        f := e
        e := d + temp1
        d := c
        c := b
        b := a
        a := temp1 + temp2

      h0 := h0 + a
      h1 := h1 + b
      h2 := h2 + c
      h3 := h3 + d
      h4 := h4 + e
      h5 := h5 + f
      h6 := h6 + g
      h7 := h7 + h

    return u32ToHex8 h0 ++ u32ToHex8 h1 ++ u32ToHex8 h2 ++ u32ToHex8 h3 ++
           u32ToHex8 h4 ++ u32ToHex8 h5 ++ u32ToHex8 h6 ++ u32ToHex8 h7

def normalizeLf (s : String) : String :=
  s.replace "\r\n" "\n"

def sha256Text (s : String) : String :=
  sha256Bytes (normalizeLf s).toUTF8

/- =========================================================================
   Module Naming, File I/O & JSON Formatting Helpers
   ========================================================================= -/

private def isAlnumChar (c : Char) : Bool :=
  ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') || ('0' ≤ c && c ≤ '9')

def toLeanModuleName (stem : String) : String :=
  Id.run do
    let mut parts : List String := []
    let mut cur : List Char := []
    for c in stem.toList do
      if isAlnumChar c then
        cur := cur ++ [c]
      else if !cur.isEmpty then
        parts := parts ++ [String.ofList cur]
        cur := []
    if !cur.isEmpty then
      parts := parts ++ [String.ofList cur]
    let camelParts := parts.map fun p =>
      match p.toList with
      | [] => ""
      | h :: t => String.ofList (h.toUpper :: t)
    let camel := String.intercalate "" camelParts
    match camel.toList with
    | [] => "Zs"
    | h :: _ => if '0' ≤ h && h ≤ '9' then "Zs" ++ camel else camel

def writeIfChangedBool (path : FilePath) (content : String) : IO Bool := do
  let norm := normalizeLf content
  let mut same := false
  if ← path.pathExists then
    try
      let existing ← IO.FS.readFile path
      if normalizeLf existing == norm then
        same := true
    catch _ => pure ()
  if !same then
    if let some parent := path.parent then
      IO.FS.createDirAll parent
    IO.FS.writeBinFile path norm.toUTF8
    return true
  return false

def writeIfChanged (path : FilePath) (content : String) : IO Unit := do
  let _ ← writeIfChangedBool path content
  pure ()

/-- Removes a stale build artifact during quarantine, returning `.error` with an explicit
    diagnostic if removal fails and the file still survives on disk. -/
def quarantineUnlink (path : FilePath) : IO (Except String Bool) := do
  if ← path.pathExists then
    try
      IO.FS.removeFile path
      return .ok true
    catch e =>
      if ← path.pathExists then
        return .error s!"Quarantine failed: unable to delete stale artifact '{path}': {e}"
      else
        return .ok false
  return .ok false

def unlinkTempBestEffort (path : FilePath) : IO Unit := do
  if ← path.pathExists then
    try
      IO.FS.removeFile path
    catch _ => pure ()

def removeGateOleans (lakeDir : FilePath) (modName : String) : IO (Except String Unit) := do
  let bases : List FilePath :=
    [ lakeDir / "lib" / "lean" / "Gate"
    , lakeDir / "lib" / "Gate"
    , lakeDir / "build" / "lib" / "lean" / "Gate"
    , lakeDir / "build" / "lib" / "Gate" ]
  let exts := [".olean", ".olean.server", ".olean.private", ".ilean", ".trace"]
  let mut errs : List String := []
  for b in bases do
    for ext in exts do
      match ← quarantineUnlink (b / s!"{modName}Gate{ext}") with
      | .ok _ => pure ()
      | .error msg => errs := errs ++ [msg]
  if errs.isEmpty then
    return .ok ()
  else
    return .error (String.intercalate "\n" errs)

private def isWsChar (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\r' || c == '\n'

private def strTrim (s : String) : String :=
  let cs := s.toList.dropWhile isWsChar
  String.ofList (cs.reverse.dropWhile isWsChar).reverse

private def strDropRight (s : String) (k : Nat) : String :=
  let cs := s.toList
  String.ofList (cs.take (cs.length - k))

private def strDropRightSlashes (s : String) : String :=
  String.ofList (s.toList.reverse.dropWhile (· == '/')).reverse

private def strContainsSub (s needle : String) : Bool :=
  if needle.isEmpty then true else (s.splitOn needle).length > 1

def relPosixPath (path root : FilePath) : String :=
  let pS := if System.Platform.isWindows then path.toString.replace "\\" "/" else path.toString
  let rS := strDropRightSlashes (if System.Platform.isWindows then root.toString.replace "\\" "/" else root.toString)
  let pref := rS ++ "/"
  if pS.startsWith pref then
    String.ofList (pS.toList.drop pref.toList.length)
  else
    pS

def jsonEscape (s : String) : String :=
  Id.run do
    let mut out : List Char := ['"']
    for c in s.toList do
      if c == '"' then out := out ++ ['\\', '"']
      else if c == '\\' then out := out ++ ['\\', '\\']
      else if c == '\n' then out := out ++ ['\\', 'n']
      else if c == '\r' then out := out ++ ['\\', 'r']
      else if c == '\t' then out := out ++ ['\\', 't']
      else if c.toNat < 32 then out := out ++ [' ']
      else out := out ++ [c]
    out := out ++ ['"']
    return String.ofList out

def jsonStrList (xs : List String) : String :=
  "[" ++ String.intercalate ", " (xs.map jsonEscape) ++ "]"

def jsonOptStr : Option String → String
  | none => "null"
  | some s => jsonEscape s

/- =========================================================================
   Lean Proof Source Comment Stripping, Header Import Parsing & Inspection
   ========================================================================= -/

/-- Strips `--` and nested `/- ... -/` Lean comments while preserving string/char literals and `\n` line numbers. -/
partial def stripLeanComments (source : String) : String :=
  Id.run do
    let chars := source.toList.toArray
    let n := chars.size
    let mut out : List Char := []
    let mut i : Nat := 0
    while i < n do
      let ch := chars[i]!
      if ch == '\'' then
        let prevIsIdent := i > 0 && (isAlnumChar chars[i - 1]! || chars[i - 1]! == '_' || chars[i - 1]! == '\'')
        if !prevIsIdent && i + 3 < n && chars[i + 1]! == '\\' && chars[i + 3]! == '\'' then
          out := out ++ [chars[i]!, chars[i + 1]!, chars[i + 2]!, chars[i + 3]!]
          i := i + 4
        else if !prevIsIdent && i + 2 < n && chars[i + 1]! != '\n' && chars[i + 2]! == '\'' then
          out := out ++ [chars[i]!, chars[i + 1]!, chars[i + 2]!]
          i := i + 3
        else
          out := out ++ [ch]
          i := i + 1
      else if ch == '"' then
        out := out ++ [ch]
        i := i + 1
        while i < n do
          let c2 := chars[i]!
          out := out ++ [c2]
          if c2 == '\\' && i + 1 < n then
            out := out ++ [chars[i + 1]!]
            i := i + 2
          else if c2 == '"' then
            i := i + 1
            break
          else
            i := i + 1
      else if ch == '-' && i + 1 < n && chars[i + 1]! == '-' then
        i := i + 2
        while i < n && chars[i]! != '\n' do
          i := i + 1
      else if ch == '/' && i + 1 < n && chars[i + 1]! == '-' then
        i := i + 2
        let mut depth : Nat := 1
        while i < n && depth > 0 do
          if chars[i]! == '/' && i + 1 < n && chars[i + 1]! == '-' then
            depth := depth + 1
            i := i + 2
          else if chars[i]! == '-' && i + 1 < n && chars[i + 1]! == '/' then
            depth := depth - 1
            i := i + 2
          else
            if chars[i]! == '\n' then
              out := out ++ ['\n']
            i := i + 1
        out := out ++ [' ']
      else
        out := out ++ [ch]
        i := i + 1
    return String.ofList out

private def isLeanIdentChar (c : Char) : Bool :=
  isAlnumChar c || c == '_' || c == '\''

private def isLeanModChar (c : Char) : Bool :=
  isLeanIdentChar c || c == '.' || c == '«' || c == '»'

private def tokenizeWords (line : String) : List String :=
  Id.run do
    let chars := line.toList.toArray
    let n := chars.size
    let mut words : List String := []
    let mut i : Nat := 0
    while i < n do
      let c := chars[i]!
      if isLeanIdentChar c then
        let mut cur : List Char := []
        while i < n && isLeanIdentChar chars[i]! do
          cur := cur ++ [chars[i]!]
          i := i + 1
        words := words ++ [String.ofList cur]
      else
        i := i + 1
    return words

private def tokenizeQualWords (line : String) : List String :=
  Id.run do
    let chars := line.toList.toArray
    let n := chars.size
    let mut words : List String := []
    let mut i : Nat := 0
    while i < n do
      let c := chars[i]!
      if isLeanModChar c then
        let mut cur : List Char := []
        while i < n && isLeanModChar chars[i]! do
          cur := cur ++ [chars[i]!]
          i := i + 1
        words := words ++ [String.ofList cur]
      else if c == ';' then
        words := words ++ [";"]
        i := i + 1
      else
        i := i + 1
    return words

/-- Extracts all leading Lean header imports (`prelude`, `[public] module`, `[public] [meta] import [all] Foo.Bar`,
    including `;`-separated imports and trailing comments) and returns `(imports, strippedBody)`. -/
partial def stripLeanImportDecls (source : String) : List String × String :=
  Id.run do
    let chars := source.toList.toArray
    let n := chars.size
    let mut i : Nat := 0
    let mut imports : List String := []

    let skipWsAndComments (startIdx : Nat) : Nat :=
      Id.run do
        let mut k := startIdx
        while k < n do
          let c := chars[k]!
          if c == ' ' || c == '\t' || c == '\r' || c == '\n' || c == ';' then
            k := k + 1
          else if c == '-' && k + 1 < n && chars[k + 1]! == '-' then
            k := k + 2
            while k < n && chars[k]! != '\n' do
              k := k + 1
          else if c == '/' && k + 1 < n && chars[k + 1]! == '-' then
            k := k + 2
            let mut depth : Nat := 1
            while k < n && depth > 0 do
              if chars[k]! == '/' && k + 1 < n && chars[k + 1]! == '-' then
                depth := depth + 1
                k := k + 2
              else if chars[k]! == '-' && k + 1 < n && chars[k + 1]! == '/' then
                depth := depth - 1
                k := k + 2
              else
                k := k + 1
          else
            break
        return k

    let readWord (startIdx : Nat) : String × Nat :=
      Id.run do
        let mut k := startIdx
        let mut cur : List Char := []
        while k < n && isLeanModChar chars[k]! do
          cur := cur ++ [chars[k]!]
          k := k + 1
        return (String.ofList cur, k)

    while true do
      let k0 := skipWsAndComments i
      if k0 >= n then
        i := k0
        break
      let (w0, k1) := readWord k0
      if w0 == "prelude" || w0 == "module" then
        i := k1
      else if w0 == "public" || w0 == "meta" || w0 == "import" then
        let mut kw := w0
        let mut curK := k1
        if kw == "public" then
          let kNext := skipWsAndComments curK
          let (wNext, kAfter) := readWord kNext
          if wNext == "module" then
            i := kAfter
            continue
          kw := wNext
          curK := kAfter
        if kw == "meta" then
          let kNext := skipWsAndComments curK
          let (wNext, kAfter) := readWord kNext
          kw := wNext
          curK := kAfter
        if kw == "import" then
          let kNext := skipWsAndComments curK
          let (wMod0, kAfter0) := readWord kNext
          let (modName, kEnd) :=
            if wMod0 == "all" then
              let kN2 := skipWsAndComments kAfter0
              readWord kN2
            else
              (wMod0, kAfter0)
          if !modName.isEmpty then
            if !imports.contains modName then
              imports := imports ++ [modName]
            i := kEnd
          else
            i := k0
            break
        else
          i := k0
          break
      else
        i := k0
        break

    let mut rem : List Char := []
    let mut m := i
    while m < n do
      rem := rem ++ [chars[m]!]
      m := m + 1
    return (imports, String.ofList rem)

structure ProofInspection where
  namespaces      : List String := []
  customOverrides : List String := []
  authoredTheorems : List String := []
  forbiddenTokens : List (Nat × String) := []

def findForbiddenTokens (cleanText : String) : List (Nat × String) :=
  Id.run do
    let mut out : List (Nat × String) := []
    let mut lineNo : Nat := 1
    for ln in cleanText.splitOn "\n" do
      let words := tokenizeWords ln
      for bad in ["sorry", "sorryAx", "admit", "axiom"] do
        if words.contains bad then
          out := out ++ [(lineNo, bad)]
      lineNo := lineNo + 1
    return out

def inspectAuthoredProofText (rawProof : String) (knownObIds : List String) : ProofInspection :=
  Id.run do
    let clean := stripLeanComments rawProof
    let forbidden := findForbiddenTokens clean
    let mut namespaces : List String := []
    let mut customOverrides : List String := []
    let mut authoredTheorems : List String := []

    for ln in clean.splitOn "\n" do
      let qwords := tokenizeQualWords ln
      match qwords with
      | "namespace" :: nsName :: _ =>
          if nsName != ";" && !namespaces.contains nsName then
            namespaces := namespaces ++ [nsName]
      | _ => pure ()

      -- Strip optional leading `@[...]` attributes before scanning modifiers + `theorem`/`lemma`
      let trimmed := ln.dropWhile (fun c => c == ' ' || c == '\t') |>.toString
      let afterAttr :=
        if trimmed.startsWith "@[" then
          match trimmed.splitOn "]" with
          | _ :: rest => (String.intercalate "]" rest).dropWhile (fun c => c == ' ' || c == '\t') |>.toString
          | [] => trimmed
        else trimmed
      let declWords := tokenizeWords afterAttr
      let rec checkDecl (isPriv : Bool) : List String → Option (Bool × String)
        | "private" :: rest => checkDecl true rest
        | "public" :: rest | "protected" :: rest | "noncomputable" :: rest => checkDecl isPriv rest
        | "theorem" :: tname :: _ => some (isPriv, tname)
        | "lemma" :: tname :: _ => some (isPriv, tname)
        | _ => none
      if let some (isPriv, tname) := checkDecl false declWords then
        if tname.endsWith "_proof" then
          let obId := strDropRight tname "_proof".length
          if knownObIds.contains obId then
            if !customOverrides.contains obId then
              customOverrides := customOverrides ++ [obId]
          else if !isPriv && !authoredTheorems.contains tname then
            authoredTheorems := authoredTheorems ++ [tname]
        else if !isPriv && !authoredTheorems.contains tname then
          authoredTheorems := authoredTheorems ++ [tname]

    return { namespaces, customOverrides, authoredTheorems, forbiddenTokens := forbidden }

partial def discoverTransitiveProofDeps
    (primaryProof : FilePath)
    (searchBases : List FilePath) : IO (List String × List (Nat × String)) := do
  let skipPkgs := ["Std", "Init", "Lean", "Zensin", "Gen", "Gate"]
  let mut visited : List String := []
  let mut depMods : List String := []
  let mut depForbidden : List (Nat × String) := []
  let mut queue : List FilePath := [primaryProof]

  while !queue.isEmpty do
    let cur := queue.head!
    queue := queue.tail!
    let curKey := cur.toString
    if !visited.contains curKey && (← cur.pathExists) then
      visited := visited ++ [curKey]
      let raw ← IO.FS.readFile cur
      if curKey != primaryProof.toString then
        let clean := stripLeanComments raw
        depForbidden := depForbidden ++ findForbiddenTokens clean
      let (imps, _) := stripLeanImportDecls raw
      for imp in imps do
        let cleanImp := (imp.replace "«" "").replace "»" ""
        let topPkg := (cleanImp.splitOn ".").headD ""
        if !skipPkgs.contains topPkg then
          let segs := cleanImp.splitOn "."
          let relFile : FilePath :=
            match segs with
            | [] => FilePath.mk (imp ++ ".lean")
            | h :: t =>
                let baseP := t.foldl (fun acc s => acc / s) (FilePath.mk h)
                FilePath.mk (baseP.toString ++ ".lean")
          let mut foundDep : Option FilePath := none
          for base in searchBases do
            let cand := base / relFile
            if foundDep.isNone && (← cand.pathExists) then
              foundDep := some cand
          if let some depPath := foundDep then
            if !depMods.contains imp then
              depMods := depMods ++ [imp]
            if !visited.contains depPath.toString then
              queue := queue ++ [depPath]
  return (depMods, depForbidden)

/- =========================================================================
   AxiomAudit Output Parsing & Gate Obligation Line Mapping
   ========================================================================= -/

def parseSemanticAxiomOk (lakeOutput targetSym : String) : Option (List String) :=
  Id.run do
    let marker := "ZENSIN_AXIOM_AUDIT_OK"
    for rawLine in lakeOutput.splitOn "\n" do
      let ln := strTrim rawLine
      match ln.splitOn marker with
      | _ :: afterRaw :: restMarker =>
          let after := strTrim (String.intercalate marker (afterRaw :: restMarker))
          match after.splitOn ":" with
          | symPart :: rest =>
              if !rest.isEmpty then
                let sym := strTrim symPart
                let rawBracket := strTrim (String.intercalate ":" rest)
                if sym == targetSym then
                  let inner :=
                    let s1 := if rawBracket.startsWith "[" then String.ofList (rawBracket.toList.drop 1) else rawBracket
                    let s2 := if s1.endsWith "]" then strDropRight s1 1 else s1
                    strTrim s2
                  if inner == "(none)" || inner.isEmpty then
                    return some []
                  else
                    let axs := (inner.splitOn ",").map strTrim |>.filter (!·.isEmpty)
                    return some axs
          | [] => pure ()
      | _ => pure ()
    return none

private def extractQuotedAfter (text marker : String) : List String :=
  Id.run do
    let parts := text.splitOn marker
    let mut acc : List String := []
    for seg in parts.drop 1 do
      match seg.splitOn "'" with
      | ax :: _ =>
          if !ax.isEmpty && !acc.contains ax then
            acc := acc ++ [ax]
      | [] => pure ()
    return acc

def extractUnauthorizedAxioms (lakeOutput : String) : List String :=
  let u1 := extractQuotedAfter lakeOutput "FORBIDDEN AXIOM '"
  let u2 := extractQuotedAfter lakeOutput "UNAUTHORIZED AXIOM '"
  let u3 := extractQuotedAfter lakeOutput "FORBIDDEN UNSAFE AXIOM '"
  let u4 := extractQuotedAfter lakeOutput "FORGED BV_DECIDE CERTIFICATE REJECTED: '"
  strSetUnion (strSetUnion (strSetUnion u1 u2) u3) u4

private def parseLeadingNat? (s : String) : Option Nat :=
  let digits := s.takeWhile (fun c => '0' ≤ c && c ≤ '9') |>.toString
  if digits.isEmpty then none
  else some (digits.toList.foldl (fun acc c => acc * 10 + (c.toNat - '0'.toNat)) 0)

def mapGateErrorsToObligations (gateText gateFileName lakeOutput : String) : List String :=
  Id.run do
    let lines := gateText.splitOn "\n"
    let mut obRanges : List (Nat × Nat × String) := []
    let mut curOb : Option String := none
    let mut curStart : Nat := 1
    let mut idx : Nat := 1
    for ln in lines do
      let ws := tokenizeWords ln
      match ws with
      | "theorem" :: tname :: _ =>
          if tname.endsWith "_gate" && strContainsSub tname "_ob_" then
            if let some prevOb := curOb then
              obRanges := obRanges ++ [(curStart, idx - 1, prevOb)]
            curOb := some (strDropRight tname "_gate".length)
            curStart := if idx > 2 then idx - 2 else 1
          else if tname == "verified_module" then
            if let some prevOb := curOb then
              obRanges := obRanges ++ [(curStart, idx - 1, prevOb)]
              curOb := none
      | _ => pure ()
      idx := idx + 1
    if let some prevOb := curOb then
      obRanges := obRanges ++ [(curStart, lines.length, prevOb)]

    let mut failed : List String := []
    let needle := gateFileName ++ ":"
    for errLn in lakeOutput.splitOn "\n" do
      if strContainsSub errLn "error:" && strContainsSub errLn needle then
        let segs := errLn.splitOn needle
        for seg in segs.drop 1 do
          if let some errLine := parseLeadingNat? seg then
            for (lo, hi, obId) in obRanges do
              if lo ≤ errLine && errLine ≤ hi && !failed.contains obId then
                failed := failed ++ [obId]

    -- Also scan any `<ob_id>_proof` mention in `lakeOutput`
    for w in tokenizeWords lakeOutput do
      if w.endsWith "_proof" && strContainsSub w "_ob_" then
        let obId := strDropRight w "_proof".length
        if !failed.contains obId then
          failed := failed ++ [obId]
    return failed

/- =========================================================================
   Build Result Record & Subprocess Helpers
   ========================================================================= -/

structure CliModuleResult where
  moduleName         : String
  stem               : String
  sourcePath         : String
  sourceSha256       : String
  genLeanPath        : String
  genLeanSha256      : String := ""
  gateLeanPath       : String
  gateModule         : String
  verified           : Bool := false
  quarantined        : Bool := false
  obligationsTotal   : Nat := 0
  customOverrides    : List String := []
  authoredTheorems   : List String := []
  verifiedAxioms     : List String := []
  unauthorizedAxioms : List String := []
  forbiddenTokens    : List (Nat × String) := []
  failedObligations  : List String := []
  cPath              : Option String := none
  cSha256            : Option String := none
  errorMessage       : Option String := none

def encodeModuleResultJson (r : CliModuleResult) : String :=
  let forbJson :=
    "[" ++ String.intercalate ", "
      (r.forbiddenTokens.map fun (ln, tok) => s!"[{ln}, {jsonEscape tok}]") ++ "]"
  let fields : List String :=
    [ s!"\"module_name\": {jsonEscape r.moduleName}"
    , s!"\"stem\": {jsonEscape r.stem}"
    , s!"\"source_path\": {jsonEscape r.sourcePath}"
    , s!"\"source_sha256\": {jsonEscape r.sourceSha256}"
    , s!"\"gen_lean_path\": {jsonEscape r.genLeanPath}"
    , s!"\"gen_lean_sha256\": {jsonEscape r.genLeanSha256}"
    , s!"\"gate_lean_path\": {jsonEscape r.gateLeanPath}"
    , s!"\"gate_module\": {jsonEscape r.gateModule}"
    , s!"\"verified\": {if r.verified then "true" else "false"}"
    , s!"\"quarantined\": {if r.quarantined then "true" else "false"}"
    , s!"\"obligations_total\": {r.obligationsTotal}"
    , s!"\"custom_overrides\": {jsonStrList r.customOverrides}"
    , s!"\"authored_theorems\": {jsonStrList r.authoredTheorems}"
    , s!"\"verified_axioms\": {jsonStrList r.verifiedAxioms}"
    , s!"\"unauthorized_axioms\": {jsonStrList r.unauthorizedAxioms}"
    , s!"\"forbidden_tokens\": {forbJson}"
    , s!"\"failed_obligations\": {jsonStrList r.failedObligations}"
    , s!"\"c_path\": {jsonOptStr r.cPath}"
    , s!"\"c_sha256\": {jsonOptStr r.cSha256}"
    , s!"\"error_message\": {jsonOptStr r.errorMessage}" ]
  "{" ++ String.intercalate ", " fields ++ "}"

def encodeBuildResultsJson (results : List CliModuleResult) : String :=
  "{\n  \"engine\": \"lean4-zensin\",\n  \"results\": [\n    " ++
  String.intercalate ",\n    " (results.map encodeModuleResultJson) ++
  "\n  ]\n}\n"

def invokeSubprocess (cmd : String) (args : Array String) (cwd : Option FilePath := none) :
    IO (Bool × String) := do
  try
    let out ← IO.Process.output {
      cmd := cmd
      args := args
      cwd := cwd
    }
    let combined := strTrim (out.stdout ++ "\n" ++ out.stderr)
    return (out.exitCode == 0, combined)
  catch e =>
    return (false, s!"Failed to execute Lean 4 kernel: {e}")

/- =========================================================================
   End-to-End Lean-Hosted `build` & `verify-stdin` Execution
   ========================================================================= -/

structure PreparedModule where
  res       : CliModuleResult
  checked   : CheckedZsProgram
  modIR     : Zensin.ModuleIR
  gateText  : String
  relLabel  : String
  cDestPath : FilePath

structure BuildCliOpts where
  sources        : List FilePath := []
  sourceLabels   : List String := []
  projectRoot    : FilePath := "."
  workspaceDir   : FilePath := "."
  buildDir       : FilePath := "build"
  proofsDir      : FilePath := "proofs"
  lakeBin        : String := "lake"
  lineDirectives : Bool := true
  emitC          : Bool := true
  reconfigure    : Bool := false
  jsonOut        : Option FilePath := none

private def finalizeAfterLake (prep : PreparedModule) (lakeOut : String)
    (opts : BuildCliOpts) : IO CliModuleResult := do
  let r0 := prep.res
  let verifiedSym := s!"{r0.gateModule}.verified_module"
  let parsedAxioms := parseSemanticAxiomOk lakeOut verifiedSym
  if parsedAxioms.isNone || !r0.forbiddenTokens.isEmpty then
    let qRes ← quarantineUnlink prep.cDestPath
    let mut unauth := extractUnauthorizedAxioms lakeOut
    if r0.forbiddenTokens.any (fun (_, t) => t == "sorry" || t == "sorryAx") then
      if !unauth.contains "sorryAx" then
        unauth := unauth ++ ["sorryAx"]
    let gateFname := (FilePath.mk r0.gateLeanPath).fileName.getD s!"{r0.moduleName}Gate.lean"
    let failedObs := mapGateErrorsToObligations prep.gateText gateFname lakeOut
    let baseMsg :=
      if parsedAxioms.isNone then
        s!"Lean 4 kernel exited 0 but Zensin.AxiomAudit confirmation was missing for '{verifiedSym}'.\n{lakeOut}"
      else
        s!"Lean 4 kernel / AxiomAudit rejected {r0.gateModule}:\n{lakeOut}"
    let (qOk, fullMsg) :=
      match qRes with
      | .ok _ => (true, baseMsg)
      | .error qErr => (false, s!"{baseMsg}\n{qErr}")
    return { r0 with
      verified := false
      quarantined := qOk
      unauthorizedAxioms := unauth
      failedObligations := failedObs
      errorMessage := some fullMsg }

  let axs := parsedAxioms.getD []
  let mut cPathStr : Option String := none
  let mut cShaStr : Option String := none
  if opts.emitC then
    let cMeta : Zensin.C11EmitMeta :=
      { lineDirectives := opts.lineDirectives
        sourceLabel := some prep.relLabel
        sourceSha256 := some r0.sourceSha256
        gateModule := some r0.gateModule }
    let cCode := Zensin.emitVerifiedModuleC11WithMeta prep.modIR cMeta
    writeIfChanged prep.cDestPath cCode
    cPathStr := some prep.cDestPath.toString
    cShaStr := some (sha256Text cCode)

  return { r0 with
    verified := true
    quarantined := false
    verifiedAxioms := axs
    cPath := cPathStr
    cSha256 := cShaStr
    errorMessage := none }

private def recordLakeFailure (prep : PreparedModule) (lakeOut : String) : IO CliModuleResult := do
  let r0 := prep.res
  let qRes ← quarantineUnlink prep.cDestPath
  let mut unauth := extractUnauthorizedAxioms lakeOut
  if r0.forbiddenTokens.any (fun (_, t) => t == "sorry" || t == "sorryAx") then
    if !unauth.contains "sorryAx" then
      unauth := unauth ++ ["sorryAx"]
  let gateFname := (FilePath.mk r0.gateLeanPath).fileName.getD s!"{r0.moduleName}Gate.lean"
  let failedObs := mapGateErrorsToObligations prep.gateText gateFname lakeOut
  let baseMsg := s!"Lean 4 kernel / AxiomAudit rejected {r0.gateModule}:\n{lakeOut}"
  let (qOk, fullMsg) :=
    match qRes with
    | .ok _ => (true, baseMsg)
    | .error qErr => (false, s!"{baseMsg}\n{qErr}")
  return { r0 with
    verified := false
    quarantined := qOk
    unauthorizedAxioms := unauth
    failedObligations := failedObs
    errorMessage := some fullMsg }

/-- Normalizes path separators and drive-letter casing ONLY on Windows (`isWin = true`).
    On POSIX (`isWin = false`), literal backslashes in filenames are valid and preserved verbatim. -/
def normalizePlatformPath (p : String) (isWin : Bool := System.Platform.isWindows) : String :=
  if isWin then
    let s := p.replace "\\" "/"
    match s.toList with
    | d :: ':' :: '/' :: rest =>
        if 'a' ≤ d && d ≤ 'z' then String.ofList (d.toUpper :: ':' :: '/' :: rest) else s
    | _ => s
  else
    p

/-- Resolves a case-preserving canonical physical file identity via `IO.FS.realPath`
    (`realpath(3)` on POSIX, `GetFinalPathNameByHandleW` on Windows). Never lowercases
    file or directory names and never rewrites backslashes on POSIX. -/
def canonicalSourceIdentity (sp : FilePath) : IO String := do
  if ← sp.pathExists then
    try
      let rp ← IO.FS.realPath sp
      return normalizePlatformPath rp.toString
    catch _ =>
      return normalizePlatformPath sp.toString
  else
    match sp.parent, sp.fileName with
    | some par, some fname =>
        if ← par.pathExists then
          try
            let rpar ← IO.FS.realPath par
            return normalizePlatformPath (rpar / fname).toString
          catch _ =>
            return normalizePlatformPath sp.toString
        else
          return normalizePlatformPath sp.toString
    | _, _ =>
        return normalizePlatformPath sp.toString

structure ResolvedSourceInput where
  path    : FilePath
  label   : String
  canonId : String

structure SourceCollision where
  prevPath : FilePath
  currPath : FilePath
  message  : String

/-- Deduplicates identical physical files (`canonId`) while rejecting normalized Lean module-name,
    case-insensitive module-name, and case-insensitive output-stem collisions across distinct files. -/
def partitionBuildSources (inputs : List ResolvedSourceInput) :
    Except SourceCollision (List (FilePath × String)) := Id.run do
  let mut uniqueSources : List (FilePath × String) := []
  let mut seenCanonIds : List String := []
  let mut seenByMod : AssocList FilePath := []
  let mut seenByModLower : AssocList (String × FilePath) := []
  let mut seenByStemLower : AssocList FilePath := []

  for inp in inputs do
    if seenCanonIds.contains inp.canonId then
      continue
    let sp := inp.path
    let stem := sp.fileStem.getD "zs_module"
    let stemKey := stem.toLower
    let modName := toLeanModuleName stem
    let modLower := modName.toLower

    if let some prevSp := assocFind? seenByMod modName then
      return .error {
        prevPath := prevSp
        currPath := sp
        message := s!"Module name collision '{modName}' between '{prevSp}' and '{sp}' (generated specifications and gates would overwrite one another)."
      }

    if let some prevSp := assocFind? seenByStemLower stemKey then
      return .error {
        prevPath := prevSp
        currPath := sp
        message := s!"Output stem collision '{stem}' between '{prevSp}' and '{sp}'."
      }

    if let some (prevMod, prevSp) := assocFind? seenByModLower modLower then
      return .error {
        prevPath := prevSp
        currPath := sp
        message := s!"Case-insensitive module name collision ('{prevMod}' vs '{modName}') between '{prevSp}' and '{sp}'."
      }

    seenCanonIds := seenCanonIds ++ [inp.canonId]
    seenByMod := assocSet seenByMod modName sp
    seenByModLower := assocSet seenByModLower modLower (modName, sp)
    seenByStemLower := assocSet seenByStemLower stemKey sp
    uniqueSources := uniqueSources ++ [(sp, inp.label)]

  return .ok uniqueSources

private def reportBuildCollision
    (opts : BuildCliOpts) (genDir gateDir : FilePath)
    (prevSp sp : FilePath) (errMsg : String) : IO UInt32 := do
  -- Scope quarantine strictly to the colliding sources (never delete unrelated modules' C outputs!)
  let prevStem := prevSp.fileStem.getD "zs_module"
  let currStem := sp.fileStem.getD "zs_module"
  let targetStemLowers := [prevStem.toLower, currStem.toLower]
  let targetModLowers := [(toLeanModuleName prevStem).toLower, (toLeanModuleName currStem).toLower]
  let mut affected : List FilePath := []
  for s in [prevSp, sp] ++ opts.sources do
    let sStem := s.fileStem.getD "zs_module"
    let sModLow := (toLeanModuleName sStem).toLower
    let isColliding :=
      targetStemLowers.contains sStem.toLower || targetModLowers.contains sModLow
    if isColliding && !affected.any (fun x => x.toString == s.toString) then
      affected := affected ++ [s]
  let mut unlinkErrs : List String := []
  for csp in affected do
    match ← quarantineUnlink (opts.buildDir / "c" / s!"{csp.fileStem.getD "zs_module"}.c") with
    | .ok _ => pure ()
    | .error qErr => unlinkErrs := unlinkErrs ++ [qErr]
  let combinedErr :=
    if unlinkErrs.isEmpty then errMsg
    else errMsg ++ "\n" ++ String.intercalate "\n" unlinkErrs
  let qOk := unlinkErrs.isEmpty
  if let some jPath := opts.jsonOut then
    let failEntries := affected.map fun csp =>
      let cStem := csp.fileStem.getD "zs_module"
      let cMod := toLeanModuleName cStem
      ({ moduleName := cMod
         stem := cStem
         sourcePath := csp.toString
         sourceSha256 := ""
         genLeanPath := (genDir / s!"{cMod}.lean").toString
         gateLeanPath := (gateDir / s!"{cMod}Gate.lean").toString
         gateModule := s!"Gate.{cMod}Gate"
         verified := false
         quarantined := qOk
         errorMessage := some combinedErr } : CliModuleResult)
    writeIfChanged jPath (encodeBuildResultsJson failEntries)
  IO.eprintln s!"zensin build error: {combinedErr}"
  return 1

/- =========================================================================
   Multi-File `.zs` Dependency Resolution, Cycle Detection & Topological Loader
   ========================================================================= -/

structure LoadedZsNode where
  canonId        : String
  path           : FilePath
  relLabel       : String
  stem           : String
  moduleName     : String
  rawSha256      : String
  closureSha256  : String
  closureFiles   : List (String × String) -- `(relLabel, rawSha256)` across transitive `.zs` closure
  depModuleNames : List String            -- transitive imported `moduleName`s in topological order
  checked        : CheckedZsProgram

private structure ZsGraphState where
  loaded          : AssocList LoadedZsNode := []
  topoOrder       : List String := [] -- `canonId`s in bottom-up topological order
  seenByMod       : AssocList (String × FilePath) := [] -- `modName -> (canonId, path)`
  seenByModLower  : AssocList (String × String × FilePath) := [] -- `modLower -> (canonId, modName, path)`
  seenByStemLower : AssocList (String × FilePath) := [] -- `stemLower -> (canonId, path)`

def computeZsClosureSha256 (closureFiles : List (String × String)) : String :=
  match closureFiles with
  | [] => sha256Text ""
  | [(_, singleSha)] => singleSha
  | _ =>
      let sorted := (closureFiles.toArray.qsort (fun a b => a.1 < b.1)).toList
      let payload := String.intercalate "" (sorted.map fun (rel, sha) => s!"file:{rel}:{sha}\n")
      sha256Text payload

def resolveZsImportPath (importerPath projectRoot : FilePath) (impName : String) :
    IO (Option FilePath) := do
  let baseDir := importerPath.parent.getD (FilePath.mk ".")
  let cands : List FilePath :=
    [ baseDir / s!"{impName}.zs"
    , projectRoot / "src" / s!"{impName}.zs"
    , projectRoot / "examples" / s!"{impName}.zs"
    , projectRoot / s!"{impName}.zs" ]
  for c in cands do
    if ← c.pathExists then
      return some c
  return none

private def registerGraphNodeIdentity
    (st : ZsGraphState) (canonId : String) (sp : FilePath) :
    Except SourceCollision ZsGraphState := do
  let stem := sp.fileStem.getD "zs_module"
  let stemKey := stem.toLower
  let modName := toLeanModuleName stem
  let modLower := modName.toLower

  if let some (prevCanon, prevSp) := assocFind? st.seenByMod modName then
    if prevCanon != canonId then
      throw {
        prevPath := prevSp
        currPath := sp
        message := s!"Module name collision '{modName}' between '{prevSp}' and '{sp}' (generated specifications and gates would overwrite one another)."
      }

  if let some (prevCanon, prevSp) := assocFind? st.seenByStemLower stemKey then
    if prevCanon != canonId then
      throw {
        prevPath := prevSp
        currPath := sp
        message := s!"Output stem collision '{stem}' between '{prevSp}' and '{sp}'."
      }

  if let some (prevCanon, prevMod, prevSp) := assocFind? st.seenByModLower modLower then
    if prevCanon != canonId then
      throw {
        prevPath := prevSp
        currPath := sp
        message := s!"Case-insensitive module name collision ('{prevMod}' vs '{modName}') between '{prevSp}' and '{sp}'."
      }

  return {
    st with
    seenByMod := assocSet st.seenByMod modName (canonId, sp)
    seenByModLower := assocSet st.seenByModLower modLower (canonId, modName, sp)
    seenByStemLower := assocSet st.seenByStemLower stemKey (canonId, sp)
  }

private def mergeClosureFiles (xs ys : List (String × String)) : List (String × String) :=
  ys.foldl (fun acc (rel, sha) => if acc.any (fun (r, _) => r == rel) then acc else acc ++ [(rel, sha)]) xs

/-- Recursively loads, cycle-checks, collision-checks, and topologically analyzes `sp` and all
    of its transitive `.zs` imports. -/
partial def loadZsModuleRec
    (sp : FilePath)
    (relLabelOverride : Option String)
    (projectRoot : FilePath)
    (visiting : List (String × String))
    (st0 : ZsGraphState) : IO (Except String (LoadedZsNode × ZsGraphState)) := do
  let logicalPath : FilePath :=
    match relLabelOverride with
    | some rl =>
        let cand := projectRoot / rl
        if rl.isEmpty then sp else cand
    | none => sp
  let canonId ← canonicalSourceIdentity logicalPath
  let relLabel := relLabelOverride.getD (relPosixPath sp projectRoot)

  if let some idx := visiting.findIdx? (fun (cid, _) => cid == canonId) then
    let cycleTail := (visiting.drop idx).map (·.2) ++ [relLabel]
    return .error s!"Cyclic import detected: {String.intercalate " -> " cycleTail}"

  if let some existing := assocFind? st0.loaded canonId then
    return .ok (existing, st0)

  if !(← sp.pathExists) then
    return .error s!"Source file not found: {sp}"

  let st1 ←
    match registerGraphNodeIdentity st0 canonId logicalPath with
    | .ok s => pure s
    | .error coll => return .error coll.message

  let rawSrc ← IO.FS.readFile sp
  let rawSha := sha256Text rawSrc
  match parseProgram rawSrc with
  | .error parseErr =>
      return .error s!"{relLabel}: {parseErr}"
  | .ok prog =>
      let nextVisiting := visiting ++ [(canonId, relLabel)]
      let mut curSt := st1
      let mut transDeps : List LoadedZsNode := []
      for imp in prog.imports do
        let resolvedOpt ← do
          match ← resolveZsImportPath logicalPath projectRoot imp.moduleName with
          | some p => pure (some p)
          | none => resolveZsImportPath sp projectRoot imp.moduleName
        match resolvedOpt with
        | none =>
            let expectedPath := (logicalPath.parent.getD (FilePath.mk ".")) / s!"{imp.moduleName}.zs"
            return .error s!"Import error at {imp.span} in '{relLabel}': Imported module '{imp.moduleName}' not found (expected '{expectedPath}')"
        | some depPath =>
            match ← loadZsModuleRec depPath none projectRoot nextVisiting curSt with
            | .error depErr => return .error depErr
            | .ok (depNode, stNext) =>
                curSt := stNext
                -- Preserve this dependency's own import order. The graph-wide
                -- order depends on which other roots were built in this batch.
                for ancName in depNode.depModuleNames do
                  let some (ancCid, _) := assocFind? curSt.seenByMod ancName
                    | return .error s!"Missing transitive import {ancName} of {depNode.moduleName}"
                  let some ancNode := assocFind? curSt.loaded ancCid
                    | return .error s!"Unloaded transitive import {ancName} of {depNode.moduleName}"
                  if !transDeps.any (fun n => n.canonId == ancCid) then
                    transDeps := transDeps ++ [ancNode]
                if !transDeps.any (fun n => n.canonId == depNode.canonId) then
                  transDeps := transDeps ++ [depNode]

      let depTriples := transDeps.map (fun n => (n.moduleName, n.stem, n.checked))
      match analyzeProgramWithImports prog depTriples (some relLabel) with
      | .error semaErr =>
          return .error (if prog.imports.isEmpty then semaErr else s!"{relLabel}: {semaErr}")
      | .ok checked =>
          let stem := logicalPath.fileStem.getD (sp.fileStem.getD "zs_module")
          let modName := toLeanModuleName stem
          let allFiles :=
            transDeps.foldl (fun acc d => mergeClosureFiles acc d.closureFiles) []
          let fullFiles := mergeClosureFiles allFiles [(relLabel, rawSha)]
          let closSha := computeZsClosureSha256 fullFiles
          let node : LoadedZsNode := {
            canonId := canonId
            path := sp
            relLabel := relLabel
            stem := stem
            moduleName := modName
            rawSha256 := rawSha
            closureSha256 := closSha
            closureFiles := fullFiles
            depModuleNames := transDeps.map (·.moduleName)
            checked := checked
          }
          let stFinal : ZsGraphState := {
            curSt with
            loaded := assocSet curSt.loaded canonId node
            topoOrder :=
              if curSt.topoOrder.contains canonId then curSt.topoOrder
              else curSt.topoOrder ++ [canonId]
          }
          return .ok (node, stFinal)

/-- Loads and analyzes a single `.zs` file on disk together with all of its transitive `.zs` imports. -/
def loadAndAnalyzeSingleFile (srcPath : FilePath) (projectRootOpt : Option FilePath := none)
    (relLabelOpt : Option String := none) : IO (Except String LoadedZsNode) := do
  let projRoot := projectRootOpt.getD (srcPath.parent.getD (FilePath.mk "."))
  match ← loadZsModuleRec srcPath relLabelOpt projRoot [] {} with
  | .error e => return .error e
  | .ok (node, _) => return .ok node

def runBuildCmd (opts : BuildCliOpts) : IO UInt32 := do
  if opts.sources.isEmpty then
    IO.eprintln "zensin build: no .zs source files specified."
    return 1

  let genDir := opts.buildDir / "lean" / "Gen"
  let gateDir := opts.buildDir / "lean" / "Gate"
  let lakeDir := opts.buildDir / "lean" / ".lake"

  -- 0. Reject normalized module-name & C output stem collisions BEFORE writing any Gen/Gate/C files!
  let mut resolvedInputs : List ResolvedSourceInput := []
  let mut origIdx : Nat := 0
  for sp in opts.sources do
    let lbl :=
      if origIdx < opts.sourceLabels.length then
        if System.Platform.isWindows then opts.sourceLabels[origIdx]!.replace "\\" "/"
        else opts.sourceLabels[origIdx]!
      else
        relPosixPath sp opts.projectRoot
    origIdx := origIdx + 1
    let canonId ← canonicalSourceIdentity sp
    resolvedInputs := resolvedInputs ++ [{ path := sp, label := lbl, canonId := canonId }]

  let uniqueSources ←
    match partitionBuildSources resolvedInputs with
    | .ok uniq => pure uniq
    | .error coll =>
        return (← reportBuildCollision opts genDir gateDir coll.prevPath coll.currPath coll.message)

  IO.FS.createDirAll genDir
  IO.FS.createDirAll gateDir

  let searchBases : List FilePath :=
    [opts.proofsDir, opts.workspaceDir, opts.projectRoot / "lean"]

  let mut resultsMap : AssocList CliModuleResult := []
  let mut requestedUnlinked : AssocList Bool := []
  let mut requestedMods : List String := []

  -- Seed graph state with all requested root identities upfront so transitive imports
  -- can never silently collide with any requested root module's Lean name or C stem!
  let mut graphState : ZsGraphState := {}
  for (sp, _) in uniqueSources do
    let cid ← canonicalSourceIdentity sp
    match registerGraphNodeIdentity graphState cid sp with
    | .ok gs => graphState := gs
    | .error coll =>
        return (← reportBuildCollision opts genDir gateDir coll.prevPath coll.currPath coll.message)

  -- 1. Hard quarantine requested C outputs & load transitive `.zs` dependency graph
  let mut validRequestedNodes : List LoadedZsNode := []
  for (sp, relLabel) in uniqueSources do
    let stem := sp.fileStem.getD "zs_module"
    let modName := toLeanModuleName stem
    requestedMods := strSetAdd requestedMods modName
    let gateMod := s!"Gate.{modName}Gate"
    let genPath := genDir / s!"{modName}.lean"
    let gatePath := gateDir / s!"{modName}Gate.lean"
    let cDest := opts.buildDir / "c" / s!"{stem}.c"

    match ← quarantineUnlink cDest with
    | .error qErr =>
        let errRes : CliModuleResult :=
          { moduleName := modName
            stem := stem
            sourcePath := sp.toString
            sourceSha256 := ""
            genLeanPath := genPath.toString
            gateLeanPath := gatePath.toString
            gateModule := gateMod
            verified := false
            quarantined := false
            errorMessage := some qErr }
        resultsMap := assocSet resultsMap modName errRes
    | .ok wasUnlinked =>
        requestedUnlinked := assocSet requestedUnlinked modName wasUnlinked
        if !(← sp.pathExists) then
          let errRes : CliModuleResult :=
            { moduleName := modName
              stem := stem
              sourcePath := sp.toString
              sourceSha256 := ""
              genLeanPath := genPath.toString
              gateLeanPath := gatePath.toString
              gateModule := gateMod
              verified := false
              quarantined := true
              errorMessage := some s!"Source file not found: {sp}" }
          resultsMap := assocSet resultsMap modName errRes
        else
          let rawSrc ← IO.FS.readFile sp
          let fallbackSha := sha256Text rawSrc
          match ← loadZsModuleRec sp (some relLabel) opts.projectRoot [] graphState with
          | .error errMsg =>
              let errRes : CliModuleResult :=
                { moduleName := modName
                  stem := stem
                  sourcePath := sp.toString
                  sourceSha256 := fallbackSha
                  genLeanPath := genPath.toString
                  gateLeanPath := gatePath.toString
                  gateModule := gateMod
                  verified := false
                  quarantined := true
                  errorMessage := some errMsg }
              resultsMap := assocSet resultsMap modName errRes
          | .ok (node, gsNext) =>
              graphState := gsNext
              validRequestedNodes := validRequestedNodes ++ [node]

  -- 2. Materialize `Gen/*.lean` and `Gate/*Gate.lean` across the topological closure
  --    (so imported `Gen.<Dep>` & `Gate.<Dep>Gate` modules always exist and stay fresh!)
  let neededMods : List String :=
    validRequestedNodes.foldl
      (fun acc n => strSetUnion (strSetUnion acc n.depModuleNames) [n.moduleName])
      []

  let mut modForbiddenMap : AssocList (List (Nat × String)) := []
  let mut dirtyPreps : List PreparedModule := []

  for cid in graphState.topoOrder do
    if let some node := assocFind? graphState.loaded cid then
      if neededMods.contains node.moduleName then
        let modName := node.moduleName
        let stem := node.stem
        let isRequested := requestedMods.contains modName
        let gateMod := s!"Gate.{modName}Gate"
        let specMod := s!"Gen.{modName}"
        let genPath := genDir / s!"{modName}.lean"
        let gatePath := gateDir / s!"{modName}Gate.lean"
        let cDest := opts.buildDir / "c" / s!"{stem}.c"
        let proofCand := opts.proofsDir / s!"{modName}.lean"

        let checked := node.checked
        let allObs := checked.fnContracts.foldl (fun acc (_, c) => acc ++ c.obligations) []
        let knownObIds := allObs.map (·.id)
        let hasProof ← proofCand.pathExists
        let mut authoredNs : List String := []
        let mut customOverrides : List String := []
        let mut authoredTheorems : List String := []
        let mut localForbidden : List (Nat × String) := []
        let mut proofDepMods : List String := []

        if hasProof then
          let rawProof ← IO.FS.readFile proofCand
          let insp := inspectAuthoredProofText rawProof knownObIds
          authoredNs := insp.namespaces
          customOverrides := insp.customOverrides
          authoredTheorems := insp.authoredTheorems
          localForbidden := insp.forbiddenTokens
          let (depM, depForb) ← discoverTransitiveProofDeps proofCand searchBases
          proofDepMods := depM
          localForbidden := localForbidden ++ depForb

        -- Inherit any forbidden tokens (`sorry` / `axiom`) from transitive `.zs` dependencies' proofs!
        let mut inheritedForbidden := localForbidden
        for depMName in node.depModuleNames do
          if let some depForb := assocFind? modForbiddenMap depMName then
            inheritedForbidden := inheritedForbidden ++ depForb
        modForbiddenMap := assocSet modForbiddenMap modName inheritedForbidden

        let genText := emitLeanSpec checked specMod (some node.relLabel) (some node.closureSha256)
        let gateText := emitLeanGate checked modName {
          specModule := some specMod
          gateModule := some gateMod
          authoredProofImport := if hasProof then some modName else none
          authoredProofNamespaces := authoredNs
          extraProofModules := proofDepMods
          sourceLabel := some node.relLabel
          sourceSha256 := some node.closureSha256
        }
        let genChanged ← writeIfChangedBool genPath genText
        let gateChanged ← writeIfChangedBool gatePath gateText

        if isRequested then
          match ← removeGateOleans lakeDir modName with
          | .error oleanErr =>
              let errRes : CliModuleResult :=
                { moduleName := modName
                  stem := stem
                  sourcePath := node.path.toString
                  sourceSha256 := node.closureSha256
                  genLeanPath := genPath.toString
                  genLeanSha256 := sha256Text genText
                  gateLeanPath := gatePath.toString
                  gateModule := gateMod
                  verified := false
                  quarantined := false
                  obligationsTotal := allObs.length
                  customOverrides := customOverrides
                  authoredTheorems := authoredTheorems
                  forbiddenTokens := inheritedForbidden
                  errorMessage := some oleanErr }
              resultsMap := assocSet resultsMap modName errRes
          | .ok () =>
              let wasUnlinked := (assocFind? requestedUnlinked modName).getD false
              let initRes : CliModuleResult :=
                { moduleName := modName
                  stem := stem
                  sourcePath := node.path.toString
                  sourceSha256 := node.closureSha256
                  genLeanPath := genPath.toString
                  genLeanSha256 := sha256Text genText
                  gateLeanPath := gatePath.toString
                  gateModule := gateMod
                  verified := false
                  quarantined := wasUnlinked
                  obligationsTotal := allObs.length
                  customOverrides := customOverrides
                  authoredTheorems := authoredTheorems
                  forbiddenTokens := inheritedForbidden }
              dirtyPreps := dirtyPreps ++ [{
                res := initRes
                checked := checked
                modIR := lowerToModuleIR checked
                gateText := gateText
                relLabel := node.relLabel
                cDestPath := cDest
              }]
        else if genChanged || gateChanged then
          let _ ← removeGateOleans lakeDir modName

  if !dirtyPreps.isEmpty then
    let batchTargets := dirtyPreps.map (fun p => s!"+{p.res.gateModule}")
    let lakeArgs0 : List String :=
      ["build"] ++ (if opts.reconfigure then ["-R"] else []) ++ batchTargets
    let (batchOk, batchOut) ← invokeSubprocess opts.lakeBin lakeArgs0.toArray (some opts.workspaceDir)
    if batchOk then
      for prep in dirtyPreps do
        let finRes ← finalizeAfterLake prep batchOut opts
        resultsMap := assocSet resultsMap prep.res.moduleName finRes
    else if let [singlePrep] := dirtyPreps then
      let failRes ← recordLakeFailure singlePrep batchOut
      resultsMap := assocSet resultsMap singlePrep.res.moduleName failRes
    else
      for prep in dirtyPreps do
        match ← removeGateOleans lakeDir prep.res.moduleName with
        | .error oleanErr =>
            let rErr ← recordLakeFailure prep oleanErr
            resultsMap := assocSet resultsMap prep.res.moduleName { rErr with quarantined := false }
        | .ok () =>
            let (okOne, outOne) ← invokeSubprocess opts.lakeBin #["build", s!"+{prep.res.gateModule}"] (some opts.workspaceDir)
            let rOne ←
              if okOne then finalizeAfterLake prep outOne opts
              else recordLakeFailure prep outOne
            resultsMap := assocSet resultsMap prep.res.moduleName rOne

  let orderedResults : List CliModuleResult :=
    uniqueSources.filterMap fun (sp, _) =>
      let m := toLeanModuleName (sp.fileStem.getD "zs_module")
      assocFind? resultsMap m

  if let some jPath := opts.jsonOut then
    writeIfChanged jPath (encodeBuildResultsJson orderedResults)

  let mut anyFailed := false
  for r in orderedResults do
    let dispName := (FilePath.mk r.sourcePath).fileName.getD r.stem
    if r.verified then
      IO.println s!"[VERIFIED] {dispName} -> {r.gateModule} ({r.obligationsTotal} obligations, {r.authoredTheorems.length} authored theorems, Lean 4 kernel verified)"
    else
      anyFailed := true
      IO.eprintln s!"[QUARANTINED] {dispName} -> {r.gateModule} FAILED:\n{r.errorMessage.getD "Verification failed."}"

  return if anyFailed then 1 else 0

structure VerifyStdinOpts where
  inputFile    : FilePath
  sourceLabel  : String := "buffer.zs"
  moduleName   : String := "ZsBuffer"
  projectRoot  : FilePath := "."
  workspaceDir : FilePath := "."
  buildDir     : FilePath := "build"
  proofsDir    : FilePath := "proofs"
  lakeBin      : String := "lake"
  leanBin      : String := "lean"
  reconfigure  : Bool := false
  jsonOut      : Option FilePath := none

private def replaceWholeWord (text target replacement : String) : String :=
  if target.isEmpty then text
  else
    Id.run do
      let tChars := text.toList.toArray
      let pat := target.toList.toArray
      let n := tChars.size
      let m := pat.size
      let mut out : List Char := []
      let mut i : Nat := 0
      while i < n do
        if i + m ≤ n then
          let mut matchPat := true
          for j in [0:m] do
            if tChars[i + j]! != pat[j]! then
              matchPat := false
          let prevOk := i == 0 || !isLeanModChar tChars[i - 1]!
          let nextOk := i + m == n || !isLeanIdentChar tChars[i + m]!
          if matchPat && prevOk && nextOk then
            out := out ++ replacement.toList
            i := i + m
          else
            out := out ++ [tChars[i]!]
            i := i + 1
        else
          out := out ++ [tChars[i]!]
          i := i + 1
      return String.ofList out

def runVerifyStdinCmd (opts : VerifyStdinOpts) : IO UInt32 := do
  let rawSrc ← IO.FS.readFile opts.inputFile
  let rawSha := sha256Text rawSrc
  let modName := opts.moduleName
  let specMod := s!"__LiveGen_{modName}"
  let gateMod := s!"__LiveGate_{modName}"
  let genDir := opts.buildDir / "lean" / "Gen"
  let gateDir := opts.buildDir / "lean" / "Gate"
  let lakeDir := opts.buildDir / "lean" / ".lake"
  let genPath := genDir / s!"{modName}.lean"
  let gatePath := gateDir / s!"{modName}Gate.lean"
  let proofCand := opts.proofsDir / s!"{modName}.lean"
  let searchBases : List FilePath := [opts.proofsDir, opts.workspaceDir, opts.projectRoot / "lean"]

  let emitVerifyErr (sha : String) (errMsg : String) : IO UInt32 := do
    let errRes : CliModuleResult :=
      { moduleName := modName
        stem := modName
        sourcePath := opts.sourceLabel
        sourceSha256 := sha
        genLeanPath := genPath.toString
        gateLeanPath := gatePath.toString
        gateModule := gateMod
        verified := false
        quarantined := true
        errorMessage := some errMsg }
    if let some jPath := opts.jsonOut then
      writeIfChanged jPath (encodeBuildResultsJson [errRes])
    IO.eprintln errMsg
    return 1

  let prog ←
    match parseProgram rawSrc with
    | .error e => return (← emitVerifyErr rawSha e)
    | .ok p => pure p

  -- Resolve any `.zs` imports relative to the logical source path (`projectRoot / sourceLabel`)
  let logicalSrcPath : FilePath :=
    let cand := opts.projectRoot / opts.sourceLabel
    if opts.sourceLabel.isEmpty then opts.inputFile else cand
  let logicalCanonId ← canonicalSourceIdentity logicalSrcPath

  let mut graphState : ZsGraphState := {}
  match registerGraphNodeIdentity graphState logicalCanonId logicalSrcPath with
  | .ok gs => graphState := gs
  | .error coll => return (← emitVerifyErr rawSha coll.message)

  let mut transDeps : List LoadedZsNode := []
  for imp in prog.imports do
    match ← resolveZsImportPath logicalSrcPath opts.projectRoot imp.moduleName with
    | none =>
        let expectedPath := (logicalSrcPath.parent.getD (FilePath.mk ".")) / s!"{imp.moduleName}.zs"
        return (← emitVerifyErr rawSha s!"Import error at {imp.span} in '{opts.sourceLabel}': Imported module '{imp.moduleName}' not found (expected '{expectedPath}')")
    | some depPath =>
        match ← loadZsModuleRec depPath none opts.projectRoot [(logicalCanonId, opts.sourceLabel)] graphState with
        | .error depErr => return (← emitVerifyErr rawSha depErr)
        | .ok (depNode, gsNext) =>
            graphState := gsNext
            for ancCid in graphState.topoOrder do
              if let some ancNode := assocFind? graphState.loaded ancCid then
                if depNode.depModuleNames.contains ancNode.moduleName &&
                   !transDeps.any (fun n => n.canonId == ancNode.canonId) then
                  transDeps := transDeps ++ [ancNode]
            if !transDeps.any (fun n => n.canonId == depNode.canonId) then
              transDeps := transDeps ++ [depNode]

  let allFiles := transDeps.foldl (fun acc d => mergeClosureFiles acc d.closureFiles) []
  let fullFiles := mergeClosureFiles allFiles [(opts.sourceLabel, rawSha)]
  let srcSha := computeZsClosureSha256 fullFiles

  let depTriples := transDeps.map (fun n => (n.moduleName, n.stem, n.checked))
  match analyzeProgramWithImports prog depTriples (some opts.sourceLabel) with
  | .error errMsg => return (← emitVerifyErr srcSha errMsg)
  | .ok checked =>
      let allObs := checked.fnContracts.foldl (fun acc (_, c) => acc ++ c.obligations) []
      let knownObIds := allObs.map (·.id)
      let hasProof ← proofCand.pathExists
      let mut authoredNs : List String := []
      let mut customOverrides : List String := []
      let mut authoredTheorems : List String := []
      let mut forbiddenTokens : List (Nat × String) := []
      let mut proofDepMods : List String := []
      let mut rawProof := ""

      if hasProof then
        rawProof ← IO.FS.readFile proofCand
        let insp := inspectAuthoredProofText rawProof knownObIds
        authoredNs := insp.namespaces
        customOverrides := insp.customOverrides
        authoredTheorems := insp.authoredTheorems
        forbiddenTokens := insp.forbiddenTokens
        let (depM, depForb) ← discoverTransitiveProofDeps proofCand searchBases
        proofDepMods := depM
        forbiddenTokens := forbiddenTokens ++ depForb

      -- Materialize `Gen/<Dep>.lean` & `Gate/<Dep>Gate.lean` for on-disk `.zs` dependencies
      -- (NEVER emitting C files during unsaved `verify-stdin`!)
      let mut depGateTargets : List String := []
      if !transDeps.isEmpty then
        IO.FS.createDirAll genDir
        IO.FS.createDirAll gateDir
        for depNode in transDeps do
          let dMod := depNode.moduleName
          let dSpec := s!"Gen.{dMod}"
          let dGate := s!"Gate.{dMod}Gate"
          let dGenPath := genDir / s!"{dMod}.lean"
          let dGatePath := gateDir / s!"{dMod}Gate.lean"
          let dProofCand := opts.proofsDir / s!"{dMod}.lean"
          let dHasProof ← dProofCand.pathExists
          let mut dNs : List String := []
          let mut dExtra : List String := []
          if dHasProof then
            let dRawProof ← IO.FS.readFile dProofCand
            let dObs := (depNode.checked.fnContracts.foldl (fun acc (_, c) => acc ++ c.obligations) []).map (·.id)
            let dInsp := inspectAuthoredProofText dRawProof dObs
            dNs := dInsp.namespaces
            forbiddenTokens := forbiddenTokens ++ dInsp.forbiddenTokens
            let (dm, df) ← discoverTransitiveProofDeps dProofCand searchBases
            dExtra := dm
            forbiddenTokens := forbiddenTokens ++ df
          let dGenText := emitLeanSpec depNode.checked dSpec (some depNode.relLabel) (some depNode.closureSha256)
          let dGateText := emitLeanGate depNode.checked dMod {
            specModule := some dSpec
            gateModule := some dGate
            authoredProofImport := if dHasProof then some dMod else none
            authoredProofNamespaces := dNs
            extraProofModules := dExtra
            sourceLabel := some depNode.relLabel
            sourceSha256 := some depNode.closureSha256
          }
          let gChg ← writeIfChangedBool dGenPath dGenText
          let gtChg ← writeIfChangedBool dGatePath dGateText
          if gChg || gtChg then
            let _ ← removeGateOleans lakeDir dMod
          depGateTargets := strSetAdd depGateTargets s!"+{dGate}"

      let baseRes : CliModuleResult :=
        { moduleName := modName
          stem := modName
          sourcePath := opts.sourceLabel
          sourceSha256 := srcSha
          genLeanPath := genPath.toString
          gateLeanPath := gatePath.toString
          gateModule := gateMod
          verified := false
          quarantined := true
          obligationsTotal := allObs.length
          customOverrides := customOverrides
          authoredTheorems := authoredTheorems
          forbiddenTokens := forbiddenTokens }

      let depTargets :=
        ["+Zensin.Tactics", "+Zensin.AxiomAudit"] ++ depGateTargets ++ proofDepMods.map (s!"+{·}")
      let depArgs := ["build"] ++ (if opts.reconfigure then ["-R"] else []) ++ depTargets
      let (depOk, depOut) ← invokeSubprocess opts.lakeBin depArgs.toArray (some opts.workspaceDir)
      if !depOk then
        let failRes := { baseRes with errorMessage := some s!"Lean 4 dependency build failed:\n{depOut}" }
        if let some jPath := opts.jsonOut then
          writeIfChanged jPath (encodeBuildResultsJson [failRes])
        return 1

      let genCodeRaw := emitLeanSpec checked specMod (some opts.sourceLabel) (some srcSha)
      let (genImps, genCodeStripped) := stripLeanImportDecls genCodeRaw
      let mut mergedImports : List String :=
        ["Std.Tactic.BVDecide", "Zensin.Tactics", "Zensin.AxiomAudit"]
      for gimp in genImps do
        if gimp != s!"Gen.{modName}" && !mergedImports.contains gimp then
          mergedImports := mergedImports ++ [gimp]

      let mut proofInline := ""
      if hasProof then
        let (extractedImps, strippedProof) := stripLeanImportDecls rawProof
        for imp in extractedImps ++ proofDepMods do
          if imp != s!"Gen.{modName}" && !mergedImports.contains imp then
            mergedImports := mergedImports ++ [imp]
        proofInline := replaceWholeWord strippedProof s!"Gen.{modName}" specMod

      let rawGate := emitLeanGate checked modName {
        specModule := some specMod
        gateModule := some gateMod
        authoredProofImport := if hasProof then some "__InlineProof" else none
        authoredProofNamespaces := authoredNs
        sourceLabel := some opts.sourceLabel
        sourceSha256 := some srcSha
      }
      let (gateImps, gateStripped) := stripLeanImportDecls rawGate
      for gtimp in gateImps do
        if gtimp != specMod && gtimp != "__InlineProof" && gtimp != s!"Gen.{modName}" && !mergedImports.contains gtimp then
          mergedImports := mergedImports ++ [gtimp]
      let gateNoImps := replaceWholeWord gateStripped "(some `__InlineProof)" "none"

      let importHeader := String.intercalate "\n" (mergedImports.map (s!"import {·}"))
      let depEvalLines := proofDepMods.map fun wimp =>
        s!"#eval show Lean.Meta.MetaM Unit from do let _ ← Zensin.AxiomAudit.verifyModuleAxioms `{wimp} true; pure ()"
      let harnessParts :=
        [importHeader, genCodeStripped] ++
        (if (strTrim proofInline).isEmpty then [] else [proofInline]) ++
        depEvalLines ++
        [gateNoImps]
      let harness := String.intercalate "\n\n" harnessParts ++ "\n"

      let liveDir := opts.buildDir / "lean"
      IO.FS.createDirAll liveDir
      let tmpHarnessPath := liveDir / s!"__live_verify_{modName}.lean"
      writeIfChanged tmpHarnessPath harness
      let (rcOk, leanOut) ←
        invokeSubprocess opts.lakeBin #["env", opts.leanBin, tmpHarnessPath.toString] (some opts.workspaceDir)
      unlinkTempBestEffort tmpHarnessPath

      let verifiedSym := s!"{gateMod}.verified_module"
      let parsedAxs := parseSemanticAxiomOk leanOut verifiedSym
      if !rcOk || parsedAxs.isNone || !forbiddenTokens.isEmpty then
        let mut unauth := extractUnauthorizedAxioms leanOut
        if forbiddenTokens.any (fun (_, t) => t == "sorry" || t == "sorryAx") && !unauth.contains "sorryAx" then
          unauth := unauth ++ ["sorryAx"]
        let harnessFname := tmpHarnessPath.fileName.getD s!"__live_verify_{modName}.lean"
        let failedObs := mapGateErrorsToObligations harness harnessFname leanOut
        let failRes := { baseRes with
          unauthorizedAxioms := unauth
          failedObligations := failedObs
          errorMessage := some s!"Lean 4 kernel / AxiomAudit rejected unsaved buffer:\n{leanOut}" }
        if let some jPath := opts.jsonOut then
          writeIfChanged jPath (encodeBuildResultsJson [failRes])
        return 1

      let okRes := { baseRes with
        verified := true
        verifiedAxioms := parsedAxs.getD []
        errorMessage := none }
      if let some jPath := opts.jsonOut then
        writeIfChanged jPath (encodeBuildResultsJson [okRes])
      return 0

/- =========================================================================
   CLI Argument Parser & Entry Point (`main`)
   ========================================================================= -/

private partial def parseBuildArgs : List String → BuildCliOpts → BuildCliOpts
  | [], opts => opts
  | "--project-root" :: v :: rest, opts => parseBuildArgs rest { opts with projectRoot := v }
  | "--workspace" :: v :: rest, opts => parseBuildArgs rest { opts with workspaceDir := v }
  | "--build-dir" :: v :: rest, opts => parseBuildArgs rest { opts with buildDir := v }
  | "--proofs-dir" :: v :: rest, opts => parseBuildArgs rest { opts with proofsDir := v }
  | "--lake" :: v :: rest, opts => parseBuildArgs rest { opts with lakeBin := v }
  | "--source-label" :: v :: rest, opts =>
      parseBuildArgs rest { opts with sourceLabels := opts.sourceLabels ++ [v] }
  | "--no-line-directives" :: rest, opts => parseBuildArgs rest { opts with lineDirectives := false }
  | "--no-emit-c" :: rest, opts => parseBuildArgs rest { opts with emitC := false }
  | "--reconfigure" :: rest, opts => parseBuildArgs rest { opts with reconfigure := true }
  | "--json-out" :: v :: rest, opts => parseBuildArgs rest { opts with jsonOut := some v }
  | flag :: rest, opts =>
      if flag.startsWith "--" then parseBuildArgs rest opts
      else parseBuildArgs rest { opts with sources := opts.sources ++ [FilePath.mk flag] }

private partial def parseVerifyStdinArgs : List String → VerifyStdinOpts → VerifyStdinOpts
  | [], opts => opts
  | "--input-file" :: v :: rest, opts => parseVerifyStdinArgs rest { opts with inputFile := v }
  | "--source-label" :: v :: rest, opts => parseVerifyStdinArgs rest { opts with sourceLabel := v }
  | "--module" :: v :: rest, opts => parseVerifyStdinArgs rest { opts with moduleName := v }
  | "--project-root" :: v :: rest, opts => parseVerifyStdinArgs rest { opts with projectRoot := v }
  | "--workspace" :: v :: rest, opts => parseVerifyStdinArgs rest { opts with workspaceDir := v }
  | "--build-dir" :: v :: rest, opts => parseVerifyStdinArgs rest { opts with buildDir := v }
  | "--proofs-dir" :: v :: rest, opts => parseVerifyStdinArgs rest { opts with proofsDir := v }
  | "--lake" :: v :: rest, opts => parseVerifyStdinArgs rest { opts with lakeBin := v }
  | "--lean" :: v :: rest, opts => parseVerifyStdinArgs rest { opts with leanBin := v }
  | "--reconfigure" :: rest, opts => parseVerifyStdinArgs rest { opts with reconfigure := true }
  | "--json-out" :: v :: rest, opts => parseVerifyStdinArgs rest { opts with jsonOut := some v }
  | _ :: rest, opts => parseVerifyStdinArgs rest opts

private partial def findFlagVal (flag : String) : List String → Option String
  | [] => none
  | k :: v :: rest => if k == flag then some v else findFlagVal flag (v :: rest)
  | _ :: rest => findFlagVal flag rest

def printUsage : IO Unit := do
  IO.println "Zensin Proving Compiler (Lean 4 TCB CLI — `lake exe zensin`)"
  IO.println "Commands:"
  IO.println "  zensin build <file.zs> [...] [--no-line-directives] [--json-out <res.json>]"
  IO.println "  zensin check <file.zs>"
  IO.println "  zensin parse <file.zs>"
  IO.println "  zensin emit-gen <file.zs> [--module <Gen.Mod>] [--source-label <rel>] [-o <out.lean>]"
  IO.println "  zensin emit-gate <file.zs> [--module <Mod>] [--proof-import <Mod>] [-o <outGate.lean>]"
  IO.println "  zensin emit-c-preview <file.zs> [--line-directives] [--source-label <rel>] [-o <out.c>]"
  IO.println "  zensin verify-stdin --input-file <buf.zs> --module <Mod> [--json-out <res.json>]"

end Zensin.CLI

open Zensin.CLI Zensin.Frontend

def main (args : List String) : IO UInt32 := do
  match args with
  | [] | ["--help"] | ["-h"] | ["help"] =>
      printUsage
      return 0

  | "build" :: rest =>
      let opts := parseBuildArgs rest {}
      runBuildCmd opts

  | "verify-stdin" :: rest =>
      let opts := parseVerifyStdinArgs rest { inputFile := "" }
      if opts.inputFile.toString.isEmpty then
        IO.eprintln "zensin verify-stdin: missing --input-file <path>"
        return 1
      runVerifyStdinCmd opts

  | "parse" :: srcFile :: _ =>
      let raw ← IO.FS.readFile srcFile
      match parseProgram raw with
      | .error e =>
          IO.eprintln e
          return 1
      | .ok prog =>
          IO.println s!"PARSED: {srcFile} ({prog.imports.length} imports, {prog.decls.length} top-level declarations)"
          return 0

  | "check" :: srcFile :: rest =>
      let projOpt := (findFlagVal "--project-root" rest).map System.FilePath.mk
      match ← loadAndAnalyzeSingleFile (System.FilePath.mk srcFile) projOpt none with
      | .error e =>
          IO.eprintln e
          return 1
      | .ok node =>
          let checked := node.checked
          let totalObs := checked.fnContracts.foldl (fun n (_, c) => n + c.obligations.length) 0
          IO.println s!"OK: {srcFile} ({checked.importedModules.length} imported modules, {checked.preds.length} predicates, {checked.fnContracts.length} functions, {totalObs} local proof obligations)"
          return 0

  | "emit-gen" :: srcFile :: rest =>
      let projOpt := (findFlagVal "--project-root" rest).map System.FilePath.mk
      let srcLbl := findFlagVal "--source-label" rest
      match ← loadAndAnalyzeSingleFile (System.FilePath.mk srcFile) projOpt srcLbl with
      | .error e =>
          IO.eprintln e
          return 1
      | .ok node =>
          let defMod := s!"Gen.{node.moduleName}"
          let modName := (findFlagVal "--module" rest).getD defMod
          let shaOpt := (findFlagVal "--sha256" rest).orElse (fun _ => if srcLbl.isSome then some node.closureSha256 else none)
          let outText := emitLeanSpec node.checked modName srcLbl shaOpt
          match findFlagVal "-o" rest with
          | some outPath => writeIfChanged outPath outText
          | none => IO.print outText
          return 0

  | "emit-gate" :: srcFile :: rest =>
      let projOpt := (findFlagVal "--project-root" rest).map System.FilePath.mk
      let srcLbl := findFlagVal "--source-label" rest
      match ← loadAndAnalyzeSingleFile (System.FilePath.mk srcFile) projOpt srcLbl with
      | .error e =>
          IO.eprintln e
          return 1
      | .ok node =>
          let modName := (findFlagVal "--module" rest).getD node.moduleName
          let specMod := findFlagVal "--spec-module" rest
          let gateMod := findFlagVal "--gate-module" rest
          let proofImp := findFlagVal "--proof-import" rest
          let shaOpt := (findFlagVal "--sha256" rest).orElse (fun _ => some node.closureSha256)
          let outText := emitLeanGate node.checked modName {
            specModule := specMod
            gateModule := gateMod
            authoredProofImport := proofImp
            sourceLabel := srcLbl
            sourceSha256 := shaOpt
          }
          match findFlagVal "-o" rest with
          | some outPath => writeIfChanged outPath outText
          | none => IO.print outText
          return 0

  | "emit-c-preview" :: srcFile :: rest =>
      let projOpt := (findFlagVal "--project-root" rest).map System.FilePath.mk
      let srcLbl := findFlagVal "--source-label" rest
      match ← loadAndAnalyzeSingleFile (System.FilePath.mk srcFile) projOpt srcLbl with
      | .error e =>
          IO.eprintln e
          return 1
      | .ok node =>
          let modIR := lowerToModuleIR node.checked
          let useLines := rest.contains "--line-directives"
          let cCode := Zensin.emitVerifiedModuleC11WithMeta modIR {
            lineDirectives := useLines
            sourceLabel := srcLbl.orElse (fun _ => some node.relLabel)
          }
          match findFlagVal "-o" rest with
          | some outPath => writeIfChanged outPath cCode
          | none => IO.print cCode
          return 0

  | cmd :: _ =>
      IO.eprintln s!"Unknown zensin command '{cmd}'."
      printUsage
      return 1
