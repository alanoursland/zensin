/- Deterministic Multi-Function Operational Semantics for `Zs-0` in Lean 4.
   Formalizes:
   - Call-stack frame environments (`curFrame`, `frames`), isolated non-addressable ANF
     temporaries (`temps`), global word-addressed memory regions (`mem`, `memCap`),
     and module constants (`consts`).
   - First-class `#`/`@` `MemRef` lenses (`readRef` / `writeRef`) with PutGet and
     non-interference lens laws (`readRef_writeRef_same`, `readRef_writeRef_other`).
   - Pure user-defined `pred` evaluation (`evalExpr`), left-to-right call argument
     evaluation (`evalExprList`), direct and indirect (`#fn` / `@fp`) inter-procedural
     calls with frame push/pop discipline, and external `ext fn` hardware/ABI boundaries.
   - Surface expression left-to-right stateful evaluation (`evalSurfaceExpr`) matching
     CompCert-style ANF call hoisting. -/

import Zensin.AST

namespace Zensin

/-- Machine execution state across inter-procedural calls:
    - `curFrame` : current active stack-frame depth (`0` at module entry).
    - `frames`   : addressable stack-frame variable slots (`#x` creates `.frameLocal fid x`).
    - `temps`    : non-addressable ANF temporary slots per frame (`__zs_t{idx}`).
    - `mem`      : global contiguous 64-bit word memory regions.
    - `memCap`   : fixed word capacity per `mem` region.
    - `consts`   : immutable module-level `const` bindings.
    - `predVars` : when `some pEnv`, restricts `.var` lookup to pure `pred` parameters
                   and forbids `#x` stack-address creation. -/
structure State where
  curFrame : Nat := 0
  frames   : Nat → String → Option Val
  temps    : Nat → Nat → Option Val := fun _ _ => none
  mem      : String → Word → Word
  memCap   : String → Word
  consts   : String → Option Val := fun _ => none
  predVars : Option (String → Option Val) := none

/-- Active frame local variable environment. -/
def State.vars (s : State) : String → Option Val :=
  s.frames s.curFrame

def State.setFrameVar (s : State) (fid : Nat) (k : String) (v : Val) : State :=
  { s with frames := fun f x => if f == fid && x == k then some v else s.frames f x }

def State.setVar (s : State) (k : String) (v : Val) : State :=
  s.setFrameVar s.curFrame k v

def State.setTmp (s : State) (idx : Nat) (v : Val) : State :=
  let fid := s.curFrame
  { s with temps := fun f k => if f == fid && k == idx then some v else s.temps f k }

def State.setMem (s : State) (r : String) (i : Word) (w : Word) : State :=
  { s with mem := fun reg idx => if reg == r && idx == i then w else s.mem reg idx }

/-- Pure `pred` evaluation state: binds only predicate parameters and preserves
    `consts`, `mem`, `memCap`, and active stack frames for read-only `@ptr` inspection. -/
def State.forPred (s : State) (params : List String) (vals : List Val) : State :=
  { s with predVars := some (bindParamList params vals) }

/-- Scrubs compiler-internal ANF temporaries when crossing an external `ext fn` ABI boundary. -/
def State.scrubTemps (s : State) : State :=
  { s with temps := fun _ _ => none }

/-- Push a fresh stack frame at `s.curFrame + 1` initialized exclusively with `callee`'s
    bound parameters and a clean temporary bank. -/
def State.pushCallFrame (s : State) (params : List String) (vals : List Val) : State :=
  let calleeFid := s.curFrame + 1
  let pEnv := bindParamList params vals
  { s with
    curFrame := calleeFid
    frames   := fun f x => if f == calleeFid then pEnv x else s.frames f x
    temps    := fun _ _ => none
    predVars := none }

/-- Pop `callee`'s stack frame (`sCaller.curFrame + 1`) on return, wiping dead stack slots so
    any escaping dangling reference traps while restoring `sCaller.temps` and preserving all
    mutations made to `mem` and to caller/ancestor stack frames (`≤ sCaller.curFrame`). -/
def State.popCallFrame (sAfter sCaller : State) : State :=
  let deadFid := sCaller.curFrame + 1
  { sAfter with
    curFrame := sCaller.curFrame
    frames   := fun f x => if f == deadFid then none else sAfter.frames f x
    temps    := sCaller.temps
    predVars := none }

@[simp] theorem State.setVar_memCap (s : State) (k : String) (v : Val) :
    (s.setVar k v).memCap = s.memCap := rfl

@[simp] theorem State.setTmp_memCap (s : State) (idx : Nat) (v : Val) :
    (s.setTmp idx v).memCap = s.memCap := rfl

@[simp] theorem State.setMem_memCap (s : State) (r : String) (i w : Word) :
    (s.setMem r i w).memCap = s.memCap := rfl

/- =========================================================================
   First-Class `#` / `@` `MemRef` Lens Operations & Lens Laws
   ========================================================================= -/

/-- Dereference (`@ptr`) through a `MemRef` lens (`none` on out-of-bounds or dead frame). -/
def State.readRef (s : State) : MemRef → Option Val
  | .frameLocal fid x =>
      if fid ≤ s.curFrame then s.frames fid x else none
  | .memCell reg idx =>
      if idx < s.memCap reg then some (.word (s.mem reg idx)) else none

/-- Indirect store (`@ptr = v`) through a `MemRef` lens (`none` on out-of-bounds, dead/unbound
    stack variable, or storing a non-word into a word `mem` array). -/
def State.writeRef (s : State) (r : MemRef) (v : Val) : Option State :=
  match r with
  | .frameLocal fid x =>
      if fid ≤ s.curFrame && (s.frames fid x).isSome then
        some (s.setFrameVar fid x v)
      else
        none
  | .memCell reg idx =>
      match v with
      | .word w =>
          if idx < s.memCap reg then some (s.setMem reg idx w) else none
      | _ => none

/-- Lens PutGet Law: reading back the `MemRef` just written yields `some v`. -/
theorem State.readRef_writeRef_same (s s' : State) (r : MemRef) (v : Val)
    (hW : s.writeRef r v = some s') :
    s'.readRef r = some v := by
  cases r with
  | frameLocal fid x =>
      simp only [State.writeRef, Bool.and_eq_true, decide_eq_true_eq] at hW
      split at hW
      · rename_i hCond
        rcases hCond with ⟨hLe, _⟩
        injection hW with hEq
        subst hEq
        simp [State.readRef, State.setFrameVar, hLe]
      · contradiction
  | memCell reg idx =>
      cases v <;> simp [State.writeRef] at hW
      rename_i w
      rcases hW with ⟨hLt, rfl⟩
      simp [State.readRef, State.setMem, hLt]

/-- Lens Non-Interference Law: writing through `r1` leaves every distinct `r2 ≠ r1` unchanged. -/
theorem State.readRef_writeRef_other (s s' : State) (r1 r2 : MemRef) (v : Val)
    (hW : s.writeRef r1 v = some s') (hNe : r2 ≠ r1) :
    s'.readRef r2 = s.readRef r2 := by
  cases r1 with
  | frameLocal fid1 x1 =>
      simp only [State.writeRef, Bool.and_eq_true, decide_eq_true_eq] at hW
      split at hW
      · injection hW with hEq
        subst hEq
        cases r2 with
        | frameLocal fid2 x2 =>
            by_cases hF : fid2 = fid1
            · subst hF
              have hX : x2 ≠ x1 := fun hx => hNe (hx ▸ rfl)
              simp [State.readRef, State.setFrameVar, hX]
            · simp [State.readRef, State.setFrameVar, hF]
        | memCell reg2 idx2 =>
            simp [State.readRef, State.setFrameVar]
      · contradiction
  | memCell reg1 idx1 =>
      cases v <;> simp [State.writeRef] at hW
      rename_i w
      rcases hW with ⟨_, rfl⟩
      cases r2 with
      | frameLocal fid2 x2 =>
          simp [State.readRef, State.setMem]
      | memCell reg2 idx2 =>
          by_cases hR : reg2 = reg1
          · subst hR
            have hI : idx2 ≠ idx1 := fun hi => hNe (hi ▸ rfl)
            simp [State.readRef, State.setMem, hI]
          · simp [State.readRef, State.setMem, hR]

/-- The physical address computed by a checked field projection is exact.
    A bound on the modular product alone would allow very large rows to alias row zero. -/
theorem record_slot_exact {rows stride row off : Word}
    (hSize : rows.toNat * stride.toNat < 2^64)
    (hRow : row < rows) (hOff : off < stride) :
    (row * stride + off).toNat = row.toNat * stride.toNat + off.toNat ∧
    (row * stride + off).toNat < rows.toNat * stride.toNat := by
  have h := Nat.mul_le_mul_right stride.toNat (BitVec.lt_def.mp hRow)
  rw [Nat.succ_mul] at h
  have hBound := Nat.lt_of_lt_of_le
    (Nat.add_lt_add_left (BitVec.lt_def.mp hOff) (row.toNat * stride.toNat)) h
  rw [BitVec.toNat_add, BitVec.toNat_mul, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]
  exact ⟨rfl, hBound⟩

/-- Two different row/field pairs give independent memory lenses, including
    adjacent fields of the same row. -/
theorem State.record_field_isolation (s s' : State) (region : String) (v : Word)
    {rows stride r₁ r₂ f₁ f₂ : Word}
    (hSize : rows.toNat * stride.toNat < 2^64)
    (hr₁ : r₁ < rows) (hf₁ : f₁ < stride) (hr₂ : r₂ < rows) (hf₂ : f₂ < stride)
    (distinct : r₁ ≠ r₂ ∨ f₁ ≠ f₂)
    (hWrite : s.writeRef (.memCell region (r₁ * stride + f₁)) (.word v) = some s') :
    s'.readRef (.memCell region (r₂ * stride + f₂)) =
      s.readRef (.memCell region (r₂ * stride + f₂)) := by
  apply State.readRef_writeRef_other _ _ _ _ _ hWrite
  intro heq
  injection heq with _ h
  have hn := congrArg BitVec.toNat h
  rw [(record_slot_exact hSize hr₂ hf₂).1, (record_slot_exact hSize hr₁ hf₁).1] at hn
  have hmod := congrArg (· % stride.toNat) hn
  simp only [Nat.mul_comm _ stride.toNat, Nat.mul_add_mod,
    Nat.mod_eq_of_lt (BitVec.lt_def.mp hf₁), Nat.mod_eq_of_lt (BitVec.lt_def.mp hf₂)] at hmod
  have he : f₂ = f₁ := BitVec.eq_of_toNat_eq hmod
  subst f₂
  have hpos : 0 < stride.toNat := Nat.zero_lt_of_lt (BitVec.lt_def.mp hf₁)
  have he' : r₂ = r₁ := BitVec.eq_of_toNat_eq
    (Nat.mul_right_cancel hpos (Nat.add_right_cancel hn))
  subst r₂
  simp at distinct

/-- The two caller checks for byte buffers imply a non-wrapping, in-bounds
    address for every byte the external implementation may access. -/
theorem byte_slice_in_bounds {cap off len i : Word}
    (hOff : off < cap) (hLen : len ≤ cap - off) (hi : i < len) :
    (off + i).toNat = off.toNat + i.toNat ∧ off + i < cap := by
  rw [BitVec.le_def, BitVec.toNat_sub_of_le (BitVec.le_def.mpr
    (Nat.le_of_lt (BitVec.lt_def.mp hOff)))] at hLen
  rw [BitVec.lt_def] at hOff hi
  have hCap := cap.isLt
  rw [BitVec.lt_def, BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  exact ⟨rfl, by omega⟩

/-- Stack-Frame Lifetime Safety Law: popping a callee stack frame (`sCaller.curFrame + 1`)
    guarantees that any escaping reference `.frameLocal (sCaller.curFrame + 1) x` to a dead
    callee local variable deterministically traps on both load and store (`readRef = none`
    and `writeRef = none`). -/
theorem State.popCallFrame_traps_dangling_callee_ref (sAfter sCaller : State) (x : String) :
    (sAfter.popCallFrame sCaller).readRef (.frameLocal (sCaller.curFrame + 1) x) = none ∧
    ∀ v, (sAfter.popCallFrame sCaller).writeRef (.frameLocal (sCaller.curFrame + 1) x) v = none := by
  have hNotLe : ¬ (sCaller.curFrame + 1 ≤ sCaller.curFrame) := by omega
  constructor
  · simp [State.popCallFrame, State.readRef, hNotLe]
  · intro v
    simp [State.popCallFrame, State.writeRef, hNotLe]

/-- Stack-Frame Isolation Law: pushing a callee frame (`pushCallFrame`) and mutating local
    variables (`setVar`) inside the callee never perturbs any caller or ancestor stack frame
    (`fid ≤ sCaller.curFrame`). -/
theorem State.callee_setVar_preserves_caller_frames
    (sCaller : State) (ps : List String) (vs : List Val)
    (y : String) (v : Val) (fid : Nat) (x : String)
    (hFid : fid ≤ sCaller.curFrame) :
    ((sCaller.pushCallFrame ps vs).setVar y v).readRef (.frameLocal fid x) =
    sCaller.readRef (.frameLocal fid x) := by
  have hNe : fid ≠ sCaller.curFrame + 1 := by omega
  have hLeCallee : fid ≤ sCaller.curFrame + 1 := by omega
  simp [State.pushCallFrame, State.setVar, State.setFrameVar, State.readRef,
    hFid, hLeCallee, hNe]

/-- Frame-Pop Restoration Law: popping a callee frame preserves every global `mem` cell and
    every caller/ancestor stack slot (`fid ≤ sCaller.curFrame`) updated through passed `#x`
    `MemRef` pointers during the call. -/
theorem State.popCallFrame_preserves_caller_frames_and_mem
    (sAfter sCaller : State) (fid : Nat) (x : String) (hFid : fid ≤ sCaller.curFrame)
    (reg : String) (idx : Word) :
    (sAfter.popCallFrame sCaller).frames fid x = sAfter.frames fid x ∧
    (sAfter.popCallFrame sCaller).readRef (.memCell reg idx) =
      sAfter.readRef (.memCell reg idx) := by
  have hNe : fid ≠ sCaller.curFrame + 1 := by omega
  constructor
  · simp [State.popCallFrame, hNe]
  · simp [State.popCallFrame, State.readRef]

/- =========================================================================
   Total Left-to-Right Pure Expression & `pred` Evaluator
   ========================================================================= -/

mutual
/-- Fuel-bounded total expression evaluator (`pFuel` bounds nested `pred` calls;
    `mod.preds.length + 1` suffices for every acyclic `pred` DAG). -/
def evalExprAux (pFuel : Nat) (mod : ModuleIR) (s : State) : Expr → Option Val
  | .wordLit w => some (.word w)
  | .boolLit b => some (.bool b)
  | .var x =>
      match s.predVars with
      | some pEnv => pEnv x
      | none      => s.frames s.curFrame x
  | .tmp idx =>
      match s.predVars with
      | some _ => none
      | none   => s.temps s.curFrame idx
  | .constVar c => s.consts c
  | .memLoad r idxE =>
      match evalExprAux pFuel mod s idxE with
      | some (.word idx) =>
          if idx < s.memCap r then some (.word (s.mem r idx)) else none
      | _ => none
  | .refVar x =>
      match s.predVars with
      | some _ => none
      | none   =>
          if (s.frames s.curFrame x).isSome then
            some (.ref (.frameLocal s.curFrame x))
          else
            none
  | .refMem r idxE =>
      match evalExprAux pFuel mod s idxE with
      | some (.word idx) =>
          if idx < s.memCap r then some (.ref (.memCell r idx)) else none
      | _ => none
  | .fnRef fnName =>
      if (mod.findFn fnName).isSome || (mod.findExtFn fnName).isSome then
        some (.fnRef fnName)
      else
        none
  | .deref ptrE =>
      match evalExprAux pFuel mod s ptrE with
      | some (.ref r) => s.readRef r
      | _ => none
  | .unary op e =>
      match op, evalExprAux pFuel mod s e with
      | .neg,    some (.word w) => some (.word (-w))
      | .bitNot, some (.word w) => some (.word (~~~w))
      | .logNot, some (.bool b) => some (.bool (!b))
      | _,       _              => none
  | .binary .logAnd lE rE =>
      match evalExprAux pFuel mod s lE with
      | some (.bool false) => some (.bool false)
      | some (.bool true)  =>
          match evalExprAux pFuel mod s rE with
          | some (.bool rb) => some (.bool rb)
          | _               => none
      | _ => none
  | .binary .logOr lE rE =>
      match evalExprAux pFuel mod s lE with
      | some (.bool true)  => some (.bool true)
      | some (.bool false) =>
          match evalExprAux pFuel mod s rE with
          | some (.bool rb) => some (.bool rb)
          | _               => none
      | _ => none
  | .binary op lE rE =>
      match evalExprAux pFuel mod s lE, evalExprAux pFuel mod s rE with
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
  | .predCall pName args =>
      match evalExprListAux pFuel mod s args with
      | some vs =>
          match pFuel, mod.findPred pName with
          | pFuel' + 1, some pDecl =>
              if pDecl.params.length == vs.length then
                match evalExprAux pFuel' mod (s.forPred (pDecl.params.map (·.name)) vs) pDecl.body with
                | some (.bool b) => some (.bool b)
                | _ => none
              else
                none
          | _, _ => none
      | none => none
termination_by e => (pFuel, sizeOf e)

/-- Evaluates an argument list strictly left-to-right. -/
def evalExprListAux (pFuel : Nat) (mod : ModuleIR) (s : State) : List Expr → Option (List Val)
  | [] => some []
  | e :: es =>
      match evalExprAux pFuel mod s e with
      | some v =>
          match evalExprListAux pFuel mod s es with
          | some vs => some (v :: vs)
          | none    => none
      | none => none
termination_by es => (pFuel, sizeOf es)
end

def evalExpr (mod : ModuleIR) (s : State) (e : Expr) : Option Val :=
  evalExprAux (mod.preds.length + 1) mod s e

def evalExprList (mod : ModuleIR) (s : State) (es : List Expr) : Option (List Val) :=
  evalExprListAux (mod.preds.length + 1) mod s es

/-- Resolves a direct or indirect (`@fp`) call target to a declared function name. -/
def resolveCallee (mod : ModuleIR) (s : State) : Callee → Option String
  | .direct fnName => some fnName
  | .indirect ptrE =>
      match evalExpr mod s ptrE with
      | some (.fnRef fnName) => some fnName
      | _ => none

/-- Validates return-arity compatibility and binds `dest` in the caller's restored frame. -/
def applyCallDest (s : State) (dest : CallDest) (retType : Option PhysType) (retVal : Option Val) :
    Option State :=
  if retVal.isSome != retType.isSome then
    none
  else
    match dest, retVal with
    | .none, _ => some s
    | .letVar x _, some v => some (s.setVar x v)
    | .assignVar x, some v => some (s.setVar x v)
    | .letTmp idx _, some v => some (s.setTmp idx v)
    | _, none => none

/- =========================================================================
   External `ext fn` Boundary Semantics & Multi-Function `execStmt`
   ========================================================================= -/

/-- External hardware / ABI oracle: given `(extFnName, argVals, preState)`, returns
    `some (retVal, rawPostState)` or `none` on hardware/ABI fault. -/
abbrev ExtOracle := String → List Val → State → Option (Option Val × State)

def emptyExtOracle : ExtOracle := fun _ _ _ => none

/-- Projects an external oracle's post-state onto legal ABI effects (`mem` and addressable
    `frames` up to `sPre.curFrame`), preserving `curFrame`, `memCap`, `consts`, `predVars`,
    and caller non-addressable ANF `temps`. -/
def mergeExtState (sPre sRawPost : State) : State :=
  { curFrame := sPre.curFrame
    frames   := fun f x => if f ≤ sPre.curFrame then sRawPost.frames f x else none
    temps    := sPre.temps
    mem      := sRawPost.mem
    memCap   := sPre.memCap
    consts   := sPre.consts
    predVars := sPre.predVars }

/-- The argument must designate a live memory cell, even for a zero count.
    Checking the remaining capacity avoids modular addition overflow. -/
def ByteBufferContract.valid (b : ByteBufferContract) (args : List Val)
    (capacity : String → Word) : Bool :=
  match args[b.pointer]?, args[b.count]? with
  | some (.ref (.memCell r off)), some (.word len) =>
      off < capacity r && len ≤ capacity r - off
  | _, _ => false

/-- Byte I/O may change only the union of writable windows. The external
    implementation must also preserve active stack slots and byte widths. -/
def ByteEffects (decl : ExtFnDecl) (args : List Val) (before after : State) : Prop :=
  decl.buffers ≠ [] →
    (∀ f, f ≤ before.curFrame → after.frames f = before.frames f) ∧
    ∀ r i, after.mem r i ≠ before.mem r i →
      after.mem r i < 256 ∧
      ∃ b ∈ decl.buffers, b.writable = true ∧ ∃ off len : Word,
        args[b.pointer]? = some (.ref (.memCell r off)) ∧
        args[b.count]? = some (.word len) ∧ off ≤ i ∧ i - off < len

/-- Evaluates the byte windows and optional precondition in an ephemeral parameter frame. -/
def evalExtPre (mod : ModuleIR) (extDecl : ExtFnDecl) (argVals : List Val) (s : State) :
    Option Bool :=
  if !extDecl.buffers.all (fun b => b.valid argVals s.memCap) then some false else
  match extDecl.preCond with
  | none => some true
  | some preE =>
      let sFrame := s.pushCallFrame (extDecl.params.map (·.name)) argVals
      match evalExpr mod sFrame preE with
      | some (.bool b) => some b
      | _ => none

/-- Evaluates an `ext fn`'s optional postcondition in an ephemeral parameter + return frame. -/
def evalExtPost (mod : ModuleIR) (extDecl : ExtFnDecl) (argVals : List Val)
    (retVal : Option Val) (sPost : State) : Option Bool :=
  match extDecl.postCond with
  | none => some true
  | some postE =>
      let baseFrame := sPost.pushCallFrame (extDecl.params.map (·.name)) argVals
      let fullFrame :=
        match extDecl.retName, retVal with
        | some rName, some rv => baseFrame.setVar rName rv
        | _, _ => baseFrame
      match evalExpr mod fullFrame postE with
      | some (.bool b) => some b
      | _ => none

/-- Statement execution outcome distinguishing normal continuation, function return,
    `must` contract failure, UB trap, and loop/call fuel exhaustion. -/
inductive ExecOutcome where
  | next     (s : State)
  | returned (val : Option Val) (s : State)
  | mustFail
  | trap
  | outOfFuel

/-- Module constant & memory initializer producing the deterministic initial `State`. -/
def initModuleState (mod : ModuleIR) : Option State :=
  let capFn : String → Word := fun r =>
    match mod.findMem r with
    | some m => m.size
    | none   => 0#64
  let base : State :=
    { curFrame := 0
      frames   := fun _ _ => none
      temps    := fun _ _ => none
      mem      := fun _ _ => 0#64
      memCap   := capFn
      consts   := fun _ => none
      predVars := none }
  mod.consts.foldlM
    (fun st cDecl =>
      match evalExpr mod st cDecl.value with
      | some v =>
          some { st with consts := fun k => if k == cDecl.name then some v else st.consts k }
      | none => none)
    base

/-- Fuel-bounded deterministic multi-function operational semantics for `Zs-0`. -/
def execStmt (mod : ModuleIR) (ext : ExtOracle) (fuel : Nat) (s : State) (st : Stmt) :
    ExecOutcome :=
  match st with
  | .skip => .next s
  | .srcLine _ => .next s
  | .seq s1 s2 =>
      match execStmt mod ext fuel s s1 with
      | .next sMid      => execStmt mod ext fuel sMid s2
      | .returned rv s' => .returned rv s'
      | .mustFail       => .mustFail
      | .trap           => .trap
      | .outOfFuel      => .outOfFuel
  | .letBind x e _ =>
      match evalExpr mod s e with
      | some v => .next (s.setVar x v)
      | none   => .trap
  | .letTmp idx e _ =>
      match evalExpr mod s e with
      | some v => .next (s.setTmp idx v)
      | none   => .trap
  | .assignVar x e =>
      match evalExpr mod s e with
      | some v => .next (s.setVar x v)
      | none   => .trap
  | .assignTmp idx e =>
      match evalExpr mod s e with
      | some v => .next (s.setTmp idx v)
      | none   => .trap
  | .storeMem r idxE valE =>
      match evalExpr mod s idxE with
      | some (.word idx) =>
          if idx < s.memCap r then
            match evalExpr mod s valE with
            | some (.word w) => .next (s.setMem r idx w)
            | _              => .trap
          else
            .trap
      | _ => .trap
  | .storeDeref ptrE valE =>
      match evalExpr mod s ptrE with
      | some (.ref r) =>
          match evalExpr mod s valE with
          | some v =>
              match s.writeRef r v with
              | some s' => .next s'
              | none    => .trap
          | none => .trap
      | _ => .trap
  | .callStmt dest callee args =>
      match fuel with
      | 0 => .outOfFuel
      | fuel' + 1 =>
          match resolveCallee mod s callee, evalExprList mod s args with
          | some fnName, some argVals =>
              match mod.findFn fnName with
              | some fnDecl =>
                  if argVals.length == fnDecl.params.length then
                    let sCall := s.pushCallFrame (fnDecl.params.map (·.name)) argVals
                    match execStmt mod ext fuel' sCall fnDecl.body with
                    | .returned retVal sAfter =>
                        let sPop := sAfter.popCallFrame s
                        match applyCallDest sPop dest fnDecl.retType retVal with
                        | some sNext => .next sNext
                        | none       => .trap
                    | .next sAfter =>
                        if fnDecl.retType.isNone then
                          let sPop := sAfter.popCallFrame s
                          match applyCallDest sPop dest none none with
                          | some sNext => .next sNext
                          | none       => .trap
                        else
                          .trap
                    | .mustFail  => .mustFail
                    | .trap      => .trap
                    | .outOfFuel => .outOfFuel
                  else
                    .trap
              | none =>
                  match mod.findExtFn fnName with
                  | some extDecl =>
                      if argVals.length == extDecl.params.length then
                        match evalExtPre mod extDecl argVals s with
                        | some true =>
                            match ext extDecl.name argVals s.scrubTemps with
                            | some (retVal, sRawPost) =>
                                let sMerged := mergeExtState s sRawPost
                                match applyCallDest sMerged dest extDecl.retType retVal with
                                | some sNext => .next sNext
                                | none       => .trap
                            | none => .trap
                        | some false => .mustFail
                        | none       => .trap
                      else
                        .trap
                  | none => .trap
          | _, _ => .trap
  | .must c =>
      match evalExpr mod s c with
      | some (.bool true)  => .next s
      | some (.bool false) => .mustFail
      | _                  => .trap
  | .ite c tBr eBr =>
      match evalExpr mod s c with
      | some (.bool true)  => execStmt mod ext fuel s tBr
      | some (.bool false) => execStmt mod ext fuel s eBr
      | _                  => .trap
  | .whileLoop c body =>
      match fuel with
      | 0 => .outOfFuel
      | fuel' + 1 =>
          match evalExpr mod s c with
          | some (.bool false) => .next s
          | some (.bool true)  =>
              match execStmt mod ext fuel' s body with
              | .next sMid      => execStmt mod ext fuel' sMid (.whileLoop c body)
              | .returned rv s' => .returned rv s'
              | .mustFail       => .mustFail
              | .trap           => .trap
              | .outOfFuel      => .outOfFuel
          | _ => .trap
  | .ret none => .returned none s
  | .ret (some e) =>
      match evalExpr mod s e with
      | some v => .returned (some v) s
      | none   => .trap
termination_by (fuel, sizeOf st)

end Zensin
