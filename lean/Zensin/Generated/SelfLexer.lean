/- Auto-generated Lean 4 formal model, stateful semantics, and proof obligations for `SelfLexer`.
   Every `must(...)`, contract boundary, and UB-safety check in `.zs` becomes
   an explicit Lean 4 theorem obligation below. -/

namespace SelfLexer

set_option linter.unusedVariables false

abbrev Word := BitVec 64

/-- First-class functional lens for Zs `#` / `@` references (`u64#`). -/
structure MemRef (M : Type) (α : Type) where
  get : M → α
  set : M → α → M

/-- Structured control-flow outcome for join-points and fuel-bounded loops. -/
inductive ExecStep (R : Type) (S : Type) where
  | next : S → ExecStep R S
  | done : R → ExecStep R S

abbrev SRC_CAP : Word := (0x100#64)
abbrev TOK_CAP : Word := (0x100#64)
abbrev LONG_IDENT_BIT : Word := (0x8000000000000000#64)
abbrev TOK_EOF : Word := (0#64)
abbrev TOK_NL : Word := (1#64)
abbrev TOK_IDENT : Word := (2#64)
abbrev TOK_INT : Word := (3#64)
abbrev TOK_KW_FN : Word := (10#64)
abbrev TOK_KW_LET : Word := (11#64)
abbrev TOK_KW_MUST : Word := (12#64)
abbrev TOK_KW_PRED : Word := (13#64)
abbrev TOK_KW_CONST : Word := (14#64)
abbrev TOK_KW_MEM : Word := (15#64)
abbrev TOK_KW_EXT : Word := (0x10#64)
abbrev TOK_KW_WHERE : Word := (0x11#64)
abbrev TOK_KW_IF : Word := (0x12#64)
abbrev TOK_KW_ELSE : Word := (0x13#64)
abbrev TOK_KW_WHILE : Word := (0x14#64)
abbrev TOK_KW_RETURN : Word := (0x15#64)
abbrev TOK_ARROW : Word := (0x1e#64)
abbrev TOK_EQEQ : Word := (0x1f#64)
abbrev TOK_NEQ : Word := (0x20#64)
abbrev TOK_LE : Word := (0x21#64)
abbrev TOK_GE : Word := (0x22#64)
abbrev TOK_SHL : Word := (0x23#64)
abbrev TOK_SHR : Word := (0x24#64)
abbrev TOK_ANDAND : Word := (0x25#64)
abbrev TOK_OROR : Word := (0x26#64)
abbrev TOK_PUNCT_BASE : Word := (0x64#64)
abbrev PACK_FN : Word := (0x666e#64)
abbrev PACK_IF : Word := (0x6966#64)
abbrev PACK_LET : Word := (0x6c6574#64)
abbrev PACK_MEM : Word := (0x6d656d#64)
abbrev PACK_EXT : Word := (0x657874#64)
abbrev PACK_MUST : Word := (0x6d757374#64)
abbrev PACK_PRED : Word := (0x70726564#64)
abbrev PACK_ELSE : Word := (0x656c7365#64)
abbrev PACK_CONST : Word := (0x636f6e7374#64)
abbrev PACK_WHERE : Word := (0x7768657265#64)
abbrev PACK_WHILE : Word := (0x7768696c65#64)
abbrev PACK_RETURN : Word := (0x72657475726e#64)

/-- Contiguous module memory state record. -/
structure MemState where
  src_buf : Word → Word
  tok_kinds : Word → Word
  tok_vals : Word → Word
  _cells : Nat → Word := fun _ => (0#64)
  _next_cell : Nat := 0

@[simp] def MemState.set_src_buf (m : MemState) (idx : Word) (val : Word) : MemState :=
  { m with src_buf := fun i => if i == idx then val else m.src_buf i }

@[simp] def MemState.ref_src_buf (idx : Word) : MemRef MemState Word :=
  { get := fun m => m.src_buf idx, set := fun m v => m.set_src_buf idx v }

@[simp] def MemState.set_tok_kinds (m : MemState) (idx : Word) (val : Word) : MemState :=
  { m with tok_kinds := fun i => if i == idx then val else m.tok_kinds i }

@[simp] def MemState.ref_tok_kinds (idx : Word) : MemRef MemState Word :=
  { get := fun m => m.tok_kinds idx, set := fun m v => m.set_tok_kinds idx v }

@[simp] def MemState.set_tok_vals (m : MemState) (idx : Word) (val : Word) : MemState :=
  { m with tok_vals := fun i => if i == idx then val else m.tok_vals i }

@[simp] def MemState.ref_tok_vals (idx : Word) : MemRef MemState Word :=
  { get := fun m => m.tok_vals idx, set := fun m v => m.set_tok_vals idx v }

abbrev ValidSrcLen (n : Word) : Bool :=
  (n <= SRC_CAP)

abbrev ValidTokIdx (idx : Word) : Bool :=
  (idx < TOK_CAP)

abbrev is_alpha_or_underscore (ch : Word) : Bool :=
  (((((0x41#64) <= ch) && (ch <= (0x5a#64))) || (((0x61#64) <= ch) && (ch <= (0x7a#64)))) || (ch == (0x5f#64)))

abbrev is_digit (ch : Word) : Bool :=
  (((0x30#64) <= ch) && (ch <= (0x39#64)))

abbrev is_alnum_or_underscore (ch : Word) : Bool :=
  ((is_alpha_or_underscore ch) || (is_digit ch))

abbrev is_hex_or_underscore (ch : Word) : Bool :=
  ((((is_digit ch) || (((0x41#64) <= ch) && (ch <= (0x46#64)))) || (((0x61#64) <= ch) && (ch <= (0x66#64)))) || (ch == (0x5f#64)))

abbrev hex_digit_val (ch : Word) : Word :=
  if (((0x30#64) <= ch) && (ch <= (0x39#64))) = true then
    (ch - (0x30#64))
  else
    if (((0x41#64) <= ch) && (ch <= (0x46#64))) = true then
      ((ch - (0x41#64)) + (10#64))
    else
      ((ch - (0x61#64)) + (10#64))

abbrev classify_packed_word (packed : Word) : Word :=
  if (packed == PACK_FN) = true then
    TOK_KW_FN
  else
    if (packed == PACK_LET) = true then
      TOK_KW_LET
    else
      if (packed == PACK_MUST) = true then
        TOK_KW_MUST
      else
        if (packed == PACK_PRED) = true then
          TOK_KW_PRED
        else
          if (packed == PACK_CONST) = true then
            TOK_KW_CONST
          else
            if (packed == PACK_MEM) = true then
              TOK_KW_MEM
            else
              if (packed == PACK_EXT) = true then
                TOK_KW_EXT
              else
                if (packed == PACK_WHERE) = true then
                  TOK_KW_WHERE
                else
                  if (packed == PACK_IF) = true then
                    TOK_KW_IF
                  else
                    if (packed == PACK_ELSE) = true then
                      TOK_KW_ELSE
                    else
                      if (packed == PACK_WHILE) = true then
                        TOK_KW_WHILE
                      else
                        if (packed == PACK_RETURN) = true then
                          TOK_KW_RETURN
                        else
                          TOK_IDENT

abbrev classify_two_char_op (c0 : Word) (c1 : Word) : Word :=
  if ((c0 == (0x2d#64)) && (c1 == (0x3e#64))) = true then
    TOK_ARROW
  else
    if ((c0 == (0x3d#64)) && (c1 == (0x3d#64))) = true then
      TOK_EQEQ
    else
      if ((c0 == (0x21#64)) && (c1 == (0x3d#64))) = true then
        TOK_NEQ
      else
        if ((c0 == (0x3c#64)) && (c1 == (0x3d#64))) = true then
          TOK_LE
        else
          if ((c0 == (0x3e#64)) && (c1 == (0x3d#64))) = true then
            TOK_GE
          else
            if ((c0 == (0x3c#64)) && (c1 == (0x3c#64))) = true then
              TOK_SHL
            else
              if ((c0 == (0x3e#64)) && (c1 == (0x3e#64))) = true then
                TOK_SHR
              else
                if ((c0 == (0x26#64)) && (c1 == (0x26#64))) = true then
                  TOK_ANDAND
                else
                  if ((c0 == (0x7c#64)) && (c1 == (0x7c#64))) = true then
                    TOK_OROR
                  else
                    (0#64)

def emit_token (mem : MemState) (count_ptr : (MemRef MemState Word)) (kind : Word) (val : Word) : Option (Unit × MemState) :=
  let idx : Word := ((count_ptr).get mem)
  if (idx < (TOK_CAP - (1#64))) = true then
    if !((idx < TOK_CAP) = true) then none else
    let mem : MemState := mem.set_tok_kinds idx kind
    let mem : MemState := mem.set_tok_vals idx val
    let mem : MemState := (count_ptr).set mem (idx + (1#64))
    some ((), mem)
  else
    some ((), mem)

def maybe_emit_newline (mem : MemState) (count_ptr : (MemRef MemState Word)) (paren_depth : Word) : Option (Unit × MemState) :=
  if (paren_depth == (0#64)) = true then
    let count : Word := ((count_ptr).get mem)
    if ((0#64) < count) = true then
      let prev_idx : Word := (count - (1#64))
      if (prev_idx < TOK_CAP) = true then
        let prev_k : Word := (mem.tok_kinds prev_idx)
        if ((prev_k != TOK_NL) && (prev_k != (TOK_PUNCT_BASE + (0x7b#64)))) = true then
          match emit_token mem count_ptr TOK_NL (10#64) with
          | none => none
          | some ((), mem) =>
            some ((), mem)
        else
          some ((), mem)
      else
        some ((), mem)
    else
      some ((), mem)
  else
    some ((), mem)

def read_tok_kind (mem : MemState) (idx : Word) : Option (Word × MemState) :=
  some ((mem.tok_kinds idx), mem)

def read_tok_val (mem : MemState) (idx : Word) : Option (Word × MemState) :=
  some ((mem.tok_vals idx), mem)

def tokenize_buffer (mem : MemState) (src_len : Word) (fuel : Nat := 1024) : Option (Word × MemState) :=
  let i : Word := (0#64)
  let count_cell : Nat := mem._next_cell
  let count_ref : MemRef MemState Word :=
    { get := fun m => m._cells count_cell
    , set := fun m v => { m with _cells := fun k => if k == count_cell then v else m._cells k } }
  let mem : MemState := { (count_ref.set mem (0#64)) with _next_cell := count_cell + 1 }
  let paren_depth : Word := (0#64)
  let rec __loop_0 (__fuel_1_in : Nat) (mem : MemState) (i : Word) (paren_depth : Word) : Option (ExecStep (Word × MemState) (MemState × Word × Word)) :=
    match __fuel_1_in with
    | 0 => none
    | __fuel_1 + 1 =>
        if (i < src_len) = true then
          match (
          if !((i < SRC_CAP) = true) then none else
          let ch : Word := (mem.src_buf i)
          if (ch == (10#64)) = true then
            match maybe_emit_newline mem count_ref paren_depth with
            | none => none
            | some ((), mem) =>
              let i : Word := (i + (1#64))
              some (ExecStep.next (mem, i, paren_depth))
          else
            if (((ch == (13#64)) || (ch == (0x20#64))) || (ch == (9#64))) = true then
              let i : Word := (i + (1#64))
              some (ExecStep.next (mem, i, paren_depth))
            else
              if (((ch == (0x2f#64)) && ((i + (1#64)) < src_len)) && ((mem.src_buf (i + (1#64))) == (0x2f#64))) = true then
                let after_slashes : Word := (i + (2#64))
                if !((after_slashes <= src_len) = true) then none else
                let i : Word := after_slashes
                let rec __loop_2 (__fuel_3_in : Nat) (mem : MemState) (i : Word) : Option (ExecStep (Word × MemState) (MemState × Word)) :=
                  match __fuel_3_in with
                  | 0 => none
                  | __fuel_3 + 1 =>
                      if ((i < src_len) && ((mem.src_buf i) != (10#64))) = true then
                        match (
                        let i : Word := (i + (1#64))
                        some (ExecStep.next (mem, i))
                        ) with
                        | none => none
                        | some (ExecStep.done __ret) => some (ExecStep.done __ret)
                        | some (ExecStep.next (mem, i)) => __loop_2 __fuel_3 mem i
                      else
                        some (ExecStep.next (mem, i))
                match __loop_2 __fuel_1 mem i with
                | none => none
                | some (ExecStep.done __ret) => some (ExecStep.done __ret)
                | some (ExecStep.next (mem, i)) =>
                  some (ExecStep.next (mem, i, paren_depth))
              else
                if (is_digit ch) = true then
                  let val : Word := (0#64)
                  match (
                    if (((ch == (0x30#64)) && ((i + (1#64)) < src_len)) && (((mem.src_buf (i + (1#64))) == (0x78#64)) || ((mem.src_buf (i + (1#64))) == (0x58#64)))) = true then
                      let hex_start : Word := (i + (2#64))
                      if !((hex_start <= src_len) = true) then none else
                      let i : Word := hex_start
                      let rec __loop_4 (__fuel_5_in : Nat) (mem : MemState) (i : Word) (val : Word) : Option (ExecStep (Word × MemState) (MemState × Word × Word)) :=
                        match __fuel_5_in with
                        | 0 => none
                        | __fuel_5 + 1 =>
                            if ((i < src_len) && (is_hex_or_underscore (mem.src_buf i))) = true then
                              match (
                              let hc : Word := (mem.src_buf i)
                              match (
                                if (hc != (0x5f#64)) = true then
                                  let val : Word := ((val <<< (4#64)) ||| (hex_digit_val hc))
                                  some (ExecStep.next (mem, val))
                                else
                                  some (ExecStep.next (mem, val))
                              ) with
                              | none => none
                              | some (ExecStep.done __ret) => some (ExecStep.done __ret)
                              | some (ExecStep.next (mem, val)) =>
                                let i : Word := (i + (1#64))
                                some (ExecStep.next (mem, i, val))
                              ) with
                              | none => none
                              | some (ExecStep.done __ret) => some (ExecStep.done __ret)
                              | some (ExecStep.next (mem, i, val)) => __loop_4 __fuel_5 mem i val
                            else
                              some (ExecStep.next (mem, i, val))
                      match __loop_4 __fuel_1 mem i val with
                      | none => none
                      | some (ExecStep.done __ret) => some (ExecStep.done __ret)
                      | some (ExecStep.next (mem, i, val)) =>
                        some (ExecStep.next (mem, i, val))
                    else
                      let rec __loop_6 (__fuel_7_in : Nat) (mem : MemState) (i : Word) (val : Word) : Option (ExecStep (Word × MemState) (MemState × Word × Word)) :=
                        match __fuel_7_in with
                        | 0 => none
                        | __fuel_7 + 1 =>
                            if ((i < src_len) && ((is_digit (mem.src_buf i)) || ((mem.src_buf i) == (0x5f#64)))) = true then
                              match (
                              let dc : Word := (mem.src_buf i)
                              match (
                                if (dc != (0x5f#64)) = true then
                                  let val : Word := ((val * (10#64)) + (dc - (0x30#64)))
                                  some (ExecStep.next (mem, val))
                                else
                                  some (ExecStep.next (mem, val))
                              ) with
                              | none => none
                              | some (ExecStep.done __ret) => some (ExecStep.done __ret)
                              | some (ExecStep.next (mem, val)) =>
                                let i : Word := (i + (1#64))
                                some (ExecStep.next (mem, i, val))
                              ) with
                              | none => none
                              | some (ExecStep.done __ret) => some (ExecStep.done __ret)
                              | some (ExecStep.next (mem, i, val)) => __loop_6 __fuel_7 mem i val
                            else
                              some (ExecStep.next (mem, i, val))
                      match __loop_6 __fuel_1 mem i val with
                      | none => none
                      | some (ExecStep.done __ret) => some (ExecStep.done __ret)
                      | some (ExecStep.next (mem, i, val)) =>
                        some (ExecStep.next (mem, i, val))
                  ) with
                  | none => none
                  | some (ExecStep.done __ret) => some (ExecStep.done __ret)
                  | some (ExecStep.next (mem, i, val)) =>
                    match emit_token mem count_ref TOK_INT val with
                    | none => none
                    | some ((), mem) =>
                      some (ExecStep.next (mem, i, paren_depth))
                else
                  if (is_alpha_or_underscore ch) = true then
                    let packed : Word := (0#64)
                    let char_len : Word := (0#64)
                    let rec __loop_8 (__fuel_9_in : Nat) (mem : MemState) (i : Word) (packed : Word) (char_len : Word) : Option (ExecStep (Word × MemState) (MemState × Word × Word × Word)) :=
                      match __fuel_9_in with
                      | 0 => none
                      | __fuel_9 + 1 =>
                          if ((i < src_len) && (is_alnum_or_underscore (mem.src_buf i))) = true then
                            match (
                            let ic : Word := (mem.src_buf i)
                            match (
                              if (char_len < (8#64)) = true then
                                let packed : Word := ((packed <<< (8#64)) ||| ic)
                                some (ExecStep.next (mem, packed))
                              else
                                let packed : Word := (packed ||| LONG_IDENT_BIT)
                                some (ExecStep.next (mem, packed))
                            ) with
                            | none => none
                            | some (ExecStep.done __ret) => some (ExecStep.done __ret)
                            | some (ExecStep.next (mem, packed)) =>
                              let char_len : Word := (char_len + (1#64))
                              let i : Word := (i + (1#64))
                              some (ExecStep.next (mem, i, packed, char_len))
                            ) with
                            | none => none
                            | some (ExecStep.done __ret) => some (ExecStep.done __ret)
                            | some (ExecStep.next (mem, i, packed, char_len)) => __loop_8 __fuel_9 mem i packed char_len
                          else
                            some (ExecStep.next (mem, i, packed, char_len))
                    match __loop_8 __fuel_1 mem i packed char_len with
                    | none => none
                    | some (ExecStep.done __ret) => some (ExecStep.done __ret)
                    | some (ExecStep.next (mem, i, packed, char_len)) =>
                      let kw_or_id : Word := (classify_packed_word packed)
                      match emit_token mem count_ref kw_or_id packed with
                      | none => none
                      | some ((), mem) =>
                        some (ExecStep.next (mem, i, paren_depth))
                  else
                    let two_k : Word := (0#64)
                    match (
                      if ((i + (1#64)) < src_len) = true then
                        let two_k : Word := (classify_two_char_op ch (mem.src_buf (i + (1#64))))
                        some (ExecStep.next (mem, two_k))
                      else
                        some (ExecStep.next (mem, two_k))
                    ) with
                    | none => none
                    | some (ExecStep.done __ret) => some (ExecStep.done __ret)
                    | some (ExecStep.next (mem, two_k)) =>
                      if (two_k != (0#64)) = true then
                        match emit_token mem count_ref two_k (0#64) with
                        | none => none
                        | some ((), mem) =>
                          let i : Word := (i + (2#64))
                          some (ExecStep.next (mem, i, paren_depth))
                      else
                        match (
                          if ((ch == (0x28#64)) || (ch == (0x5b#64))) = true then
                            let paren_depth : Word := (paren_depth + (1#64))
                            some (ExecStep.next (mem, paren_depth))
                          else
                            if ((ch == (0x29#64)) || (ch == (0x5d#64))) = true then
                              if ((0#64) < paren_depth) = true then
                                let paren_depth : Word := (paren_depth - (1#64))
                                some (ExecStep.next (mem, paren_depth))
                              else
                                some (ExecStep.next (mem, paren_depth))
                            else
                              some (ExecStep.next (mem, paren_depth))
                        ) with
                        | none => none
                        | some (ExecStep.done __ret) => some (ExecStep.done __ret)
                        | some (ExecStep.next (mem, paren_depth)) =>
                          match (
                            if (ch == (0x3b#64)) = true then
                              match maybe_emit_newline mem count_ref paren_depth with
                              | none => none
                              | some ((), mem) =>
                                some (ExecStep.next mem)
                            else
                              match emit_token mem count_ref (TOK_PUNCT_BASE + ch) ch with
                              | none => none
                              | some ((), mem) =>
                                some (ExecStep.next mem)
                          ) with
                          | none => none
                          | some (ExecStep.done __ret) => some (ExecStep.done __ret)
                          | some (ExecStep.next mem) =>
                            let i : Word := (i + (1#64))
                            some (ExecStep.next (mem, i, paren_depth))
          ) with
          | none => none
          | some (ExecStep.done __ret) => some (ExecStep.done __ret)
          | some (ExecStep.next (mem, i, paren_depth)) => __loop_0 __fuel_1 mem i paren_depth
        else
          some (ExecStep.next (mem, i, paren_depth))
  match __loop_0 fuel mem i paren_depth with
  | none => none
  | some (ExecStep.done __ret) => some __ret
  | some (ExecStep.next (mem, i, paren_depth)) =>
    match maybe_emit_newline mem count_ref paren_depth with
    | none => none
    | some ((), mem) =>
      match (
        if ((count_ref.get mem) < TOK_CAP) = true then
          let mem : MemState := mem.set_tok_kinds (count_ref.get mem) TOK_EOF
          let mem : MemState := mem.set_tok_vals (count_ref.get mem) (0#64)
          let mem : MemState := count_ref.set mem ((count_ref.get mem) + (1#64))
          some (ExecStep.next mem)
        else
          some (ExecStep.next mem)
      ) with
      | none => none
      | some (ExecStep.done __ret) => some __ret
      | some (ExecStep.next mem) =>
        some ((count_ref.get mem), mem)

/- =========================================================================
   Extracted Proof Obligations (`must`, Preconditions, Postconditions, UB-Free)
   ========================================================================= -/

/-- [INTERNAL_MUST] at 171:9: Assertion 'must(idx < TOK_CAP)' -/
abbrev emit_token_ob_0_Prop : Prop :=
  ∀ (count_ptr : Word) (idx : Word),
    ((idx == count_ptr) = true) → ((idx < (TOK_CAP - (1#64))) = true) → ((idx < TOK_CAP) = true)

/-- [UB_BOUNDS] at 172:18: Index in bounds 'idx < 256' for 'tok_kinds' -/
abbrev emit_token_ob_1_Prop : Prop :=
  ∀ (count_ptr : Word) (idx : Word),
    ((idx == count_ptr) = true) → ((idx < (TOK_CAP - (1#64))) = true) → ((idx < TOK_CAP) = true) → ((idx < (0x100#64)) = true)

/-- [UB_BOUNDS] at 173:17: Index in bounds 'idx < 256' for 'tok_vals' -/
abbrev emit_token_ob_2_Prop : Prop :=
  ∀ (idx : Word),
    ((idx < (TOK_CAP - (1#64))) = true) → ((idx < TOK_CAP) = true) → ((idx < (0x100#64)) = true)

/-- [UB_BOUNDS] at 184:39: Index in bounds 'prev_idx < 256' for 'tok_kinds' -/
abbrev maybe_emit_newline_ob_0_Prop : Prop :=
  ∀ (count_ptr : Word) (paren_depth : Word) (count : Word) (prev_idx : Word),
    ((paren_depth == (0#64)) = true) → ((count == count_ptr) = true) → (((0#64) < count) = true) → ((prev_idx == (count - (1#64))) = true) → ((prev_idx < TOK_CAP) = true) → ((prev_idx < (0x100#64)) = true)

/-- [UB_BOUNDS] at 195:21: Index in bounds 'idx < 256' for 'tok_kinds' -/
abbrev read_tok_kind_ob_0_Prop : Prop :=
  ∀ (idx : Word),
    ((ValidTokIdx idx) = true) → ((idx < (0x100#64)) = true)

/-- [UB_BOUNDS] at 199:20: Index in bounds 'idx < 256' for 'tok_vals' -/
abbrev read_tok_val_ob_0_Prop : Prop :=
  ∀ (idx : Word),
    ((ValidTokIdx idx) = true) → ((idx < (0x100#64)) = true)

/-- [LOOP_INV_INIT] at 207:36: Loop invariant holds on entry: 'i <= src_len' -/
abbrev tokenize_buffer_ob_0_Prop : Prop :=
  ∀ (src_len : Word) (i : Word) (count : Word) (paren_depth : Word),
    ((ValidSrcLen src_len) = true) → ((i == (0#64)) = true) → ((count == (0#64)) = true) → ((paren_depth == (0#64)) = true) → ((i <= src_len) = true)

/-- [LOOP_INV_INIT] at 207:56: Loop invariant holds on entry: 'src_len <= SRC_CAP' -/
abbrev tokenize_buffer_ob_1_Prop : Prop :=
  ∀ (src_len : Word) (i : Word) (count : Word) (paren_depth : Word),
    ((ValidSrcLen src_len) = true) → ((i == (0#64)) = true) → ((count == (0#64)) = true) → ((paren_depth == (0#64)) = true) → ((src_len <= SRC_CAP) = true)

/-- [INTERNAL_MUST] at 208:9: Assertion 'must(i < SRC_CAP)' -/
abbrev tokenize_buffer_ob_2_Prop : Prop :=
  ∀ (src_len : Word) (i : Word) (count : Word),
    ((ValidSrcLen src_len) = true) → ((count == (0#64)) = true) → ((i <= src_len) = true) → ((src_len <= SRC_CAP) = true) → ((i < src_len) = true) → ((i < SRC_CAP) = true)

/-- [UB_BOUNDS] at 209:25: Index in bounds 'i < 256' for 'src_buf' -/
abbrev tokenize_buffer_ob_3_Prop : Prop :=
  ∀ (src_len : Word) (i : Word) (count : Word),
    ((ValidSrcLen src_len) = true) → ((count == (0#64)) = true) → ((i <= src_len) = true) → ((src_len <= SRC_CAP) = true) → ((i < src_len) = true) → ((i < SRC_CAP) = true) → ((i < (0x100#64)) = true)

/-- [UB_BOUNDS] at 218:64: Index in bounds 'i + 1 < 256' for 'src_buf' -/
abbrev tokenize_buffer_ob_4_Prop : Prop :=
  ∀ (mem : MemState) (src_len : Word) (i : Word) (count : Word) (ch : Word),
    ((ValidSrcLen src_len) = true) → ((count == (0#64)) = true) → ((i <= src_len) = true) → ((src_len <= SRC_CAP) = true) → ((i < src_len) = true) → ((i < SRC_CAP) = true) → ((ch == (mem.src_buf i)) = true) → ((!(ch == (10#64))) = true) → ((!(((ch == (13#64)) || (ch == (0x20#64))) || (ch == (9#64)))) = true) → (((ch == (0x2f#64)) && ((i + (1#64)) < src_len)) = true) → (((i + (1#64)) < (0x100#64)) = true)

/-- [INTERNAL_MUST] at 221:13: Assertion 'must(after_slashes <= src_len)' -/
abbrev tokenize_buffer_ob_5_Prop : Prop :=
  ∀ (mem : MemState) (src_len : Word) (i : Word) (count : Word) (ch : Word) (after_slashes : Word),
    ((ValidSrcLen src_len) = true) → ((count == (0#64)) = true) → ((i <= src_len) = true) → ((src_len <= SRC_CAP) = true) → ((i < src_len) = true) → ((i < SRC_CAP) = true) → ((ch == (mem.src_buf i)) = true) → ((!(ch == (10#64))) = true) → ((!(((ch == (13#64)) || (ch == (0x20#64))) || (ch == (9#64)))) = true) → ((((ch == (0x2f#64)) && ((i + (1#64)) < src_len)) && ((mem.src_buf (i + (1#64))) == (0x2f#64))) = true) → ((after_slashes == (i + (2#64))) = true) → ((after_slashes <= src_len) = true)

/-- [UB_BOUNDS] at 223:44: Index in bounds 'i < 256' for 'src_buf' -/
abbrev tokenize_buffer_ob_6_Prop : Prop :=
  ∀ (src_len : Word) (i : Word) (count : Word) (ch : Word) (after_slashes : Word),
    ((ValidSrcLen src_len) = true) → ((count == (0#64)) = true) → ((src_len <= SRC_CAP) = true) → ((!(ch == (10#64))) = true) → ((!(((ch == (13#64)) || (ch == (0x20#64))) || (ch == (9#64)))) = true) → ((after_slashes <= src_len) = true) → ((i == after_slashes) = true) → ((i < src_len) = true) → ((i < (0x100#64)) = true)

/-- [LOOP_INV_INIT] at 223:68: Loop invariant holds on entry: 'i <= src_len' -/
abbrev tokenize_buffer_ob_7_Prop : Prop :=
  ∀ (src_len : Word) (i : Word) (count : Word) (ch : Word) (after_slashes : Word),
    ((ValidSrcLen src_len) = true) → ((count == (0#64)) = true) → ((src_len <= SRC_CAP) = true) → ((!(ch == (10#64))) = true) → ((!(((ch == (13#64)) || (ch == (0x20#64))) || (ch == (9#64)))) = true) → ((after_slashes <= src_len) = true) → ((i == after_slashes) = true) → ((i <= src_len) = true)

/-- [LOOP_INV_INIT] at 223:88: Loop invariant holds on entry: 'src_len <= SRC_CAP' -/
abbrev tokenize_buffer_ob_8_Prop : Prop :=
  ∀ (src_len : Word) (i : Word) (count : Word) (ch : Word) (after_slashes : Word),
    ((ValidSrcLen src_len) = true) → ((count == (0#64)) = true) → ((src_len <= SRC_CAP) = true) → ((!(ch == (10#64))) = true) → ((!(((ch == (13#64)) || (ch == (0x20#64))) || (ch == (9#64)))) = true) → ((after_slashes <= src_len) = true) → ((i == after_slashes) = true) → ((src_len <= SRC_CAP) = true)

/-- [UB_BOUNDS] at 229:62: Index in bounds 'i + 1 < 256' for 'src_buf' -/
abbrev tokenize_buffer_ob_9_Prop : Prop :=
  ∀ (mem : MemState) (src_len : Word) (i : Word) (count : Word) (ch : Word) (val : Word),
    ((ValidSrcLen src_len) = true) → ((count == (0#64)) = true) → ((i <= src_len) = true) → ((src_len <= SRC_CAP) = true) → ((i < src_len) = true) → ((i < SRC_CAP) = true) → ((ch == (mem.src_buf i)) = true) → ((!(ch == (10#64))) = true) → ((!(((ch == (13#64)) || (ch == (0x20#64))) || (ch == (9#64)))) = true) → ((!(((ch == (0x2f#64)) && ((i + (1#64)) < src_len)) && ((mem.src_buf (i + (1#64))) == (0x2f#64)))) = true) → ((is_digit ch) = true) → ((val == (0#64)) = true) → (((ch == (0x30#64)) && ((i + (1#64)) < src_len)) = true) → (((i + (1#64)) < (0x100#64)) = true)

/-- [UB_BOUNDS] at 229:89: Index in bounds 'i + 1 < 256' for 'src_buf' -/
abbrev tokenize_buffer_ob_10_Prop : Prop :=
  ∀ (mem : MemState) (src_len : Word) (i : Word) (count : Word) (ch : Word) (val : Word),
    ((ValidSrcLen src_len) = true) → ((count == (0#64)) = true) → ((i <= src_len) = true) → ((src_len <= SRC_CAP) = true) → ((i < src_len) = true) → ((i < SRC_CAP) = true) → ((ch == (mem.src_buf i)) = true) → ((!(ch == (10#64))) = true) → ((!(((ch == (13#64)) || (ch == (0x20#64))) || (ch == (9#64)))) = true) → ((!(((ch == (0x2f#64)) && ((i + (1#64)) < src_len)) && ((mem.src_buf (i + (1#64))) == (0x2f#64)))) = true) → ((is_digit ch) = true) → ((val == (0#64)) = true) → (((ch == (0x30#64)) && ((i + (1#64)) < src_len)) = true) → ((!((mem.src_buf (i + (1#64))) == (0x78#64))) = true) → (((i + (1#64)) < (0x100#64)) = true)

/-- [INTERNAL_MUST] at 231:17: Assertion 'must(hex_start <= src_len)' -/
abbrev tokenize_buffer_ob_11_Prop : Prop :=
  ∀ (mem : MemState) (src_len : Word) (i : Word) (count : Word) (ch : Word) (val : Word) (hex_start : Word),
    ((ValidSrcLen src_len) = true) → ((count == (0#64)) = true) → ((i <= src_len) = true) → ((src_len <= SRC_CAP) = true) → ((i < src_len) = true) → ((i < SRC_CAP) = true) → ((ch == (mem.src_buf i)) = true) → ((!(ch == (10#64))) = true) → ((!(((ch == (13#64)) || (ch == (0x20#64))) || (ch == (9#64)))) = true) → ((!(((ch == (0x2f#64)) && ((i + (1#64)) < src_len)) && ((mem.src_buf (i + (1#64))) == (0x2f#64)))) = true) → ((is_digit ch) = true) → ((val == (0#64)) = true) → ((((ch == (0x30#64)) && ((i + (1#64)) < src_len)) && (((mem.src_buf (i + (1#64))) == (0x78#64)) || ((mem.src_buf (i + (1#64))) == (0x58#64)))) = true) → ((hex_start == (i + (2#64))) = true) → ((hex_start <= src_len) = true)

/-- [UB_BOUNDS] at 233:68: Index in bounds 'i < 256' for 'src_buf' -/
abbrev tokenize_buffer_ob_12_Prop : Prop :=
  ∀ (src_len : Word) (i : Word) (count : Word) (ch : Word) (val : Word) (hex_start : Word),
    ((ValidSrcLen src_len) = true) → ((count == (0#64)) = true) → ((src_len <= SRC_CAP) = true) → ((!(ch == (10#64))) = true) → ((!(((ch == (13#64)) || (ch == (0x20#64))) || (ch == (9#64)))) = true) → ((is_digit ch) = true) → ((val == (0#64)) = true) → ((hex_start <= src_len) = true) → ((i == hex_start) = true) → ((i < src_len) = true) → ((i < (0x100#64)) = true)

/-- [LOOP_INV_INIT] at 233:86: Loop invariant holds on entry: 'i <= src_len' -/
abbrev tokenize_buffer_ob_13_Prop : Prop :=
  ∀ (src_len : Word) (i : Word) (count : Word) (ch : Word) (val : Word) (hex_start : Word),
    ((ValidSrcLen src_len) = true) → ((count == (0#64)) = true) → ((src_len <= SRC_CAP) = true) → ((!(ch == (10#64))) = true) → ((!(((ch == (13#64)) || (ch == (0x20#64))) || (ch == (9#64)))) = true) → ((is_digit ch) = true) → ((val == (0#64)) = true) → ((hex_start <= src_len) = true) → ((i == hex_start) = true) → ((i <= src_len) = true)

/-- [LOOP_INV_INIT] at 233:106: Loop invariant holds on entry: 'src_len <= SRC_CAP' -/
abbrev tokenize_buffer_ob_14_Prop : Prop :=
  ∀ (src_len : Word) (i : Word) (count : Word) (ch : Word) (val : Word) (hex_start : Word),
    ((ValidSrcLen src_len) = true) → ((count == (0#64)) = true) → ((src_len <= SRC_CAP) = true) → ((!(ch == (10#64))) = true) → ((!(((ch == (13#64)) || (ch == (0x20#64))) || (ch == (9#64)))) = true) → ((is_digit ch) = true) → ((val == (0#64)) = true) → ((hex_start <= src_len) = true) → ((i == hex_start) = true) → ((src_len <= SRC_CAP) = true)

/-- [UB_BOUNDS] at 234:37: Index in bounds 'i < 256' for 'src_buf' -/
abbrev tokenize_buffer_ob_15_Prop : Prop :=
  ∀ (mem : MemState) (src_len : Word) (i : Word) (count : Word) (ch : Word) (hex_start : Word),
    ((ValidSrcLen src_len) = true) → ((count == (0#64)) = true) → ((src_len <= SRC_CAP) = true) → ((!(ch == (10#64))) = true) → ((!(((ch == (13#64)) || (ch == (0x20#64))) || (ch == (9#64)))) = true) → ((is_digit ch) = true) → ((hex_start <= src_len) = true) → ((i <= src_len) = true) → ((src_len <= SRC_CAP) = true) → (((i < src_len) && (is_hex_or_underscore (mem.src_buf i))) = true) → ((i < (0x100#64)) = true)

/-- [UB_SHIFT] at 236:36: Shift amount < 64 in 'val << 4' -/
abbrev tokenize_buffer_ob_16_Prop : Prop :=
  ∀ (mem : MemState) (src_len : Word) (i : Word) (count : Word) (ch : Word) (hex_start : Word) (hc : Word),
    ((ValidSrcLen src_len) = true) → ((count == (0#64)) = true) → ((src_len <= SRC_CAP) = true) → ((!(ch == (10#64))) = true) → ((!(((ch == (13#64)) || (ch == (0x20#64))) || (ch == (9#64)))) = true) → ((is_digit ch) = true) → ((hex_start <= src_len) = true) → ((i <= src_len) = true) → ((src_len <= SRC_CAP) = true) → (((i < src_len) && (is_hex_or_underscore (mem.src_buf i))) = true) → ((hc == (mem.src_buf i)) = true) → ((hc != (0x5f#64)) = true) → (((4#64) < (0x40#64)) = true)

/-- [UB_BOUNDS] at 241:57: Index in bounds 'i < 256' for 'src_buf' -/
abbrev tokenize_buffer_ob_17_Prop : Prop :=
  ∀ (mem : MemState) (src_len : Word) (i : Word) (count : Word) (ch : Word) (val : Word),
    ((ValidSrcLen src_len) = true) → ((count == (0#64)) = true) → ((i <= src_len) = true) → ((src_len <= SRC_CAP) = true) → ((i < src_len) = true) → ((i < SRC_CAP) = true) → ((ch == (mem.src_buf i)) = true) → ((!(ch == (10#64))) = true) → ((!(((ch == (13#64)) || (ch == (0x20#64))) || (ch == (9#64)))) = true) → ((!(((ch == (0x2f#64)) && ((i + (1#64)) < src_len)) && ((mem.src_buf (i + (1#64))) == (0x2f#64)))) = true) → ((is_digit ch) = true) → ((val == (0#64)) = true) → ((!(((ch == (0x30#64)) && ((i + (1#64)) < src_len)) && (((mem.src_buf (i + (1#64))) == (0x78#64)) || ((mem.src_buf (i + (1#64))) == (0x58#64))))) = true) → ((i < src_len) = true) → ((i < (0x100#64)) = true)

/-- [UB_BOUNDS] at 241:73: Index in bounds 'i < 256' for 'src_buf' -/
abbrev tokenize_buffer_ob_18_Prop : Prop :=
  ∀ (mem : MemState) (src_len : Word) (i : Word) (count : Word) (ch : Word) (val : Word),
    ((ValidSrcLen src_len) = true) → ((count == (0#64)) = true) → ((i <= src_len) = true) → ((src_len <= SRC_CAP) = true) → ((i < src_len) = true) → ((i < SRC_CAP) = true) → ((ch == (mem.src_buf i)) = true) → ((!(ch == (10#64))) = true) → ((!(((ch == (13#64)) || (ch == (0x20#64))) || (ch == (9#64)))) = true) → ((!(((ch == (0x2f#64)) && ((i + (1#64)) < src_len)) && ((mem.src_buf (i + (1#64))) == (0x2f#64)))) = true) → ((is_digit ch) = true) → ((val == (0#64)) = true) → ((!(((ch == (0x30#64)) && ((i + (1#64)) < src_len)) && (((mem.src_buf (i + (1#64))) == (0x78#64)) || ((mem.src_buf (i + (1#64))) == (0x58#64))))) = true) → ((i < src_len) = true) → ((!(is_digit (mem.src_buf i))) = true) → ((i < (0x100#64)) = true)

/-- [LOOP_INV_INIT] at 241:98: Loop invariant holds on entry: 'i <= src_len' -/
abbrev tokenize_buffer_ob_19_Prop : Prop :=
  ∀ (mem : MemState) (src_len : Word) (i : Word) (count : Word) (ch : Word) (val : Word),
    ((ValidSrcLen src_len) = true) → ((count == (0#64)) = true) → ((i <= src_len) = true) → ((src_len <= SRC_CAP) = true) → ((i < src_len) = true) → ((i < SRC_CAP) = true) → ((ch == (mem.src_buf i)) = true) → ((!(ch == (10#64))) = true) → ((!(((ch == (13#64)) || (ch == (0x20#64))) || (ch == (9#64)))) = true) → ((!(((ch == (0x2f#64)) && ((i + (1#64)) < src_len)) && ((mem.src_buf (i + (1#64))) == (0x2f#64)))) = true) → ((is_digit ch) = true) → ((val == (0#64)) = true) → ((!(((ch == (0x30#64)) && ((i + (1#64)) < src_len)) && (((mem.src_buf (i + (1#64))) == (0x78#64)) || ((mem.src_buf (i + (1#64))) == (0x58#64))))) = true) → ((i <= src_len) = true)

/-- [LOOP_INV_INIT] at 241:118: Loop invariant holds on entry: 'src_len <= SRC_CAP' -/
abbrev tokenize_buffer_ob_20_Prop : Prop :=
  ∀ (mem : MemState) (src_len : Word) (i : Word) (count : Word) (ch : Word) (val : Word),
    ((ValidSrcLen src_len) = true) → ((count == (0#64)) = true) → ((i <= src_len) = true) → ((src_len <= SRC_CAP) = true) → ((i < src_len) = true) → ((i < SRC_CAP) = true) → ((ch == (mem.src_buf i)) = true) → ((!(ch == (10#64))) = true) → ((!(((ch == (13#64)) || (ch == (0x20#64))) || (ch == (9#64)))) = true) → ((!(((ch == (0x2f#64)) && ((i + (1#64)) < src_len)) && ((mem.src_buf (i + (1#64))) == (0x2f#64)))) = true) → ((is_digit ch) = true) → ((val == (0#64)) = true) → ((!(((ch == (0x30#64)) && ((i + (1#64)) < src_len)) && (((mem.src_buf (i + (1#64))) == (0x78#64)) || ((mem.src_buf (i + (1#64))) == (0x58#64))))) = true) → ((src_len <= SRC_CAP) = true)

/-- [UB_BOUNDS] at 242:37: Index in bounds 'i < 256' for 'src_buf' -/
abbrev tokenize_buffer_ob_21_Prop : Prop :=
  ∀ (mem : MemState) (src_len : Word) (i : Word) (count : Word) (ch : Word),
    ((ValidSrcLen src_len) = true) → ((count == (0#64)) = true) → ((src_len <= SRC_CAP) = true) → ((!(ch == (10#64))) = true) → ((!(((ch == (13#64)) || (ch == (0x20#64))) || (ch == (9#64)))) = true) → ((is_digit ch) = true) → ((i <= src_len) = true) → ((src_len <= SRC_CAP) = true) → (((i < src_len) && ((is_digit (mem.src_buf i)) || ((mem.src_buf i) == (0x5f#64)))) = true) → ((i < (0x100#64)) = true)

/-- [UB_BOUNDS] at 254:66: Index in bounds 'i < 256' for 'src_buf' -/
abbrev tokenize_buffer_ob_22_Prop : Prop :=
  ∀ (mem : MemState) (src_len : Word) (i : Word) (count : Word) (ch : Word) (packed : Word) (char_len : Word),
    ((ValidSrcLen src_len) = true) → ((count == (0#64)) = true) → ((i <= src_len) = true) → ((src_len <= SRC_CAP) = true) → ((i < src_len) = true) → ((i < SRC_CAP) = true) → ((ch == (mem.src_buf i)) = true) → ((!(ch == (10#64))) = true) → ((!(((ch == (13#64)) || (ch == (0x20#64))) || (ch == (9#64)))) = true) → ((!(((ch == (0x2f#64)) && ((i + (1#64)) < src_len)) && ((mem.src_buf (i + (1#64))) == (0x2f#64)))) = true) → ((!(is_digit ch)) = true) → ((is_alpha_or_underscore ch) = true) → ((packed == (0#64)) = true) → ((char_len == (0#64)) = true) → ((i < src_len) = true) → ((i < (0x100#64)) = true)

/-- [LOOP_INV_INIT] at 254:84: Loop invariant holds on entry: 'i <= src_len' -/
abbrev tokenize_buffer_ob_23_Prop : Prop :=
  ∀ (mem : MemState) (src_len : Word) (i : Word) (count : Word) (ch : Word) (packed : Word) (char_len : Word),
    ((ValidSrcLen src_len) = true) → ((count == (0#64)) = true) → ((i <= src_len) = true) → ((src_len <= SRC_CAP) = true) → ((i < src_len) = true) → ((i < SRC_CAP) = true) → ((ch == (mem.src_buf i)) = true) → ((!(ch == (10#64))) = true) → ((!(((ch == (13#64)) || (ch == (0x20#64))) || (ch == (9#64)))) = true) → ((!(((ch == (0x2f#64)) && ((i + (1#64)) < src_len)) && ((mem.src_buf (i + (1#64))) == (0x2f#64)))) = true) → ((!(is_digit ch)) = true) → ((is_alpha_or_underscore ch) = true) → ((packed == (0#64)) = true) → ((char_len == (0#64)) = true) → ((i <= src_len) = true)

/-- [LOOP_INV_INIT] at 254:104: Loop invariant holds on entry: 'src_len <= SRC_CAP' -/
abbrev tokenize_buffer_ob_24_Prop : Prop :=
  ∀ (mem : MemState) (src_len : Word) (i : Word) (count : Word) (ch : Word) (packed : Word) (char_len : Word),
    ((ValidSrcLen src_len) = true) → ((count == (0#64)) = true) → ((i <= src_len) = true) → ((src_len <= SRC_CAP) = true) → ((i < src_len) = true) → ((i < SRC_CAP) = true) → ((ch == (mem.src_buf i)) = true) → ((!(ch == (10#64))) = true) → ((!(((ch == (13#64)) || (ch == (0x20#64))) || (ch == (9#64)))) = true) → ((!(((ch == (0x2f#64)) && ((i + (1#64)) < src_len)) && ((mem.src_buf (i + (1#64))) == (0x2f#64)))) = true) → ((!(is_digit ch)) = true) → ((is_alpha_or_underscore ch) = true) → ((packed == (0#64)) = true) → ((char_len == (0#64)) = true) → ((src_len <= SRC_CAP) = true)

/-- [UB_BOUNDS] at 255:33: Index in bounds 'i < 256' for 'src_buf' -/
abbrev tokenize_buffer_ob_25_Prop : Prop :=
  ∀ (mem : MemState) (src_len : Word) (i : Word) (count : Word) (ch : Word),
    ((ValidSrcLen src_len) = true) → ((count == (0#64)) = true) → ((src_len <= SRC_CAP) = true) → ((!(ch == (10#64))) = true) → ((!(((ch == (13#64)) || (ch == (0x20#64))) || (ch == (9#64)))) = true) → ((!(is_digit ch)) = true) → ((is_alpha_or_underscore ch) = true) → ((i <= src_len) = true) → ((src_len <= SRC_CAP) = true) → (((i < src_len) && (is_alnum_or_underscore (mem.src_buf i))) = true) → ((i < (0x100#64)) = true)

/-- [UB_SHIFT] at 257:38: Shift amount < 64 in 'packed << 8' -/
abbrev tokenize_buffer_ob_26_Prop : Prop :=
  ∀ (mem : MemState) (src_len : Word) (i : Word) (count : Word) (ch : Word) (char_len : Word) (ic : Word),
    ((ValidSrcLen src_len) = true) → ((count == (0#64)) = true) → ((src_len <= SRC_CAP) = true) → ((!(ch == (10#64))) = true) → ((!(((ch == (13#64)) || (ch == (0x20#64))) || (ch == (9#64)))) = true) → ((!(is_digit ch)) = true) → ((is_alpha_or_underscore ch) = true) → ((i <= src_len) = true) → ((src_len <= SRC_CAP) = true) → (((i < src_len) && (is_alnum_or_underscore (mem.src_buf i))) = true) → ((ic == (mem.src_buf i)) = true) → ((char_len < (8#64)) = true) → (((8#64) < (0x40#64)) = true)

/-- [UB_BOUNDS] at 270:57: Index in bounds 'i + 1 < 256' for 'src_buf' -/
abbrev tokenize_buffer_ob_27_Prop : Prop :=
  ∀ (mem : MemState) (src_len : Word) (i : Word) (count : Word) (ch : Word) (two_k : Word),
    ((ValidSrcLen src_len) = true) → ((count == (0#64)) = true) → ((i <= src_len) = true) → ((src_len <= SRC_CAP) = true) → ((i < src_len) = true) → ((i < SRC_CAP) = true) → ((ch == (mem.src_buf i)) = true) → ((!(ch == (10#64))) = true) → ((!(((ch == (13#64)) || (ch == (0x20#64))) || (ch == (9#64)))) = true) → ((!(((ch == (0x2f#64)) && ((i + (1#64)) < src_len)) && ((mem.src_buf (i + (1#64))) == (0x2f#64)))) = true) → ((!(is_digit ch)) = true) → ((!(is_alpha_or_underscore ch)) = true) → ((two_k == (0#64)) = true) → (((i + (1#64)) < src_len) = true) → (((i + (1#64)) < (0x100#64)) = true)

/-- [UB_BOUNDS] at 299:18: Index in bounds 'count < 256' for 'tok_kinds' -/
abbrev tokenize_buffer_ob_28_Prop : Prop :=
  ∀ (src_len : Word) (i : Word) (count : Word),
    ((ValidSrcLen src_len) = true) → ((i <= src_len) = true) → ((src_len <= SRC_CAP) = true) → ((!(i < src_len)) = true) → ((count < TOK_CAP) = true) → ((count < (0x100#64)) = true)

/-- [UB_BOUNDS] at 300:17: Index in bounds 'count < 256' for 'tok_vals' -/
abbrev tokenize_buffer_ob_29_Prop : Prop :=
  ∀ (src_len : Word) (i : Word) (count : Word),
    ((ValidSrcLen src_len) = true) → ((i <= src_len) = true) → ((src_len <= SRC_CAP) = true) → ((!(i < src_len)) = true) → ((count < TOK_CAP) = true) → ((count < (0x100#64)) = true)

/-- Complete module proof gate: every obligation must be inhabited without `sorry`. -/
structure ProofSuite : Prop where
  emit_token_ob_0_holds : emit_token_ob_0_Prop
  emit_token_ob_1_holds : emit_token_ob_1_Prop
  emit_token_ob_2_holds : emit_token_ob_2_Prop
  maybe_emit_newline_ob_0_holds : maybe_emit_newline_ob_0_Prop
  read_tok_kind_ob_0_holds : read_tok_kind_ob_0_Prop
  read_tok_val_ob_0_holds : read_tok_val_ob_0_Prop
  tokenize_buffer_ob_0_holds : tokenize_buffer_ob_0_Prop
  tokenize_buffer_ob_1_holds : tokenize_buffer_ob_1_Prop
  tokenize_buffer_ob_2_holds : tokenize_buffer_ob_2_Prop
  tokenize_buffer_ob_3_holds : tokenize_buffer_ob_3_Prop
  tokenize_buffer_ob_4_holds : tokenize_buffer_ob_4_Prop
  tokenize_buffer_ob_5_holds : tokenize_buffer_ob_5_Prop
  tokenize_buffer_ob_6_holds : tokenize_buffer_ob_6_Prop
  tokenize_buffer_ob_7_holds : tokenize_buffer_ob_7_Prop
  tokenize_buffer_ob_8_holds : tokenize_buffer_ob_8_Prop
  tokenize_buffer_ob_9_holds : tokenize_buffer_ob_9_Prop
  tokenize_buffer_ob_10_holds : tokenize_buffer_ob_10_Prop
  tokenize_buffer_ob_11_holds : tokenize_buffer_ob_11_Prop
  tokenize_buffer_ob_12_holds : tokenize_buffer_ob_12_Prop
  tokenize_buffer_ob_13_holds : tokenize_buffer_ob_13_Prop
  tokenize_buffer_ob_14_holds : tokenize_buffer_ob_14_Prop
  tokenize_buffer_ob_15_holds : tokenize_buffer_ob_15_Prop
  tokenize_buffer_ob_16_holds : tokenize_buffer_ob_16_Prop
  tokenize_buffer_ob_17_holds : tokenize_buffer_ob_17_Prop
  tokenize_buffer_ob_18_holds : tokenize_buffer_ob_18_Prop
  tokenize_buffer_ob_19_holds : tokenize_buffer_ob_19_Prop
  tokenize_buffer_ob_20_holds : tokenize_buffer_ob_20_Prop
  tokenize_buffer_ob_21_holds : tokenize_buffer_ob_21_Prop
  tokenize_buffer_ob_22_holds : tokenize_buffer_ob_22_Prop
  tokenize_buffer_ob_23_holds : tokenize_buffer_ob_23_Prop
  tokenize_buffer_ob_24_holds : tokenize_buffer_ob_24_Prop
  tokenize_buffer_ob_25_holds : tokenize_buffer_ob_25_Prop
  tokenize_buffer_ob_26_holds : tokenize_buffer_ob_26_Prop
  tokenize_buffer_ob_27_holds : tokenize_buffer_ob_27_Prop
  tokenize_buffer_ob_28_holds : tokenize_buffer_ob_28_Prop
  tokenize_buffer_ob_29_holds : tokenize_buffer_ob_29_Prop

end SelfLexer
