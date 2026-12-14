/- Auto-generated Lean 4 formal model, stateful semantics, and proof obligations for `LspTokens`.
   Every `must(...)`, contract boundary, and UB-safety check in `.zs` becomes
   an explicit Lean 4 theorem obligation below. -/

namespace LspTokens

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

abbrev LSP_SRC_CAP : Word := (0x10000#64)
abbrev LSP_MAX_TOKENS : Word := (0x2000#64)
abbrev LSP_DATA_CAP : Word := (0xa000#64)
abbrev LONG_IDENT_BIT : Word := (0x8000000000000000#64)
abbrev ST_KEYWORD : Word := (0#64)
abbrev ST_MACRO : Word := (1#64)
abbrev ST_MODIFIER : Word := (2#64)
abbrev ST_TYPE : Word := (3#64)
abbrev ST_FUNCTION : Word := (4#64)
abbrev ST_VARIABLE : Word := (5#64)
abbrev ST_NUMBER : Word := (6#64)
abbrev ST_OPERATOR : Word := (7#64)
abbrev ST_COMMENT : Word := (8#64)
abbrev MOD_NONE : Word := (0#64)
abbrev MOD_DECLARATION : Word := (1#64)
abbrev MOD_READONLY : Word := (2#64)
abbrev MOD_REFERENCE_SIGIL : Word := (4#64)
abbrev MOD_CONTRACT_GATE : Word := (8#64)
abbrev MOD_EXT_BOUNDARY : Word := (0x10#64)
abbrev PACK_FN : Word := (0x666e#64)
abbrev PACK_IF : Word := (0x6966#64)
abbrev PACK_LET : Word := (0x6c6574#64)
abbrev PACK_MEM : Word := (0x6d656d#64)
abbrev PACK_EXT : Word := (0x657874#64)
abbrev PACK_U64 : Word := (0x753634#64)
abbrev PACK_MUST : Word := (0x6d757374#64)
abbrev PACK_PRED : Word := (0x70726564#64)
abbrev PACK_ELSE : Word := (0x656c7365#64)
abbrev PACK_BOOL : Word := (0x626f6f6c#64)
abbrev PACK_WORD : Word := (0x576f7264#64)
abbrev PACK_TYPE : Word := (0x54797065#64)
abbrev PACK_TRUE : Word := (0x74727565#64)
abbrev PACK_CONST : Word := (0x636f6e7374#64)
abbrev PACK_WHERE : Word := (0x7768657265#64)
abbrev PACK_WHILE : Word := (0x7768696c65#64)
abbrev PACK_FALSE : Word := (0x66616c7365#64)
abbrev PACK_RETURN : Word := (0x72657475726e#64)
abbrev PACK_INVARIAN_PREFIX : Word := (0xe96e76617269616e#64)

/-- Contiguous module memory state record. -/
structure MemState where
  lsp_src : Word → Word
  lsp_data : Word → Word
  _cells : Nat → Word := fun _ => (0#64)
  _next_cell : Nat := 0

@[simp] def MemState.set_lsp_src (m : MemState) (idx : Word) (val : Word) : MemState :=
  { m with lsp_src := fun i => if i == idx then val else m.lsp_src i }

@[simp] def MemState.ref_lsp_src (idx : Word) : MemRef MemState Word :=
  { get := fun m => m.lsp_src idx, set := fun m v => m.set_lsp_src idx v }

@[simp] def MemState.set_lsp_data (m : MemState) (idx : Word) (val : Word) : MemState :=
  { m with lsp_data := fun i => if i == idx then val else m.lsp_data i }

@[simp] def MemState.ref_lsp_data (idx : Word) : MemRef MemState Word :=
  { get := fun m => m.lsp_data idx, set := fun m v => m.set_lsp_data idx v }

abbrev ValidLspSrcLen (n : Word) : Bool :=
  (n <= LSP_SRC_CAP)

abbrev ValidLspDataIdx (idx : Word) : Bool :=
  (idx < LSP_DATA_CAP)

abbrev is_upper (ch : Word) : Bool :=
  (((0x41#64) <= ch) && (ch <= (0x5a#64)))

abbrev is_lower (ch : Word) : Bool :=
  (((0x61#64) <= ch) && (ch <= (0x7a#64)))

abbrev is_alpha_or_underscore (ch : Word) : Bool :=
  (((is_upper ch) || (is_lower ch)) || (ch == (0x5f#64)))

abbrev is_digit (ch : Word) : Bool :=
  (((0x30#64) <= ch) && (ch <= (0x39#64)))

abbrev is_alnum_or_underscore (ch : Word) : Bool :=
  ((is_alpha_or_underscore ch) || (is_digit ch))

abbrev is_hex_or_underscore (ch : Word) : Bool :=
  ((((is_digit ch) || (((0x41#64) <= ch) && (ch <= (0x46#64)))) || (((0x61#64) <= ch) && (ch <= (0x66#64)))) || (ch == (0x5f#64)))

abbrev is_bin_or_underscore (ch : Word) : Bool :=
  (((ch == (0x30#64)) || (ch == (0x31#64))) || (ch == (0x5f#64)))

abbrev is_two_char_op (c0 : Word) (c1 : Word) : Bool :=
  if ((c0 == (0x2d#64)) && (c1 == (0x3e#64))) = true then
    true
  else
    if (((((c0 == (0x3d#64)) || (c0 == (0x21#64))) || (c0 == (0x3c#64))) || (c0 == (0x3e#64))) && (c1 == (0x3d#64))) = true then
      true
    else
      if ((c0 == (0x3c#64)) && (c1 == (0x3c#64))) = true then
        true
      else
        if ((c0 == (0x3e#64)) && (c1 == (0x3e#64))) = true then
          true
        else
          if ((c0 == (0x26#64)) && (c1 == (0x26#64))) = true then
            true
          else
            if ((c0 == (0x7c#64)) && (c1 == (0x7c#64))) = true then
              true
            else
              false

abbrev is_punct_delimiter (ch : Word) : Bool :=
  (((((((((ch == (0x28#64)) || (ch == (0x29#64))) || (ch == (0x5b#64))) || (ch == (0x5d#64))) || (ch == (0x7b#64))) || (ch == (0x7d#64))) || (ch == (0x2c#64))) || (ch == (0x3a#64))) || (ch == (0x3b#64)))

def read_lsp_data (mem : MemState) (idx : Word) : Option (Word × MemState) :=
  some ((mem.lsp_data idx), mem)

def emit_lsp_token (mem : MemState) (tok_count_ptr : (MemRef MemState Word)) (prev_line_ptr : (MemRef MemState Word)) (prev_col_ptr : (MemRef MemState Word)) (line : Word) (col : Word) (length : Word) (tok_type : Word) (tok_mods : Word) : Option (Unit × MemState) :=
  let t_idx : Word := ((tok_count_ptr).get mem)
  if ((t_idx < LSP_MAX_TOKENS) && ((0#64) < length)) = true then
    let base : Word := (t_idx * (5#64))
    if !(((base + (4#64)) < LSP_DATA_CAP) = true) then none else
    let p_line : Word := ((prev_line_ptr).get mem)
    let p_col : Word := ((prev_col_ptr).get mem)
    if (p_line <= line) = true then
      let d_line : Word := (line - p_line)
      let d_col : Word := col
      match (
        if (d_line == (0#64)) = true then
          if (p_col <= col) = true then
            let d_col : Word := (col - p_col)
            some (ExecStep.next (mem, d_col))
          else
            let d_col : Word := (0#64)
            some (ExecStep.next (mem, d_col))
        else
          some (ExecStep.next (mem, d_col))
      ) with
      | none => none
      | some (ExecStep.done __ret) => some __ret
      | some (ExecStep.next (mem, d_col)) =>
        let mem : MemState := mem.set_lsp_data base d_line
        let mem : MemState := mem.set_lsp_data (base + (1#64)) d_col
        let mem : MemState := mem.set_lsp_data (base + (2#64)) length
        let mem : MemState := mem.set_lsp_data (base + (3#64)) tok_type
        let mem : MemState := mem.set_lsp_data (base + (4#64)) tok_mods
        let mem : MemState := (prev_line_ptr).set mem line
        let mem : MemState := (prev_col_ptr).set mem col
        let mem : MemState := (tok_count_ptr).set mem (t_idx + (1#64))
        some ((), mem)
    else
      some ((), mem)
  else
    some ((), mem)

def scan_semantic_tokens (mem : MemState) (src_len : Word) (fuel : Nat := 1024) : Option (Word × MemState) :=
  let i : Word := (0#64)
  let line : Word := (0#64)
  let col : Word := (0#64)
  let tok_count_cell : Nat := mem._next_cell
  let tok_count_ref : MemRef MemState Word :=
    { get := fun m => m._cells tok_count_cell
    , set := fun m v => { m with _cells := fun k => if k == tok_count_cell then v else m._cells k } }
  let mem : MemState := { (tok_count_ref.set mem (0#64)) with _next_cell := tok_count_cell + 1 }
  let prev_line_cell : Nat := mem._next_cell
  let prev_line_ref : MemRef MemState Word :=
    { get := fun m => m._cells prev_line_cell
    , set := fun m v => { m with _cells := fun k => if k == prev_line_cell then v else m._cells k } }
  let mem : MemState := { (prev_line_ref.set mem (0#64)) with _next_cell := prev_line_cell + 1 }
  let prev_col_cell : Nat := mem._next_cell
  let prev_col_ref : MemRef MemState Word :=
    { get := fun m => m._cells prev_col_cell
    , set := fun m v => { m with _cells := fun k => if k == prev_col_cell then v else m._cells k } }
  let mem : MemState := { (prev_col_ref.set mem (0#64)) with _next_cell := prev_col_cell + 1 }
  let expect_decl_name : Word := (0#64)
  let rec __loop_0 (__fuel_1_in : Nat) (mem : MemState) (i : Word) (line : Word) (col : Word) (expect_decl_name : Word) : Option (ExecStep (Word × MemState) (MemState × Word × Word × Word × Word)) :=
    match __fuel_1_in with
    | 0 => none
    | __fuel_1 + 1 =>
        if (i < src_len) = true then
          match (
          if !((i < LSP_SRC_CAP) = true) then none else
          let ch : Word := (mem.lsp_src i)
          if (ch == (10#64)) = true then
            let line : Word := (line + (1#64))
            let col : Word := (0#64)
            let i : Word := (i + (1#64))
            some (ExecStep.next (mem, i, line, col, expect_decl_name))
          else
            if (ch == (13#64)) = true then
              let i : Word := (i + (1#64))
              some (ExecStep.next (mem, i, line, col, expect_decl_name))
            else
              if ((ch == (0x20#64)) || (ch == (9#64))) = true then
                let col : Word := (col + (1#64))
                let i : Word := (i + (1#64))
                some (ExecStep.next (mem, i, line, col, expect_decl_name))
              else
                if (((ch == (0x2f#64)) && ((i + (1#64)) < src_len)) && ((mem.lsp_src (i + (1#64))) == (0x2f#64))) = true then
                  let start_col : Word := col
                  let start_i : Word := i
                  let after_slashes : Word := (i + (2#64))
                  if !((after_slashes <= src_len) = true) then none else
                  let i : Word := after_slashes
                  let col : Word := (col + (2#64))
                  let rec __loop_2 (__fuel_3_in : Nat) (mem : MemState) (i : Word) (col : Word) : Option (ExecStep (Word × MemState) (MemState × Word × Word)) :=
                    match __fuel_3_in with
                    | 0 => none
                    | __fuel_3 + 1 =>
                        if (((i < src_len) && ((mem.lsp_src i) != (10#64))) && ((mem.lsp_src i) != (13#64))) = true then
                          match (
                          let i : Word := (i + (1#64))
                          let col : Word := (col + (1#64))
                          some (ExecStep.next (mem, i, col))
                          ) with
                          | none => none
                          | some (ExecStep.done __ret) => some (ExecStep.done __ret)
                          | some (ExecStep.next (mem, i, col)) => __loop_2 __fuel_3 mem i col
                        else
                          some (ExecStep.next (mem, i, col))
                  match __loop_2 __fuel_1 mem i col with
                  | none => none
                  | some (ExecStep.done __ret) => some (ExecStep.done __ret)
                  | some (ExecStep.next (mem, i, col)) =>
                    if (start_i <= i) = true then
                      match emit_lsp_token mem tok_count_ref prev_line_ref prev_col_ref line start_col (i - start_i) ST_COMMENT MOD_NONE with
                      | none => none
                      | some ((), mem) =>
                        some (ExecStep.next (mem, i, line, col, expect_decl_name))
                    else
                      some (ExecStep.next (mem, i, line, col, expect_decl_name))
                else
                  if (((ch == (0x2f#64)) && ((i + (1#64)) < src_len)) && ((mem.lsp_src (i + (1#64))) == (0x2a#64))) = true then
                    let depth : Word := (1#64)
                    let seg_col : Word := col
                    let seg_len : Word := (2#64)
                    let after_open : Word := (i + (2#64))
                    if !((after_open <= src_len) = true) then none else
                    let i : Word := after_open
                    let col : Word := (col + (2#64))
                    let rec __loop_4 (__fuel_5_in : Nat) (mem : MemState) (i : Word) (line : Word) (col : Word) (depth : Word) (seg_col : Word) (seg_len : Word) : Option (ExecStep (Word × MemState) (MemState × Word × Word × Word × Word × Word × Word)) :=
                      match __fuel_5_in with
                      | 0 => none
                      | __fuel_5 + 1 =>
                          if ((i < src_len) && ((0#64) < depth)) = true then
                            match (
                            let bc : Word := (mem.lsp_src i)
                            if (bc == (10#64)) = true then
                              match (
                                if ((0#64) < seg_len) = true then
                                  match emit_lsp_token mem tok_count_ref prev_line_ref prev_col_ref line seg_col seg_len ST_COMMENT MOD_NONE with
                                  | none => none
                                  | some ((), mem) =>
                                    some (ExecStep.next mem)
                                else
                                  some (ExecStep.next mem)
                              ) with
                              | none => none
                              | some (ExecStep.done __ret) => some (ExecStep.done __ret)
                              | some (ExecStep.next mem) =>
                                let line : Word := (line + (1#64))
                                let col : Word := (0#64)
                                let seg_col : Word := (0#64)
                                let seg_len : Word := (0#64)
                                let i : Word := (i + (1#64))
                                some (ExecStep.next (mem, i, line, col, depth, seg_col, seg_len))
                            else
                              if (bc == (13#64)) = true then
                                let i : Word := (i + (1#64))
                                some (ExecStep.next (mem, i, line, col, depth, seg_col, seg_len))
                              else
                                if (((bc == (0x2f#64)) && ((i + (1#64)) < src_len)) && ((mem.lsp_src (i + (1#64))) == (0x2a#64))) = true then
                                  let depth : Word := (depth + (1#64))
                                  let next_open : Word := (i + (2#64))
                                  if !((next_open <= src_len) = true) then none else
                                  let i : Word := next_open
                                  let col : Word := (col + (2#64))
                                  let seg_len : Word := (seg_len + (2#64))
                                  some (ExecStep.next (mem, i, line, col, depth, seg_col, seg_len))
                                else
                                  if (((bc == (0x2a#64)) && ((i + (1#64)) < src_len)) && ((mem.lsp_src (i + (1#64))) == (0x2f#64))) = true then
                                    let depth : Word := (depth - (1#64))
                                    let next_close : Word := (i + (2#64))
                                    if !((next_close <= src_len) = true) then none else
                                    let i : Word := next_close
                                    let col : Word := (col + (2#64))
                                    let seg_len : Word := (seg_len + (2#64))
                                    some (ExecStep.next (mem, i, line, col, depth, seg_col, seg_len))
                                  else
                                    let i : Word := (i + (1#64))
                                    let col : Word := (col + (1#64))
                                    let seg_len : Word := (seg_len + (1#64))
                                    some (ExecStep.next (mem, i, line, col, depth, seg_col, seg_len))
                            ) with
                            | none => none
                            | some (ExecStep.done __ret) => some (ExecStep.done __ret)
                            | some (ExecStep.next (mem, i, line, col, depth, seg_col, seg_len)) => __loop_4 __fuel_5 mem i line col depth seg_col seg_len
                          else
                            some (ExecStep.next (mem, i, line, col, depth, seg_col, seg_len))
                    match __loop_4 __fuel_1 mem i line col depth seg_col seg_len with
                    | none => none
                    | some (ExecStep.done __ret) => some (ExecStep.done __ret)
                    | some (ExecStep.next (mem, i, line, col, depth, seg_col, seg_len)) =>
                      if ((0#64) < seg_len) = true then
                        match emit_lsp_token mem tok_count_ref prev_line_ref prev_col_ref line seg_col seg_len ST_COMMENT MOD_NONE with
                        | none => none
                        | some ((), mem) =>
                          some (ExecStep.next (mem, i, line, col, expect_decl_name))
                      else
                        some (ExecStep.next (mem, i, line, col, expect_decl_name))
                  else
                    if (is_digit ch) = true then
                      let start_col : Word := col
                      let start_i : Word := i
                      match (
                        if (((ch == (0x30#64)) && ((i + (1#64)) < src_len)) && (((mem.lsp_src (i + (1#64))) == (0x78#64)) || ((mem.lsp_src (i + (1#64))) == (0x58#64)))) = true then
                          let hex_i : Word := (i + (2#64))
                          if !((hex_i <= src_len) = true) then none else
                          let i : Word := hex_i
                          let col : Word := (col + (2#64))
                          let rec __loop_6 (__fuel_7_in : Nat) (mem : MemState) (i : Word) (col : Word) : Option (ExecStep (Word × MemState) (MemState × Word × Word)) :=
                            match __fuel_7_in with
                            | 0 => none
                            | __fuel_7 + 1 =>
                                if ((i < src_len) && (is_hex_or_underscore (mem.lsp_src i))) = true then
                                  match (
                                  let i : Word := (i + (1#64))
                                  let col : Word := (col + (1#64))
                                  some (ExecStep.next (mem, i, col))
                                  ) with
                                  | none => none
                                  | some (ExecStep.done __ret) => some (ExecStep.done __ret)
                                  | some (ExecStep.next (mem, i, col)) => __loop_6 __fuel_7 mem i col
                                else
                                  some (ExecStep.next (mem, i, col))
                          match __loop_6 __fuel_1 mem i col with
                          | none => none
                          | some (ExecStep.done __ret) => some (ExecStep.done __ret)
                          | some (ExecStep.next (mem, i, col)) =>
                            some (ExecStep.next (mem, i, col))
                        else
                          if (((ch == (0x30#64)) && ((i + (1#64)) < src_len)) && (((mem.lsp_src (i + (1#64))) == (0x62#64)) || ((mem.lsp_src (i + (1#64))) == (0x42#64)))) = true then
                            let bin_i : Word := (i + (2#64))
                            if !((bin_i <= src_len) = true) then none else
                            let i : Word := bin_i
                            let col : Word := (col + (2#64))
                            let rec __loop_8 (__fuel_9_in : Nat) (mem : MemState) (i : Word) (col : Word) : Option (ExecStep (Word × MemState) (MemState × Word × Word)) :=
                              match __fuel_9_in with
                              | 0 => none
                              | __fuel_9 + 1 =>
                                  if ((i < src_len) && (is_bin_or_underscore (mem.lsp_src i))) = true then
                                    match (
                                    let i : Word := (i + (1#64))
                                    let col : Word := (col + (1#64))
                                    some (ExecStep.next (mem, i, col))
                                    ) with
                                    | none => none
                                    | some (ExecStep.done __ret) => some (ExecStep.done __ret)
                                    | some (ExecStep.next (mem, i, col)) => __loop_8 __fuel_9 mem i col
                                  else
                                    some (ExecStep.next (mem, i, col))
                            match __loop_8 __fuel_1 mem i col with
                            | none => none
                            | some (ExecStep.done __ret) => some (ExecStep.done __ret)
                            | some (ExecStep.next (mem, i, col)) =>
                              some (ExecStep.next (mem, i, col))
                          else
                            let rec __loop_10 (__fuel_11_in : Nat) (mem : MemState) (i : Word) (col : Word) : Option (ExecStep (Word × MemState) (MemState × Word × Word)) :=
                              match __fuel_11_in with
                              | 0 => none
                              | __fuel_11 + 1 =>
                                  if ((i < src_len) && ((is_digit (mem.lsp_src i)) || ((mem.lsp_src i) == (0x5f#64)))) = true then
                                    match (
                                    let i : Word := (i + (1#64))
                                    let col : Word := (col + (1#64))
                                    some (ExecStep.next (mem, i, col))
                                    ) with
                                    | none => none
                                    | some (ExecStep.done __ret) => some (ExecStep.done __ret)
                                    | some (ExecStep.next (mem, i, col)) => __loop_10 __fuel_11 mem i col
                                  else
                                    some (ExecStep.next (mem, i, col))
                            match __loop_10 __fuel_1 mem i col with
                            | none => none
                            | some (ExecStep.done __ret) => some (ExecStep.done __ret)
                            | some (ExecStep.next (mem, i, col)) =>
                              some (ExecStep.next (mem, i, col))
                      ) with
                      | none => none
                      | some (ExecStep.done __ret) => some (ExecStep.done __ret)
                      | some (ExecStep.next (mem, i, col)) =>
                        match (
                          if (start_i <= i) = true then
                            match emit_lsp_token mem tok_count_ref prev_line_ref prev_col_ref line start_col (i - start_i) ST_NUMBER MOD_NONE with
                            | none => none
                            | some ((), mem) =>
                              some (ExecStep.next mem)
                          else
                            some (ExecStep.next mem)
                        ) with
                        | none => none
                        | some (ExecStep.done __ret) => some (ExecStep.done __ret)
                        | some (ExecStep.next mem) =>
                          let expect_decl_name : Word := (0#64)
                          some (ExecStep.next (mem, i, line, col, expect_decl_name))
                    else
                      if (is_alpha_or_underscore ch) = true then
                        let start_col : Word := col
                        let packed : Word := (0#64)
                        let char_len : Word := (0#64)
                        let starts_upper : Bool := (is_upper ch)
                        let has_lower : Bool := false
                        let last_ch : Word := ch
                        let rec __loop_12 (__fuel_13_in : Nat) (mem : MemState) (i : Word) (col : Word) (packed : Word) (char_len : Word) (has_lower : Bool) (last_ch : Word) : Option (ExecStep (Word × MemState) (MemState × Word × Word × Word × Word × Bool × Word)) :=
                          match __fuel_13_in with
                          | 0 => none
                          | __fuel_13 + 1 =>
                              if ((i < src_len) && (is_alnum_or_underscore (mem.lsp_src i))) = true then
                                match (
                                let ic : Word := (mem.lsp_src i)
                                match (
                                  if (is_lower ic) = true then
                                    let has_lower : Bool := true
                                    some (ExecStep.next (mem, has_lower))
                                  else
                                    some (ExecStep.next (mem, has_lower))
                                ) with
                                | none => none
                                | some (ExecStep.done __ret) => some (ExecStep.done __ret)
                                | some (ExecStep.next (mem, has_lower)) =>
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
                                    let last_ch : Word := ic
                                    let char_len : Word := (char_len + (1#64))
                                    let i : Word := (i + (1#64))
                                    let col : Word := (col + (1#64))
                                    some (ExecStep.next (mem, i, col, packed, char_len, has_lower, last_ch))
                                ) with
                                | none => none
                                | some (ExecStep.done __ret) => some (ExecStep.done __ret)
                                | some (ExecStep.next (mem, i, col, packed, char_len, has_lower, last_ch)) => __loop_12 __fuel_13 mem i col packed char_len has_lower last_ch
                              else
                                some (ExecStep.next (mem, i, col, packed, char_len, has_lower, last_ch))
                        match __loop_12 __fuel_1 mem i col packed char_len has_lower last_ch with
                        | none => none
                        | some (ExecStep.done __ret) => some (ExecStep.done __ret)
                        | some (ExecStep.next (mem, i, col, packed, char_len, has_lower, last_ch)) =>
                          let tok_type : Word := ST_VARIABLE
                          let tok_mods : Word := MOD_NONE
                          let next_decl : Word := (0#64)
                          match (
                            if ((((packed == PACK_MUST) || (packed == PACK_WHERE)) || (packed == PACK_PRED)) || (((char_len == (9#64)) && (packed == PACK_INVARIAN_PREFIX)) && (last_ch == (0x74#64)))) = true then
                              let tok_type : Word := ST_MACRO
                              let tok_mods : Word := MOD_CONTRACT_GATE
                              if (packed == PACK_PRED) = true then
                                let next_decl : Word := (1#64)
                                some (ExecStep.next (mem, tok_type, tok_mods, next_decl))
                              else
                                some (ExecStep.next (mem, tok_type, tok_mods, next_decl))
                            else
                              if ((packed == PACK_EXT) || (packed == PACK_MEM)) = true then
                                let tok_type : Word := ST_MODIFIER
                                let tok_mods : Word := MOD_EXT_BOUNDARY
                                if (packed == PACK_MEM) = true then
                                  let next_decl : Word := (1#64)
                                  some (ExecStep.next (mem, tok_type, tok_mods, next_decl))
                                else
                                  some (ExecStep.next (mem, tok_type, tok_mods, next_decl))
                              else
                                if (((((((packed == PACK_FN) || (packed == PACK_LET)) || (packed == PACK_CONST)) || (packed == PACK_IF)) || (packed == PACK_ELSE)) || (packed == PACK_WHILE)) || (packed == PACK_RETURN)) = true then
                                  let tok_type : Word := ST_KEYWORD
                                  if (((packed == PACK_FN) || (packed == PACK_LET)) || (packed == PACK_CONST)) = true then
                                    let next_decl : Word := (1#64)
                                    some (ExecStep.next (mem, tok_type, tok_mods, next_decl))
                                  else
                                    some (ExecStep.next (mem, tok_type, tok_mods, next_decl))
                                else
                                  if ((((packed == PACK_U64) || (packed == PACK_BOOL)) || (packed == PACK_WORD)) || (packed == PACK_TYPE)) = true then
                                    let tok_type : Word := ST_TYPE
                                    some (ExecStep.next (mem, tok_type, tok_mods, next_decl))
                                  else
                                    if ((packed == PACK_TRUE) || (packed == PACK_FALSE)) = true then
                                      let tok_type : Word := ST_KEYWORD
                                      some (ExecStep.next (mem, tok_type, tok_mods, next_decl))
                                    else
                                      match (
                                        if (expect_decl_name == (1#64)) = true then
                                          let tok_mods : Word := MOD_DECLARATION
                                          some (ExecStep.next (mem, tok_mods))
                                        else
                                          some (ExecStep.next (mem, tok_mods))
                                      ) with
                                      | none => none
                                      | some (ExecStep.done __ret) => some (ExecStep.done __ret)
                                      | some (ExecStep.next (mem, tok_mods)) =>
                                        if (starts_upper && has_lower) = true then
                                          let tok_type : Word := ST_TYPE
                                          some (ExecStep.next (mem, tok_type, tok_mods, next_decl))
                                        else
                                          if (starts_upper && (!has_lower)) = true then
                                            let tok_type : Word := ST_VARIABLE
                                            let tok_mods : Word := (tok_mods ||| MOD_READONLY)
                                            some (ExecStep.next (mem, tok_type, tok_mods, next_decl))
                                          else
                                            if ((i < src_len) && ((mem.lsp_src i) == (0x28#64))) = true then
                                              let tok_type : Word := ST_FUNCTION
                                              some (ExecStep.next (mem, tok_type, tok_mods, next_decl))
                                            else
                                              some (ExecStep.next (mem, tok_type, tok_mods, next_decl))
                          ) with
                          | none => none
                          | some (ExecStep.done __ret) => some (ExecStep.done __ret)
                          | some (ExecStep.next (mem, tok_type, tok_mods, next_decl)) =>
                            match emit_lsp_token mem tok_count_ref prev_line_ref prev_col_ref line start_col char_len tok_type tok_mods with
                            | none => none
                            | some ((), mem) =>
                              let expect_decl_name : Word := next_decl
                              some (ExecStep.next (mem, i, line, col, expect_decl_name))
                      else
                        let expect_decl_name : Word := (0#64)
                        if ((i + (1#64)) < src_len) = true then
                          if (is_two_char_op ch (mem.lsp_src (i + (1#64)))) = true then
                            match emit_lsp_token mem tok_count_ref prev_line_ref prev_col_ref line col (2#64) ST_OPERATOR MOD_NONE with
                            | none => none
                            | some ((), mem) =>
                              let i : Word := (i + (2#64))
                              let col : Word := (col + (2#64))
                              some (ExecStep.next (mem, i, line, col, expect_decl_name))
                          else
                            match (
                              if ((ch == (0x23#64)) || (ch == (0x40#64))) = true then
                                match emit_lsp_token mem tok_count_ref prev_line_ref prev_col_ref line col (1#64) ST_OPERATOR MOD_REFERENCE_SIGIL with
                                | none => none
                                | some ((), mem) =>
                                  some (ExecStep.next mem)
                              else
                                if (!(is_punct_delimiter ch)) = true then
                                  match emit_lsp_token mem tok_count_ref prev_line_ref prev_col_ref line col (1#64) ST_OPERATOR MOD_NONE with
                                  | none => none
                                  | some ((), mem) =>
                                    some (ExecStep.next mem)
                                else
                                  some (ExecStep.next mem)
                            ) with
                            | none => none
                            | some (ExecStep.done __ret) => some (ExecStep.done __ret)
                            | some (ExecStep.next mem) =>
                              let i : Word := (i + (1#64))
                              let col : Word := (col + (1#64))
                              some (ExecStep.next (mem, i, line, col, expect_decl_name))
                        else
                          match (
                            if ((ch == (0x23#64)) || (ch == (0x40#64))) = true then
                              match emit_lsp_token mem tok_count_ref prev_line_ref prev_col_ref line col (1#64) ST_OPERATOR MOD_REFERENCE_SIGIL with
                              | none => none
                              | some ((), mem) =>
                                some (ExecStep.next mem)
                            else
                              if (!(is_punct_delimiter ch)) = true then
                                match emit_lsp_token mem tok_count_ref prev_line_ref prev_col_ref line col (1#64) ST_OPERATOR MOD_NONE with
                                | none => none
                                | some ((), mem) =>
                                  some (ExecStep.next mem)
                              else
                                some (ExecStep.next mem)
                          ) with
                          | none => none
                          | some (ExecStep.done __ret) => some (ExecStep.done __ret)
                          | some (ExecStep.next mem) =>
                            let i : Word := (i + (1#64))
                            let col : Word := (col + (1#64))
                            some (ExecStep.next (mem, i, line, col, expect_decl_name))
          ) with
          | none => none
          | some (ExecStep.done __ret) => some (ExecStep.done __ret)
          | some (ExecStep.next (mem, i, line, col, expect_decl_name)) => __loop_0 __fuel_1 mem i line col expect_decl_name
        else
          some (ExecStep.next (mem, i, line, col, expect_decl_name))
  match __loop_0 fuel mem i line col expect_decl_name with
  | none => none
  | some (ExecStep.done __ret) => some __ret
  | some (ExecStep.next (mem, i, line, col, expect_decl_name)) =>
    some (((tok_count_ref.get mem) * (5#64)), mem)

/- =========================================================================
   Extracted Proof Obligations (`must`, Preconditions, Postconditions, UB-Free)
   ========================================================================= -/

/-- [UB_BOUNDS] at 122:20: Index in bounds 'idx < 40960' for 'lsp_data' -/
abbrev read_lsp_data_ob_0_Prop : Prop :=
  ∀ (idx : Word),
    ((ValidLspDataIdx idx) = true) → ((idx < (0xa000#64)) = true)

/-- [INTERNAL_MUST] at 138:9: Assertion 'must(base + 4 < LSP_DATA_CAP)' -/
abbrev emit_lsp_token_ob_0_Prop : Prop :=
  ∀ (tok_count_ptr : Word) (length : Word) (t_idx : Word) (base : Word),
    ((t_idx == tok_count_ptr) = true) → (((t_idx < LSP_MAX_TOKENS) && ((0#64) < length)) = true) → ((base == (t_idx * (5#64))) = true) → (((base + (4#64)) < LSP_DATA_CAP) = true)

/-- [UB_BOUNDS] at 152:21: Index in bounds 'base < 40960' for 'lsp_data' -/
abbrev emit_lsp_token_ob_1_Prop : Prop :=
  ∀ (tok_count_ptr : Word) (prev_line_ptr : Word) (prev_col_ptr : Word) (line : Word) (col : Word) (length : Word) (t_idx : Word) (base : Word) (p_line : Word) (p_col : Word) (d_line : Word) (d_col : Word),
    ((t_idx == tok_count_ptr) = true) → (((t_idx < LSP_MAX_TOKENS) && ((0#64) < length)) = true) → ((base == (t_idx * (5#64))) = true) → (((base + (4#64)) < LSP_DATA_CAP) = true) → ((p_line == prev_line_ptr) = true) → ((p_col == prev_col_ptr) = true) → ((p_line <= line) = true) → ((d_line == (line - p_line)) = true) → ((((d_line == (0#64)) && (((p_col <= col) && (d_col == (col - p_col))) || ((!(p_col <= col)) && (d_col == (0#64))))) || ((d_col == col) && (!(d_line == (0#64))))) = true) → ((base < (0xa000#64)) = true)

/-- [UB_BOUNDS] at 153:21: Index in bounds 'base + 1 < 40960' for 'lsp_data' -/
abbrev emit_lsp_token_ob_2_Prop : Prop :=
  ∀ (line : Word) (col : Word) (length : Word) (t_idx : Word) (base : Word) (p_line : Word) (p_col : Word) (d_line : Word) (d_col : Word),
    (((t_idx < LSP_MAX_TOKENS) && ((0#64) < length)) = true) → ((base == (t_idx * (5#64))) = true) → (((base + (4#64)) < LSP_DATA_CAP) = true) → ((p_line <= line) = true) → ((d_line == (line - p_line)) = true) → ((((d_line == (0#64)) && (((p_col <= col) && (d_col == (col - p_col))) || ((!(p_col <= col)) && (d_col == (0#64))))) || ((d_col == col) && (!(d_line == (0#64))))) = true) → (((base + (1#64)) < (0xa000#64)) = true)

/-- [UB_BOUNDS] at 154:21: Index in bounds 'base + 2 < 40960' for 'lsp_data' -/
abbrev emit_lsp_token_ob_3_Prop : Prop :=
  ∀ (line : Word) (col : Word) (length : Word) (t_idx : Word) (base : Word) (p_line : Word) (p_col : Word) (d_line : Word) (d_col : Word),
    (((t_idx < LSP_MAX_TOKENS) && ((0#64) < length)) = true) → ((base == (t_idx * (5#64))) = true) → (((base + (4#64)) < LSP_DATA_CAP) = true) → ((p_line <= line) = true) → ((d_line == (line - p_line)) = true) → ((((d_line == (0#64)) && (((p_col <= col) && (d_col == (col - p_col))) || ((!(p_col <= col)) && (d_col == (0#64))))) || ((d_col == col) && (!(d_line == (0#64))))) = true) → (((base + (2#64)) < (0xa000#64)) = true)

/-- [UB_BOUNDS] at 155:21: Index in bounds 'base + 3 < 40960' for 'lsp_data' -/
abbrev emit_lsp_token_ob_4_Prop : Prop :=
  ∀ (line : Word) (col : Word) (length : Word) (t_idx : Word) (base : Word) (p_line : Word) (p_col : Word) (d_line : Word) (d_col : Word),
    (((t_idx < LSP_MAX_TOKENS) && ((0#64) < length)) = true) → ((base == (t_idx * (5#64))) = true) → (((base + (4#64)) < LSP_DATA_CAP) = true) → ((p_line <= line) = true) → ((d_line == (line - p_line)) = true) → ((((d_line == (0#64)) && (((p_col <= col) && (d_col == (col - p_col))) || ((!(p_col <= col)) && (d_col == (0#64))))) || ((d_col == col) && (!(d_line == (0#64))))) = true) → (((base + (3#64)) < (0xa000#64)) = true)

/-- [UB_BOUNDS] at 156:21: Index in bounds 'base + 4 < 40960' for 'lsp_data' -/
abbrev emit_lsp_token_ob_5_Prop : Prop :=
  ∀ (line : Word) (col : Word) (length : Word) (t_idx : Word) (base : Word) (p_line : Word) (p_col : Word) (d_line : Word) (d_col : Word),
    (((t_idx < LSP_MAX_TOKENS) && ((0#64) < length)) = true) → ((base == (t_idx * (5#64))) = true) → (((base + (4#64)) < LSP_DATA_CAP) = true) → ((p_line <= line) = true) → ((d_line == (line - p_line)) = true) → ((((d_line == (0#64)) && (((p_col <= col) && (d_col == (col - p_col))) || ((!(p_col <= col)) && (d_col == (0#64))))) || ((d_col == col) && (!(d_line == (0#64))))) = true) → (((base + (4#64)) < (0xa000#64)) = true)

/-- [LOOP_INV_INIT] at 175:36: Loop invariant holds on entry: 'i <= src_len' -/
abbrev scan_semantic_tokens_ob_0_Prop : Prop :=
  ∀ (src_len : Word) (i : Word) (line : Word) (col : Word) (tok_count : Word) (prev_line : Word) (prev_col : Word) (expect_decl_name : Word),
    ((ValidLspSrcLen src_len) = true) → ((i == (0#64)) = true) → ((line == (0#64)) = true) → ((col == (0#64)) = true) → ((tok_count == (0#64)) = true) → ((prev_line == (0#64)) = true) → ((prev_col == (0#64)) = true) → ((expect_decl_name == (0#64)) = true) → ((i <= src_len) = true)

/-- [LOOP_INV_INIT] at 175:56: Loop invariant holds on entry: 'src_len <= LSP_SRC_CAP' -/
abbrev scan_semantic_tokens_ob_1_Prop : Prop :=
  ∀ (src_len : Word) (i : Word) (line : Word) (col : Word) (tok_count : Word) (prev_line : Word) (prev_col : Word) (expect_decl_name : Word),
    ((ValidLspSrcLen src_len) = true) → ((i == (0#64)) = true) → ((line == (0#64)) = true) → ((col == (0#64)) = true) → ((tok_count == (0#64)) = true) → ((prev_line == (0#64)) = true) → ((prev_col == (0#64)) = true) → ((expect_decl_name == (0#64)) = true) → ((src_len <= LSP_SRC_CAP) = true)

/-- [INTERNAL_MUST] at 176:9: Assertion 'must(i < LSP_SRC_CAP)' -/
abbrev scan_semantic_tokens_ob_2_Prop : Prop :=
  ∀ (src_len : Word) (i : Word) (tok_count : Word) (prev_line : Word) (prev_col : Word),
    ((ValidLspSrcLen src_len) = true) → ((tok_count == (0#64)) = true) → ((prev_line == (0#64)) = true) → ((prev_col == (0#64)) = true) → ((i <= src_len) = true) → ((src_len <= LSP_SRC_CAP) = true) → ((i < src_len) = true) → ((i < LSP_SRC_CAP) = true)

/-- [UB_BOUNDS] at 177:25: Index in bounds 'i < 65536' for 'lsp_src' -/
abbrev scan_semantic_tokens_ob_3_Prop : Prop :=
  ∀ (src_len : Word) (i : Word) (tok_count : Word) (prev_line : Word) (prev_col : Word),
    ((ValidLspSrcLen src_len) = true) → ((tok_count == (0#64)) = true) → ((prev_line == (0#64)) = true) → ((prev_col == (0#64)) = true) → ((i <= src_len) = true) → ((src_len <= LSP_SRC_CAP) = true) → ((i < src_len) = true) → ((i < LSP_SRC_CAP) = true) → ((i < (0x10000#64)) = true)

/-- [UB_BOUNDS] at 188:64: Index in bounds 'i + 1 < 65536' for 'lsp_src' -/
abbrev scan_semantic_tokens_ob_4_Prop : Prop :=
  ∀ (mem : MemState) (src_len : Word) (i : Word) (tok_count : Word) (prev_line : Word) (prev_col : Word) (ch : Word),
    ((ValidLspSrcLen src_len) = true) → ((tok_count == (0#64)) = true) → ((prev_line == (0#64)) = true) → ((prev_col == (0#64)) = true) → ((i <= src_len) = true) → ((src_len <= LSP_SRC_CAP) = true) → ((i < src_len) = true) → ((i < LSP_SRC_CAP) = true) → ((ch == (mem.lsp_src i)) = true) → ((!(ch == (10#64))) = true) → ((!(ch == (13#64))) = true) → ((!((ch == (0x20#64)) || (ch == (9#64)))) = true) → (((ch == (0x2f#64)) && ((i + (1#64)) < src_len)) = true) → (((i + (1#64)) < (0x10000#64)) = true)

/-- [INTERNAL_MUST] at 193:13: Assertion 'must(after_slashes <= src_len)' -/
abbrev scan_semantic_tokens_ob_5_Prop : Prop :=
  ∀ (mem : MemState) (src_len : Word) (i : Word) (col : Word) (tok_count : Word) (prev_line : Word) (prev_col : Word) (ch : Word) (start_col : Word) (start_i : Word) (after_slashes : Word),
    ((ValidLspSrcLen src_len) = true) → ((tok_count == (0#64)) = true) → ((prev_line == (0#64)) = true) → ((prev_col == (0#64)) = true) → ((i <= src_len) = true) → ((src_len <= LSP_SRC_CAP) = true) → ((i < src_len) = true) → ((i < LSP_SRC_CAP) = true) → ((ch == (mem.lsp_src i)) = true) → ((!(ch == (10#64))) = true) → ((!(ch == (13#64))) = true) → ((!((ch == (0x20#64)) || (ch == (9#64)))) = true) → ((((ch == (0x2f#64)) && ((i + (1#64)) < src_len)) && ((mem.lsp_src (i + (1#64))) == (0x2f#64))) = true) → ((start_col == col) = true) → ((start_i == i) = true) → ((after_slashes == (i + (2#64))) = true) → ((after_slashes <= src_len) = true)

/-- [UB_BOUNDS] at 196:44: Index in bounds 'i < 65536' for 'lsp_src' -/
abbrev scan_semantic_tokens_ob_6_Prop : Prop :=
  ∀ (src_len : Word) (i : Word) (tok_count : Word) (prev_line : Word) (prev_col : Word) (ch : Word) (after_slashes : Word),
    ((ValidLspSrcLen src_len) = true) → ((tok_count == (0#64)) = true) → ((prev_line == (0#64)) = true) → ((prev_col == (0#64)) = true) → ((src_len <= LSP_SRC_CAP) = true) → ((!(ch == (10#64))) = true) → ((!(ch == (13#64))) = true) → ((!((ch == (0x20#64)) || (ch == (9#64)))) = true) → ((after_slashes <= src_len) = true) → ((i == after_slashes) = true) → ((i < src_len) = true) → ((i < (0x10000#64)) = true)

/-- [UB_BOUNDS] at 196:66: Index in bounds 'i < 65536' for 'lsp_src' -/
abbrev scan_semantic_tokens_ob_7_Prop : Prop :=
  ∀ (mem : MemState) (src_len : Word) (i : Word) (tok_count : Word) (prev_line : Word) (prev_col : Word) (ch : Word) (after_slashes : Word),
    ((ValidLspSrcLen src_len) = true) → ((tok_count == (0#64)) = true) → ((prev_line == (0#64)) = true) → ((prev_col == (0#64)) = true) → ((src_len <= LSP_SRC_CAP) = true) → ((!(ch == (10#64))) = true) → ((!(ch == (13#64))) = true) → ((!((ch == (0x20#64)) || (ch == (9#64)))) = true) → ((after_slashes <= src_len) = true) → ((i == after_slashes) = true) → (((i < src_len) && ((mem.lsp_src i) != (10#64))) = true) → ((i < (0x10000#64)) = true)

/-- [LOOP_INV_INIT] at 196:90: Loop invariant holds on entry: 'i <= src_len' -/
abbrev scan_semantic_tokens_ob_8_Prop : Prop :=
  ∀ (src_len : Word) (i : Word) (tok_count : Word) (prev_line : Word) (prev_col : Word) (ch : Word) (after_slashes : Word),
    ((ValidLspSrcLen src_len) = true) → ((tok_count == (0#64)) = true) → ((prev_line == (0#64)) = true) → ((prev_col == (0#64)) = true) → ((src_len <= LSP_SRC_CAP) = true) → ((!(ch == (10#64))) = true) → ((!(ch == (13#64))) = true) → ((!((ch == (0x20#64)) || (ch == (9#64)))) = true) → ((after_slashes <= src_len) = true) → ((i == after_slashes) = true) → ((i <= src_len) = true)

/-- [LOOP_INV_INIT] at 196:110: Loop invariant holds on entry: 'src_len <= LSP_SRC_CAP' -/
abbrev scan_semantic_tokens_ob_9_Prop : Prop :=
  ∀ (src_len : Word) (i : Word) (tok_count : Word) (prev_line : Word) (prev_col : Word) (ch : Word) (after_slashes : Word),
    ((ValidLspSrcLen src_len) = true) → ((tok_count == (0#64)) = true) → ((prev_line == (0#64)) = true) → ((prev_col == (0#64)) = true) → ((src_len <= LSP_SRC_CAP) = true) → ((!(ch == (10#64))) = true) → ((!(ch == (13#64))) = true) → ((!((ch == (0x20#64)) || (ch == (9#64)))) = true) → ((after_slashes <= src_len) = true) → ((i == after_slashes) = true) → ((src_len <= LSP_SRC_CAP) = true)

/-- [UB_BOUNDS] at 203:64: Index in bounds 'i + 1 < 65536' for 'lsp_src' -/
abbrev scan_semantic_tokens_ob_10_Prop : Prop :=
  ∀ (mem : MemState) (src_len : Word) (i : Word) (tok_count : Word) (prev_line : Word) (prev_col : Word) (ch : Word),
    ((ValidLspSrcLen src_len) = true) → ((tok_count == (0#64)) = true) → ((prev_line == (0#64)) = true) → ((prev_col == (0#64)) = true) → ((i <= src_len) = true) → ((src_len <= LSP_SRC_CAP) = true) → ((i < src_len) = true) → ((i < LSP_SRC_CAP) = true) → ((ch == (mem.lsp_src i)) = true) → ((!(ch == (10#64))) = true) → ((!(ch == (13#64))) = true) → ((!((ch == (0x20#64)) || (ch == (9#64)))) = true) → ((!(((ch == (0x2f#64)) && ((i + (1#64)) < src_len)) && ((mem.lsp_src (i + (1#64))) == (0x2f#64)))) = true) → (((ch == (0x2f#64)) && ((i + (1#64)) < src_len)) = true) → (((i + (1#64)) < (0x10000#64)) = true)

/-- [INTERNAL_MUST] at 209:13: Assertion 'must(after_open <= src_len)' -/
abbrev scan_semantic_tokens_ob_11_Prop : Prop :=
  ∀ (mem : MemState) (src_len : Word) (i : Word) (col : Word) (tok_count : Word) (prev_line : Word) (prev_col : Word) (ch : Word) (depth : Word) (seg_col : Word) (seg_len : Word) (after_open : Word),
    ((ValidLspSrcLen src_len) = true) → ((tok_count == (0#64)) = true) → ((prev_line == (0#64)) = true) → ((prev_col == (0#64)) = true) → ((i <= src_len) = true) → ((src_len <= LSP_SRC_CAP) = true) → ((i < src_len) = true) → ((i < LSP_SRC_CAP) = true) → ((ch == (mem.lsp_src i)) = true) → ((!(ch == (10#64))) = true) → ((!(ch == (13#64))) = true) → ((!((ch == (0x20#64)) || (ch == (9#64)))) = true) → ((!(((ch == (0x2f#64)) && ((i + (1#64)) < src_len)) && ((mem.lsp_src (i + (1#64))) == (0x2f#64)))) = true) → ((((ch == (0x2f#64)) && ((i + (1#64)) < src_len)) && ((mem.lsp_src (i + (1#64))) == (0x2a#64))) = true) → ((depth == (1#64)) = true) → ((seg_col == col) = true) → ((seg_len == (2#64)) = true) → ((after_open == (i + (2#64))) = true) → ((after_open <= src_len) = true)

/-- [LOOP_INV_INIT] at 212:61: Loop invariant holds on entry: 'i <= src_len' -/
abbrev scan_semantic_tokens_ob_12_Prop : Prop :=
  ∀ (src_len : Word) (i : Word) (tok_count : Word) (prev_line : Word) (prev_col : Word) (ch : Word) (depth : Word) (seg_len : Word) (after_open : Word),
    ((ValidLspSrcLen src_len) = true) → ((tok_count == (0#64)) = true) → ((prev_line == (0#64)) = true) → ((prev_col == (0#64)) = true) → ((src_len <= LSP_SRC_CAP) = true) → ((!(ch == (10#64))) = true) → ((!(ch == (13#64))) = true) → ((!((ch == (0x20#64)) || (ch == (9#64)))) = true) → ((depth == (1#64)) = true) → ((seg_len == (2#64)) = true) → ((after_open <= src_len) = true) → ((i == after_open) = true) → ((i <= src_len) = true)

/-- [LOOP_INV_INIT] at 212:81: Loop invariant holds on entry: 'src_len <= LSP_SRC_CAP' -/
abbrev scan_semantic_tokens_ob_13_Prop : Prop :=
  ∀ (src_len : Word) (i : Word) (tok_count : Word) (prev_line : Word) (prev_col : Word) (ch : Word) (depth : Word) (seg_len : Word) (after_open : Word),
    ((ValidLspSrcLen src_len) = true) → ((tok_count == (0#64)) = true) → ((prev_line == (0#64)) = true) → ((prev_col == (0#64)) = true) → ((src_len <= LSP_SRC_CAP) = true) → ((!(ch == (10#64))) = true) → ((!(ch == (13#64))) = true) → ((!((ch == (0x20#64)) || (ch == (9#64)))) = true) → ((depth == (1#64)) = true) → ((seg_len == (2#64)) = true) → ((after_open <= src_len) = true) → ((i == after_open) = true) → ((src_len <= LSP_SRC_CAP) = true)

/-- [UB_BOUNDS] at 213:33: Index in bounds 'i < 65536' for 'lsp_src' -/
abbrev scan_semantic_tokens_ob_14_Prop : Prop :=
  ∀ (src_len : Word) (i : Word) (ch : Word) (depth : Word) (after_open : Word),
    ((ValidLspSrcLen src_len) = true) → ((src_len <= LSP_SRC_CAP) = true) → ((!(ch == (10#64))) = true) → ((!(ch == (13#64))) = true) → ((!((ch == (0x20#64)) || (ch == (9#64)))) = true) → ((after_open <= src_len) = true) → ((i <= src_len) = true) → ((src_len <= LSP_SRC_CAP) = true) → (((i < src_len) && ((0#64) < depth)) = true) → ((i < (0x10000#64)) = true)

/-- [UB_BOUNDS] at 225:72: Index in bounds 'i + 1 < 65536' for 'lsp_src' -/
abbrev scan_semantic_tokens_ob_15_Prop : Prop :=
  ∀ (mem : MemState) (src_len : Word) (i : Word) (ch : Word) (depth : Word) (after_open : Word) (bc : Word),
    ((ValidLspSrcLen src_len) = true) → ((src_len <= LSP_SRC_CAP) = true) → ((!(ch == (10#64))) = true) → ((!(ch == (13#64))) = true) → ((!((ch == (0x20#64)) || (ch == (9#64)))) = true) → ((after_open <= src_len) = true) → ((i <= src_len) = true) → ((src_len <= LSP_SRC_CAP) = true) → (((i < src_len) && ((0#64) < depth)) = true) → ((bc == (mem.lsp_src i)) = true) → ((!(bc == (10#64))) = true) → ((!(bc == (13#64))) = true) → (((bc == (0x2f#64)) && ((i + (1#64)) < src_len)) = true) → (((i + (1#64)) < (0x10000#64)) = true)

/-- [INTERNAL_MUST] at 228:21: Assertion 'must(next_open <= src_len)' -/
abbrev scan_semantic_tokens_ob_16_Prop : Prop :=
  ∀ (mem : MemState) (src_len : Word) (i : Word) (ch : Word) (after_open : Word) (bc : Word) (next_open : Word),
    ((ValidLspSrcLen src_len) = true) → ((src_len <= LSP_SRC_CAP) = true) → ((!(ch == (10#64))) = true) → ((!(ch == (13#64))) = true) → ((!((ch == (0x20#64)) || (ch == (9#64)))) = true) → ((after_open <= src_len) = true) → ((i <= src_len) = true) → ((src_len <= LSP_SRC_CAP) = true) → ((bc == (mem.lsp_src i)) = true) → ((!(bc == (10#64))) = true) → ((!(bc == (13#64))) = true) → ((((bc == (0x2f#64)) && ((i + (1#64)) < src_len)) && ((mem.lsp_src (i + (1#64))) == (0x2a#64))) = true) → ((next_open == (i + (2#64))) = true) → ((next_open <= src_len) = true)

/-- [UB_BOUNDS] at 232:72: Index in bounds 'i + 1 < 65536' for 'lsp_src' -/
abbrev scan_semantic_tokens_ob_17_Prop : Prop :=
  ∀ (mem : MemState) (src_len : Word) (i : Word) (ch : Word) (depth : Word) (after_open : Word) (bc : Word),
    ((ValidLspSrcLen src_len) = true) → ((src_len <= LSP_SRC_CAP) = true) → ((!(ch == (10#64))) = true) → ((!(ch == (13#64))) = true) → ((!((ch == (0x20#64)) || (ch == (9#64)))) = true) → ((after_open <= src_len) = true) → ((i <= src_len) = true) → ((src_len <= LSP_SRC_CAP) = true) → (((i < src_len) && ((0#64) < depth)) = true) → ((bc == (mem.lsp_src i)) = true) → ((!(bc == (10#64))) = true) → ((!(bc == (13#64))) = true) → ((!(((bc == (0x2f#64)) && ((i + (1#64)) < src_len)) && ((mem.lsp_src (i + (1#64))) == (0x2a#64)))) = true) → (((bc == (0x2a#64)) && ((i + (1#64)) < src_len)) = true) → (((i + (1#64)) < (0x10000#64)) = true)

/-- [INTERNAL_MUST] at 235:21: Assertion 'must(next_close <= src_len)' -/
abbrev scan_semantic_tokens_ob_18_Prop : Prop :=
  ∀ (mem : MemState) (src_len : Word) (i : Word) (ch : Word) (after_open : Word) (bc : Word) (next_close : Word),
    ((ValidLspSrcLen src_len) = true) → ((src_len <= LSP_SRC_CAP) = true) → ((!(ch == (10#64))) = true) → ((!(ch == (13#64))) = true) → ((!((ch == (0x20#64)) || (ch == (9#64)))) = true) → ((after_open <= src_len) = true) → ((i <= src_len) = true) → ((src_len <= LSP_SRC_CAP) = true) → ((bc == (mem.lsp_src i)) = true) → ((!(bc == (10#64))) = true) → ((!(bc == (13#64))) = true) → ((!(((bc == (0x2f#64)) && ((i + (1#64)) < src_len)) && ((mem.lsp_src (i + (1#64))) == (0x2a#64)))) = true) → ((((bc == (0x2a#64)) && ((i + (1#64)) < src_len)) && ((mem.lsp_src (i + (1#64))) == (0x2f#64))) = true) → ((next_close == (i + (2#64))) = true) → ((next_close <= src_len) = true)

/-- [UB_BOUNDS] at 252:62: Index in bounds 'i + 1 < 65536' for 'lsp_src' -/
abbrev scan_semantic_tokens_ob_19_Prop : Prop :=
  ∀ (mem : MemState) (src_len : Word) (i : Word) (col : Word) (tok_count : Word) (prev_line : Word) (prev_col : Word) (ch : Word) (start_col : Word) (start_i : Word),
    ((ValidLspSrcLen src_len) = true) → ((tok_count == (0#64)) = true) → ((prev_line == (0#64)) = true) → ((prev_col == (0#64)) = true) → ((i <= src_len) = true) → ((src_len <= LSP_SRC_CAP) = true) → ((i < src_len) = true) → ((i < LSP_SRC_CAP) = true) → ((ch == (mem.lsp_src i)) = true) → ((!(ch == (10#64))) = true) → ((!(ch == (13#64))) = true) → ((!((ch == (0x20#64)) || (ch == (9#64)))) = true) → ((!(((ch == (0x2f#64)) && ((i + (1#64)) < src_len)) && ((mem.lsp_src (i + (1#64))) == (0x2f#64)))) = true) → ((!(((ch == (0x2f#64)) && ((i + (1#64)) < src_len)) && ((mem.lsp_src (i + (1#64))) == (0x2a#64)))) = true) → ((is_digit ch) = true) → ((start_col == col) = true) → ((start_i == i) = true) → (((ch == (0x30#64)) && ((i + (1#64)) < src_len)) = true) → (((i + (1#64)) < (0x10000#64)) = true)

/-- [UB_BOUNDS] at 252:89: Index in bounds 'i + 1 < 65536' for 'lsp_src' -/
abbrev scan_semantic_tokens_ob_20_Prop : Prop :=
  ∀ (mem : MemState) (src_len : Word) (i : Word) (col : Word) (tok_count : Word) (prev_line : Word) (prev_col : Word) (ch : Word) (start_col : Word) (start_i : Word),
    ((ValidLspSrcLen src_len) = true) → ((tok_count == (0#64)) = true) → ((prev_line == (0#64)) = true) → ((prev_col == (0#64)) = true) → ((i <= src_len) = true) → ((src_len <= LSP_SRC_CAP) = true) → ((i < src_len) = true) → ((i < LSP_SRC_CAP) = true) → ((ch == (mem.lsp_src i)) = true) → ((!(ch == (10#64))) = true) → ((!(ch == (13#64))) = true) → ((!((ch == (0x20#64)) || (ch == (9#64)))) = true) → ((!(((ch == (0x2f#64)) && ((i + (1#64)) < src_len)) && ((mem.lsp_src (i + (1#64))) == (0x2f#64)))) = true) → ((!(((ch == (0x2f#64)) && ((i + (1#64)) < src_len)) && ((mem.lsp_src (i + (1#64))) == (0x2a#64)))) = true) → ((is_digit ch) = true) → ((start_col == col) = true) → ((start_i == i) = true) → (((ch == (0x30#64)) && ((i + (1#64)) < src_len)) = true) → ((!((mem.lsp_src (i + (1#64))) == (0x78#64))) = true) → (((i + (1#64)) < (0x10000#64)) = true)

/-- [INTERNAL_MUST] at 254:17: Assertion 'must(hex_i <= src_len)' -/
abbrev scan_semantic_tokens_ob_21_Prop : Prop :=
  ∀ (mem : MemState) (src_len : Word) (i : Word) (col : Word) (tok_count : Word) (prev_line : Word) (prev_col : Word) (ch : Word) (start_col : Word) (start_i : Word) (hex_i : Word),
    ((ValidLspSrcLen src_len) = true) → ((tok_count == (0#64)) = true) → ((prev_line == (0#64)) = true) → ((prev_col == (0#64)) = true) → ((i <= src_len) = true) → ((src_len <= LSP_SRC_CAP) = true) → ((i < src_len) = true) → ((i < LSP_SRC_CAP) = true) → ((ch == (mem.lsp_src i)) = true) → ((!(ch == (10#64))) = true) → ((!(ch == (13#64))) = true) → ((!((ch == (0x20#64)) || (ch == (9#64)))) = true) → ((!(((ch == (0x2f#64)) && ((i + (1#64)) < src_len)) && ((mem.lsp_src (i + (1#64))) == (0x2f#64)))) = true) → ((!(((ch == (0x2f#64)) && ((i + (1#64)) < src_len)) && ((mem.lsp_src (i + (1#64))) == (0x2a#64)))) = true) → ((is_digit ch) = true) → ((start_col == col) = true) → ((start_i == i) = true) → ((((ch == (0x30#64)) && ((i + (1#64)) < src_len)) && (((mem.lsp_src (i + (1#64))) == (0x78#64)) || ((mem.lsp_src (i + (1#64))) == (0x58#64)))) = true) → ((hex_i == (i + (2#64))) = true) → ((hex_i <= src_len) = true)

/-- [UB_BOUNDS] at 257:68: Index in bounds 'i < 65536' for 'lsp_src' -/
abbrev scan_semantic_tokens_ob_22_Prop : Prop :=
  ∀ (src_len : Word) (i : Word) (tok_count : Word) (prev_line : Word) (prev_col : Word) (ch : Word) (hex_i : Word),
    ((ValidLspSrcLen src_len) = true) → ((tok_count == (0#64)) = true) → ((prev_line == (0#64)) = true) → ((prev_col == (0#64)) = true) → ((src_len <= LSP_SRC_CAP) = true) → ((!(ch == (10#64))) = true) → ((!(ch == (13#64))) = true) → ((!((ch == (0x20#64)) || (ch == (9#64)))) = true) → ((is_digit ch) = true) → ((hex_i <= src_len) = true) → ((i == hex_i) = true) → ((i < src_len) = true) → ((i < (0x10000#64)) = true)

/-- [LOOP_INV_INIT] at 257:86: Loop invariant holds on entry: 'i <= src_len' -/
abbrev scan_semantic_tokens_ob_23_Prop : Prop :=
  ∀ (src_len : Word) (i : Word) (tok_count : Word) (prev_line : Word) (prev_col : Word) (ch : Word) (hex_i : Word),
    ((ValidLspSrcLen src_len) = true) → ((tok_count == (0#64)) = true) → ((prev_line == (0#64)) = true) → ((prev_col == (0#64)) = true) → ((src_len <= LSP_SRC_CAP) = true) → ((!(ch == (10#64))) = true) → ((!(ch == (13#64))) = true) → ((!((ch == (0x20#64)) || (ch == (9#64)))) = true) → ((is_digit ch) = true) → ((hex_i <= src_len) = true) → ((i == hex_i) = true) → ((i <= src_len) = true)

/-- [LOOP_INV_INIT] at 257:106: Loop invariant holds on entry: 'src_len <= LSP_SRC_CAP' -/
abbrev scan_semantic_tokens_ob_24_Prop : Prop :=
  ∀ (src_len : Word) (i : Word) (tok_count : Word) (prev_line : Word) (prev_col : Word) (ch : Word) (hex_i : Word),
    ((ValidLspSrcLen src_len) = true) → ((tok_count == (0#64)) = true) → ((prev_line == (0#64)) = true) → ((prev_col == (0#64)) = true) → ((src_len <= LSP_SRC_CAP) = true) → ((!(ch == (10#64))) = true) → ((!(ch == (13#64))) = true) → ((!((ch == (0x20#64)) || (ch == (9#64)))) = true) → ((is_digit ch) = true) → ((hex_i <= src_len) = true) → ((i == hex_i) = true) → ((src_len <= LSP_SRC_CAP) = true)

/-- [UB_BOUNDS] at 261:69: Index in bounds 'i + 1 < 65536' for 'lsp_src' -/
abbrev scan_semantic_tokens_ob_25_Prop : Prop :=
  ∀ (mem : MemState) (src_len : Word) (i : Word) (col : Word) (tok_count : Word) (prev_line : Word) (prev_col : Word) (ch : Word) (start_col : Word) (start_i : Word),
    ((ValidLspSrcLen src_len) = true) → ((tok_count == (0#64)) = true) → ((prev_line == (0#64)) = true) → ((prev_col == (0#64)) = true) → ((i <= src_len) = true) → ((src_len <= LSP_SRC_CAP) = true) → ((i < src_len) = true) → ((i < LSP_SRC_CAP) = true) → ((ch == (mem.lsp_src i)) = true) → ((!(ch == (10#64))) = true) → ((!(ch == (13#64))) = true) → ((!((ch == (0x20#64)) || (ch == (9#64)))) = true) → ((!(((ch == (0x2f#64)) && ((i + (1#64)) < src_len)) && ((mem.lsp_src (i + (1#64))) == (0x2f#64)))) = true) → ((!(((ch == (0x2f#64)) && ((i + (1#64)) < src_len)) && ((mem.lsp_src (i + (1#64))) == (0x2a#64)))) = true) → ((is_digit ch) = true) → ((start_col == col) = true) → ((start_i == i) = true) → ((!(((ch == (0x30#64)) && ((i + (1#64)) < src_len)) && (((mem.lsp_src (i + (1#64))) == (0x78#64)) || ((mem.lsp_src (i + (1#64))) == (0x58#64))))) = true) → (((ch == (0x30#64)) && ((i + (1#64)) < src_len)) = true) → (((i + (1#64)) < (0x10000#64)) = true)

/-- [UB_BOUNDS] at 261:95: Index in bounds 'i + 1 < 65536' for 'lsp_src' -/
abbrev scan_semantic_tokens_ob_26_Prop : Prop :=
  ∀ (mem : MemState) (src_len : Word) (i : Word) (col : Word) (tok_count : Word) (prev_line : Word) (prev_col : Word) (ch : Word) (start_col : Word) (start_i : Word),
    ((ValidLspSrcLen src_len) = true) → ((tok_count == (0#64)) = true) → ((prev_line == (0#64)) = true) → ((prev_col == (0#64)) = true) → ((i <= src_len) = true) → ((src_len <= LSP_SRC_CAP) = true) → ((i < src_len) = true) → ((i < LSP_SRC_CAP) = true) → ((ch == (mem.lsp_src i)) = true) → ((!(ch == (10#64))) = true) → ((!(ch == (13#64))) = true) → ((!((ch == (0x20#64)) || (ch == (9#64)))) = true) → ((!(((ch == (0x2f#64)) && ((i + (1#64)) < src_len)) && ((mem.lsp_src (i + (1#64))) == (0x2f#64)))) = true) → ((!(((ch == (0x2f#64)) && ((i + (1#64)) < src_len)) && ((mem.lsp_src (i + (1#64))) == (0x2a#64)))) = true) → ((is_digit ch) = true) → ((start_col == col) = true) → ((start_i == i) = true) → ((!(((ch == (0x30#64)) && ((i + (1#64)) < src_len)) && (((mem.lsp_src (i + (1#64))) == (0x78#64)) || ((mem.lsp_src (i + (1#64))) == (0x58#64))))) = true) → (((ch == (0x30#64)) && ((i + (1#64)) < src_len)) = true) → ((!((mem.lsp_src (i + (1#64))) == (0x62#64))) = true) → (((i + (1#64)) < (0x10000#64)) = true)

/-- [INTERNAL_MUST] at 263:17: Assertion 'must(bin_i <= src_len)' -/
abbrev scan_semantic_tokens_ob_27_Prop : Prop :=
  ∀ (mem : MemState) (src_len : Word) (i : Word) (col : Word) (tok_count : Word) (prev_line : Word) (prev_col : Word) (ch : Word) (start_col : Word) (start_i : Word) (bin_i : Word),
    ((ValidLspSrcLen src_len) = true) → ((tok_count == (0#64)) = true) → ((prev_line == (0#64)) = true) → ((prev_col == (0#64)) = true) → ((i <= src_len) = true) → ((src_len <= LSP_SRC_CAP) = true) → ((i < src_len) = true) → ((i < LSP_SRC_CAP) = true) → ((ch == (mem.lsp_src i)) = true) → ((!(ch == (10#64))) = true) → ((!(ch == (13#64))) = true) → ((!((ch == (0x20#64)) || (ch == (9#64)))) = true) → ((!(((ch == (0x2f#64)) && ((i + (1#64)) < src_len)) && ((mem.lsp_src (i + (1#64))) == (0x2f#64)))) = true) → ((!(((ch == (0x2f#64)) && ((i + (1#64)) < src_len)) && ((mem.lsp_src (i + (1#64))) == (0x2a#64)))) = true) → ((is_digit ch) = true) → ((start_col == col) = true) → ((start_i == i) = true) → ((!(((ch == (0x30#64)) && ((i + (1#64)) < src_len)) && (((mem.lsp_src (i + (1#64))) == (0x78#64)) || ((mem.lsp_src (i + (1#64))) == (0x58#64))))) = true) → ((((ch == (0x30#64)) && ((i + (1#64)) < src_len)) && (((mem.lsp_src (i + (1#64))) == (0x62#64)) || ((mem.lsp_src (i + (1#64))) == (0x42#64)))) = true) → ((bin_i == (i + (2#64))) = true) → ((bin_i <= src_len) = true)

/-- [UB_BOUNDS] at 266:68: Index in bounds 'i < 65536' for 'lsp_src' -/
abbrev scan_semantic_tokens_ob_28_Prop : Prop :=
  ∀ (src_len : Word) (i : Word) (tok_count : Word) (prev_line : Word) (prev_col : Word) (ch : Word) (bin_i : Word),
    ((ValidLspSrcLen src_len) = true) → ((tok_count == (0#64)) = true) → ((prev_line == (0#64)) = true) → ((prev_col == (0#64)) = true) → ((src_len <= LSP_SRC_CAP) = true) → ((!(ch == (10#64))) = true) → ((!(ch == (13#64))) = true) → ((!((ch == (0x20#64)) || (ch == (9#64)))) = true) → ((is_digit ch) = true) → ((bin_i <= src_len) = true) → ((i == bin_i) = true) → ((i < src_len) = true) → ((i < (0x10000#64)) = true)

/-- [LOOP_INV_INIT] at 266:86: Loop invariant holds on entry: 'i <= src_len' -/
abbrev scan_semantic_tokens_ob_29_Prop : Prop :=
  ∀ (src_len : Word) (i : Word) (tok_count : Word) (prev_line : Word) (prev_col : Word) (ch : Word) (bin_i : Word),
    ((ValidLspSrcLen src_len) = true) → ((tok_count == (0#64)) = true) → ((prev_line == (0#64)) = true) → ((prev_col == (0#64)) = true) → ((src_len <= LSP_SRC_CAP) = true) → ((!(ch == (10#64))) = true) → ((!(ch == (13#64))) = true) → ((!((ch == (0x20#64)) || (ch == (9#64)))) = true) → ((is_digit ch) = true) → ((bin_i <= src_len) = true) → ((i == bin_i) = true) → ((i <= src_len) = true)

/-- [LOOP_INV_INIT] at 266:106: Loop invariant holds on entry: 'src_len <= LSP_SRC_CAP' -/
abbrev scan_semantic_tokens_ob_30_Prop : Prop :=
  ∀ (src_len : Word) (i : Word) (tok_count : Word) (prev_line : Word) (prev_col : Word) (ch : Word) (bin_i : Word),
    ((ValidLspSrcLen src_len) = true) → ((tok_count == (0#64)) = true) → ((prev_line == (0#64)) = true) → ((prev_col == (0#64)) = true) → ((src_len <= LSP_SRC_CAP) = true) → ((!(ch == (10#64))) = true) → ((!(ch == (13#64))) = true) → ((!((ch == (0x20#64)) || (ch == (9#64)))) = true) → ((is_digit ch) = true) → ((bin_i <= src_len) = true) → ((i == bin_i) = true) → ((src_len <= LSP_SRC_CAP) = true)

/-- [UB_BOUNDS] at 271:57: Index in bounds 'i < 65536' for 'lsp_src' -/
abbrev scan_semantic_tokens_ob_31_Prop : Prop :=
  ∀ (mem : MemState) (src_len : Word) (i : Word) (col : Word) (tok_count : Word) (prev_line : Word) (prev_col : Word) (ch : Word) (start_col : Word) (start_i : Word),
    ((ValidLspSrcLen src_len) = true) → ((tok_count == (0#64)) = true) → ((prev_line == (0#64)) = true) → ((prev_col == (0#64)) = true) → ((i <= src_len) = true) → ((src_len <= LSP_SRC_CAP) = true) → ((i < src_len) = true) → ((i < LSP_SRC_CAP) = true) → ((ch == (mem.lsp_src i)) = true) → ((!(ch == (10#64))) = true) → ((!(ch == (13#64))) = true) → ((!((ch == (0x20#64)) || (ch == (9#64)))) = true) → ((!(((ch == (0x2f#64)) && ((i + (1#64)) < src_len)) && ((mem.lsp_src (i + (1#64))) == (0x2f#64)))) = true) → ((!(((ch == (0x2f#64)) && ((i + (1#64)) < src_len)) && ((mem.lsp_src (i + (1#64))) == (0x2a#64)))) = true) → ((is_digit ch) = true) → ((start_col == col) = true) → ((start_i == i) = true) → ((!(((ch == (0x30#64)) && ((i + (1#64)) < src_len)) && (((mem.lsp_src (i + (1#64))) == (0x78#64)) || ((mem.lsp_src (i + (1#64))) == (0x58#64))))) = true) → ((!(((ch == (0x30#64)) && ((i + (1#64)) < src_len)) && (((mem.lsp_src (i + (1#64))) == (0x62#64)) || ((mem.lsp_src (i + (1#64))) == (0x42#64))))) = true) → ((i < src_len) = true) → ((i < (0x10000#64)) = true)

/-- [UB_BOUNDS] at 271:73: Index in bounds 'i < 65536' for 'lsp_src' -/
abbrev scan_semantic_tokens_ob_32_Prop : Prop :=
  ∀ (mem : MemState) (src_len : Word) (i : Word) (col : Word) (tok_count : Word) (prev_line : Word) (prev_col : Word) (ch : Word) (start_col : Word) (start_i : Word),
    ((ValidLspSrcLen src_len) = true) → ((tok_count == (0#64)) = true) → ((prev_line == (0#64)) = true) → ((prev_col == (0#64)) = true) → ((i <= src_len) = true) → ((src_len <= LSP_SRC_CAP) = true) → ((i < src_len) = true) → ((i < LSP_SRC_CAP) = true) → ((ch == (mem.lsp_src i)) = true) → ((!(ch == (10#64))) = true) → ((!(ch == (13#64))) = true) → ((!((ch == (0x20#64)) || (ch == (9#64)))) = true) → ((!(((ch == (0x2f#64)) && ((i + (1#64)) < src_len)) && ((mem.lsp_src (i + (1#64))) == (0x2f#64)))) = true) → ((!(((ch == (0x2f#64)) && ((i + (1#64)) < src_len)) && ((mem.lsp_src (i + (1#64))) == (0x2a#64)))) = true) → ((is_digit ch) = true) → ((start_col == col) = true) → ((start_i == i) = true) → ((!(((ch == (0x30#64)) && ((i + (1#64)) < src_len)) && (((mem.lsp_src (i + (1#64))) == (0x78#64)) || ((mem.lsp_src (i + (1#64))) == (0x58#64))))) = true) → ((!(((ch == (0x30#64)) && ((i + (1#64)) < src_len)) && (((mem.lsp_src (i + (1#64))) == (0x62#64)) || ((mem.lsp_src (i + (1#64))) == (0x42#64))))) = true) → ((i < src_len) = true) → ((!(is_digit (mem.lsp_src i))) = true) → ((i < (0x10000#64)) = true)

/-- [LOOP_INV_INIT] at 271:98: Loop invariant holds on entry: 'i <= src_len' -/
abbrev scan_semantic_tokens_ob_33_Prop : Prop :=
  ∀ (mem : MemState) (src_len : Word) (i : Word) (col : Word) (tok_count : Word) (prev_line : Word) (prev_col : Word) (ch : Word) (start_col : Word) (start_i : Word),
    ((ValidLspSrcLen src_len) = true) → ((tok_count == (0#64)) = true) → ((prev_line == (0#64)) = true) → ((prev_col == (0#64)) = true) → ((i <= src_len) = true) → ((src_len <= LSP_SRC_CAP) = true) → ((i < src_len) = true) → ((i < LSP_SRC_CAP) = true) → ((ch == (mem.lsp_src i)) = true) → ((!(ch == (10#64))) = true) → ((!(ch == (13#64))) = true) → ((!((ch == (0x20#64)) || (ch == (9#64)))) = true) → ((!(((ch == (0x2f#64)) && ((i + (1#64)) < src_len)) && ((mem.lsp_src (i + (1#64))) == (0x2f#64)))) = true) → ((!(((ch == (0x2f#64)) && ((i + (1#64)) < src_len)) && ((mem.lsp_src (i + (1#64))) == (0x2a#64)))) = true) → ((is_digit ch) = true) → ((start_col == col) = true) → ((start_i == i) = true) → ((!(((ch == (0x30#64)) && ((i + (1#64)) < src_len)) && (((mem.lsp_src (i + (1#64))) == (0x78#64)) || ((mem.lsp_src (i + (1#64))) == (0x58#64))))) = true) → ((!(((ch == (0x30#64)) && ((i + (1#64)) < src_len)) && (((mem.lsp_src (i + (1#64))) == (0x62#64)) || ((mem.lsp_src (i + (1#64))) == (0x42#64))))) = true) → ((i <= src_len) = true)

/-- [LOOP_INV_INIT] at 271:118: Loop invariant holds on entry: 'src_len <= LSP_SRC_CAP' -/
abbrev scan_semantic_tokens_ob_34_Prop : Prop :=
  ∀ (mem : MemState) (src_len : Word) (i : Word) (col : Word) (tok_count : Word) (prev_line : Word) (prev_col : Word) (ch : Word) (start_col : Word) (start_i : Word),
    ((ValidLspSrcLen src_len) = true) → ((tok_count == (0#64)) = true) → ((prev_line == (0#64)) = true) → ((prev_col == (0#64)) = true) → ((i <= src_len) = true) → ((src_len <= LSP_SRC_CAP) = true) → ((i < src_len) = true) → ((i < LSP_SRC_CAP) = true) → ((ch == (mem.lsp_src i)) = true) → ((!(ch == (10#64))) = true) → ((!(ch == (13#64))) = true) → ((!((ch == (0x20#64)) || (ch == (9#64)))) = true) → ((!(((ch == (0x2f#64)) && ((i + (1#64)) < src_len)) && ((mem.lsp_src (i + (1#64))) == (0x2f#64)))) = true) → ((!(((ch == (0x2f#64)) && ((i + (1#64)) < src_len)) && ((mem.lsp_src (i + (1#64))) == (0x2a#64)))) = true) → ((is_digit ch) = true) → ((start_col == col) = true) → ((start_i == i) = true) → ((!(((ch == (0x30#64)) && ((i + (1#64)) < src_len)) && (((mem.lsp_src (i + (1#64))) == (0x78#64)) || ((mem.lsp_src (i + (1#64))) == (0x58#64))))) = true) → ((!(((ch == (0x30#64)) && ((i + (1#64)) < src_len)) && (((mem.lsp_src (i + (1#64))) == (0x62#64)) || ((mem.lsp_src (i + (1#64))) == (0x42#64))))) = true) → ((src_len <= LSP_SRC_CAP) = true)

/-- [UB_BOUNDS] at 289:66: Index in bounds 'i < 65536' for 'lsp_src' -/
abbrev scan_semantic_tokens_ob_35_Prop : Prop :=
  ∀ (mem : MemState) (src_len : Word) (i : Word) (col : Word) (tok_count : Word) (prev_line : Word) (prev_col : Word) (ch : Word) (start_col : Word) (packed : Word) (char_len : Word) (starts_upper : Bool) (has_lower : Bool) (last_ch : Word),
    ((ValidLspSrcLen src_len) = true) → ((tok_count == (0#64)) = true) → ((prev_line == (0#64)) = true) → ((prev_col == (0#64)) = true) → ((i <= src_len) = true) → ((src_len <= LSP_SRC_CAP) = true) → ((i < src_len) = true) → ((i < LSP_SRC_CAP) = true) → ((ch == (mem.lsp_src i)) = true) → ((!(ch == (10#64))) = true) → ((!(ch == (13#64))) = true) → ((!((ch == (0x20#64)) || (ch == (9#64)))) = true) → ((!(((ch == (0x2f#64)) && ((i + (1#64)) < src_len)) && ((mem.lsp_src (i + (1#64))) == (0x2f#64)))) = true) → ((!(((ch == (0x2f#64)) && ((i + (1#64)) < src_len)) && ((mem.lsp_src (i + (1#64))) == (0x2a#64)))) = true) → ((!(is_digit ch)) = true) → ((is_alpha_or_underscore ch) = true) → ((start_col == col) = true) → ((packed == (0#64)) = true) → ((char_len == (0#64)) = true) → ((starts_upper == (is_upper ch)) = true) → ((has_lower == false) = true) → ((last_ch == ch) = true) → ((i < src_len) = true) → ((i < (0x10000#64)) = true)

/-- [LOOP_INV_INIT] at 289:84: Loop invariant holds on entry: 'i <= src_len' -/
abbrev scan_semantic_tokens_ob_36_Prop : Prop :=
  ∀ (mem : MemState) (src_len : Word) (i : Word) (col : Word) (tok_count : Word) (prev_line : Word) (prev_col : Word) (ch : Word) (start_col : Word) (packed : Word) (char_len : Word) (starts_upper : Bool) (has_lower : Bool) (last_ch : Word),
    ((ValidLspSrcLen src_len) = true) → ((tok_count == (0#64)) = true) → ((prev_line == (0#64)) = true) → ((prev_col == (0#64)) = true) → ((i <= src_len) = true) → ((src_len <= LSP_SRC_CAP) = true) → ((i < src_len) = true) → ((i < LSP_SRC_CAP) = true) → ((ch == (mem.lsp_src i)) = true) → ((!(ch == (10#64))) = true) → ((!(ch == (13#64))) = true) → ((!((ch == (0x20#64)) || (ch == (9#64)))) = true) → ((!(((ch == (0x2f#64)) && ((i + (1#64)) < src_len)) && ((mem.lsp_src (i + (1#64))) == (0x2f#64)))) = true) → ((!(((ch == (0x2f#64)) && ((i + (1#64)) < src_len)) && ((mem.lsp_src (i + (1#64))) == (0x2a#64)))) = true) → ((!(is_digit ch)) = true) → ((is_alpha_or_underscore ch) = true) → ((start_col == col) = true) → ((packed == (0#64)) = true) → ((char_len == (0#64)) = true) → ((starts_upper == (is_upper ch)) = true) → ((has_lower == false) = true) → ((last_ch == ch) = true) → ((i <= src_len) = true)

/-- [LOOP_INV_INIT] at 289:104: Loop invariant holds on entry: 'src_len <= LSP_SRC_CAP' -/
abbrev scan_semantic_tokens_ob_37_Prop : Prop :=
  ∀ (mem : MemState) (src_len : Word) (i : Word) (col : Word) (tok_count : Word) (prev_line : Word) (prev_col : Word) (ch : Word) (start_col : Word) (packed : Word) (char_len : Word) (starts_upper : Bool) (has_lower : Bool) (last_ch : Word),
    ((ValidLspSrcLen src_len) = true) → ((tok_count == (0#64)) = true) → ((prev_line == (0#64)) = true) → ((prev_col == (0#64)) = true) → ((i <= src_len) = true) → ((src_len <= LSP_SRC_CAP) = true) → ((i < src_len) = true) → ((i < LSP_SRC_CAP) = true) → ((ch == (mem.lsp_src i)) = true) → ((!(ch == (10#64))) = true) → ((!(ch == (13#64))) = true) → ((!((ch == (0x20#64)) || (ch == (9#64)))) = true) → ((!(((ch == (0x2f#64)) && ((i + (1#64)) < src_len)) && ((mem.lsp_src (i + (1#64))) == (0x2f#64)))) = true) → ((!(((ch == (0x2f#64)) && ((i + (1#64)) < src_len)) && ((mem.lsp_src (i + (1#64))) == (0x2a#64)))) = true) → ((!(is_digit ch)) = true) → ((is_alpha_or_underscore ch) = true) → ((start_col == col) = true) → ((packed == (0#64)) = true) → ((char_len == (0#64)) = true) → ((starts_upper == (is_upper ch)) = true) → ((has_lower == false) = true) → ((last_ch == ch) = true) → ((src_len <= LSP_SRC_CAP) = true)

/-- [UB_BOUNDS] at 290:33: Index in bounds 'i < 65536' for 'lsp_src' -/
abbrev scan_semantic_tokens_ob_38_Prop : Prop :=
  ∀ (mem : MemState) (src_len : Word) (i : Word) (tok_count : Word) (prev_line : Word) (prev_col : Word) (ch : Word) (starts_upper : Bool),
    ((ValidLspSrcLen src_len) = true) → ((tok_count == (0#64)) = true) → ((prev_line == (0#64)) = true) → ((prev_col == (0#64)) = true) → ((src_len <= LSP_SRC_CAP) = true) → ((!(ch == (10#64))) = true) → ((!(ch == (13#64))) = true) → ((!((ch == (0x20#64)) || (ch == (9#64)))) = true) → ((!(is_digit ch)) = true) → ((is_alpha_or_underscore ch) = true) → ((starts_upper == (is_upper ch)) = true) → ((i <= src_len) = true) → ((src_len <= LSP_SRC_CAP) = true) → (((i < src_len) && (is_alnum_or_underscore (mem.lsp_src i))) = true) → ((i < (0x10000#64)) = true)

/-- [UB_SHIFT] at 295:38: Shift amount < 64 in 'packed << 8' -/
abbrev scan_semantic_tokens_ob_39_Prop : Prop :=
  ∀ (mem : MemState) (src_len : Word) (i : Word) (tok_count : Word) (prev_line : Word) (prev_col : Word) (ch : Word) (char_len : Word) (starts_upper : Bool) (has_lower : Bool) (ic : Word),
    ((ValidLspSrcLen src_len) = true) → ((tok_count == (0#64)) = true) → ((prev_line == (0#64)) = true) → ((prev_col == (0#64)) = true) → ((src_len <= LSP_SRC_CAP) = true) → ((!(ch == (10#64))) = true) → ((!(ch == (13#64))) = true) → ((!((ch == (0x20#64)) || (ch == (9#64)))) = true) → ((!(is_digit ch)) = true) → ((is_alpha_or_underscore ch) = true) → ((starts_upper == (is_upper ch)) = true) → ((i <= src_len) = true) → ((src_len <= LSP_SRC_CAP) = true) → (((i < src_len) && (is_alnum_or_underscore (mem.lsp_src i))) = true) → ((ic == (mem.lsp_src i)) = true) → ((((is_lower ic) && (has_lower == true)) || (!(is_lower ic))) = true) → ((char_len < (8#64)) = true) → (((8#64) < (0x40#64)) = true)

/-- [UB_BOUNDS] at 342:52: Index in bounds 'i < 65536' for 'lsp_src' -/
abbrev scan_semantic_tokens_ob_40_Prop : Prop :=
  ∀ (mem : MemState) (src_len : Word) (i : Word) (tok_count : Word) (prev_line : Word) (prev_col : Word) (expect_decl_name : Word) (ch : Word) (packed : Word) (char_len : Word) (starts_upper : Bool) (has_lower : Bool) (last_ch : Word) (tok_type : Word) (tok_mods : Word) (next_decl : Word),
    ((ValidLspSrcLen src_len) = true) → ((tok_count == (0#64)) = true) → ((prev_line == (0#64)) = true) → ((prev_col == (0#64)) = true) → ((src_len <= LSP_SRC_CAP) = true) → ((!(ch == (10#64))) = true) → ((!(ch == (13#64))) = true) → ((!((ch == (0x20#64)) || (ch == (9#64)))) = true) → ((!(is_digit ch)) = true) → ((is_alpha_or_underscore ch) = true) → ((starts_upper == (is_upper ch)) = true) → ((i <= src_len) = true) → ((src_len <= LSP_SRC_CAP) = true) → ((!((i < src_len) && (is_alnum_or_underscore (mem.lsp_src i)))) = true) → ((tok_type == ST_VARIABLE) = true) → ((next_decl == (0#64)) = true) → ((!((((packed == PACK_MUST) || (packed == PACK_WHERE)) || (packed == PACK_PRED)) || (((char_len == (9#64)) && (packed == PACK_INVARIAN_PREFIX)) && (last_ch == (0x74#64))))) = true) → ((!((packed == PACK_EXT) || (packed == PACK_MEM))) = true) → ((!(((((((packed == PACK_FN) || (packed == PACK_LET)) || (packed == PACK_CONST)) || (packed == PACK_IF)) || (packed == PACK_ELSE)) || (packed == PACK_WHILE)) || (packed == PACK_RETURN))) = true) → ((!((((packed == PACK_U64) || (packed == PACK_BOOL)) || (packed == PACK_WORD)) || (packed == PACK_TYPE))) = true) → ((!((packed == PACK_TRUE) || (packed == PACK_FALSE))) = true) → ((((expect_decl_name == (1#64)) && (tok_mods == MOD_DECLARATION)) || ((tok_mods == MOD_NONE) && (!(expect_decl_name == (1#64))))) = true) → ((!(starts_upper && has_lower)) = true) → ((!(starts_upper && (!has_lower))) = true) → ((i < src_len) = true) → ((i < (0x10000#64)) = true)

/-- [UB_BOUNDS] at 354:46: Index in bounds 'i + 1 < 65536' for 'lsp_src' -/
abbrev scan_semantic_tokens_ob_41_Prop : Prop :=
  ∀ (mem : MemState) (src_len : Word) (i : Word) (tok_count : Word) (prev_line : Word) (prev_col : Word) (expect_decl_name : Word) (ch : Word),
    ((ValidLspSrcLen src_len) = true) → ((tok_count == (0#64)) = true) → ((prev_line == (0#64)) = true) → ((prev_col == (0#64)) = true) → ((i <= src_len) = true) → ((src_len <= LSP_SRC_CAP) = true) → ((i < src_len) = true) → ((i < LSP_SRC_CAP) = true) → ((ch == (mem.lsp_src i)) = true) → ((!(ch == (10#64))) = true) → ((!(ch == (13#64))) = true) → ((!((ch == (0x20#64)) || (ch == (9#64)))) = true) → ((!(((ch == (0x2f#64)) && ((i + (1#64)) < src_len)) && ((mem.lsp_src (i + (1#64))) == (0x2f#64)))) = true) → ((!(((ch == (0x2f#64)) && ((i + (1#64)) < src_len)) && ((mem.lsp_src (i + (1#64))) == (0x2a#64)))) = true) → ((!(is_digit ch)) = true) → ((!(is_alpha_or_underscore ch)) = true) → ((expect_decl_name == (0#64)) = true) → (((i + (1#64)) < src_len) = true) → (((i + (1#64)) < (0x10000#64)) = true)

/-- Complete module proof gate: every obligation must be inhabited without `sorry`. -/
structure ProofSuite : Prop where
  read_lsp_data_ob_0_holds : read_lsp_data_ob_0_Prop
  emit_lsp_token_ob_0_holds : emit_lsp_token_ob_0_Prop
  emit_lsp_token_ob_1_holds : emit_lsp_token_ob_1_Prop
  emit_lsp_token_ob_2_holds : emit_lsp_token_ob_2_Prop
  emit_lsp_token_ob_3_holds : emit_lsp_token_ob_3_Prop
  emit_lsp_token_ob_4_holds : emit_lsp_token_ob_4_Prop
  emit_lsp_token_ob_5_holds : emit_lsp_token_ob_5_Prop
  scan_semantic_tokens_ob_0_holds : scan_semantic_tokens_ob_0_Prop
  scan_semantic_tokens_ob_1_holds : scan_semantic_tokens_ob_1_Prop
  scan_semantic_tokens_ob_2_holds : scan_semantic_tokens_ob_2_Prop
  scan_semantic_tokens_ob_3_holds : scan_semantic_tokens_ob_3_Prop
  scan_semantic_tokens_ob_4_holds : scan_semantic_tokens_ob_4_Prop
  scan_semantic_tokens_ob_5_holds : scan_semantic_tokens_ob_5_Prop
  scan_semantic_tokens_ob_6_holds : scan_semantic_tokens_ob_6_Prop
  scan_semantic_tokens_ob_7_holds : scan_semantic_tokens_ob_7_Prop
  scan_semantic_tokens_ob_8_holds : scan_semantic_tokens_ob_8_Prop
  scan_semantic_tokens_ob_9_holds : scan_semantic_tokens_ob_9_Prop
  scan_semantic_tokens_ob_10_holds : scan_semantic_tokens_ob_10_Prop
  scan_semantic_tokens_ob_11_holds : scan_semantic_tokens_ob_11_Prop
  scan_semantic_tokens_ob_12_holds : scan_semantic_tokens_ob_12_Prop
  scan_semantic_tokens_ob_13_holds : scan_semantic_tokens_ob_13_Prop
  scan_semantic_tokens_ob_14_holds : scan_semantic_tokens_ob_14_Prop
  scan_semantic_tokens_ob_15_holds : scan_semantic_tokens_ob_15_Prop
  scan_semantic_tokens_ob_16_holds : scan_semantic_tokens_ob_16_Prop
  scan_semantic_tokens_ob_17_holds : scan_semantic_tokens_ob_17_Prop
  scan_semantic_tokens_ob_18_holds : scan_semantic_tokens_ob_18_Prop
  scan_semantic_tokens_ob_19_holds : scan_semantic_tokens_ob_19_Prop
  scan_semantic_tokens_ob_20_holds : scan_semantic_tokens_ob_20_Prop
  scan_semantic_tokens_ob_21_holds : scan_semantic_tokens_ob_21_Prop
  scan_semantic_tokens_ob_22_holds : scan_semantic_tokens_ob_22_Prop
  scan_semantic_tokens_ob_23_holds : scan_semantic_tokens_ob_23_Prop
  scan_semantic_tokens_ob_24_holds : scan_semantic_tokens_ob_24_Prop
  scan_semantic_tokens_ob_25_holds : scan_semantic_tokens_ob_25_Prop
  scan_semantic_tokens_ob_26_holds : scan_semantic_tokens_ob_26_Prop
  scan_semantic_tokens_ob_27_holds : scan_semantic_tokens_ob_27_Prop
  scan_semantic_tokens_ob_28_holds : scan_semantic_tokens_ob_28_Prop
  scan_semantic_tokens_ob_29_holds : scan_semantic_tokens_ob_29_Prop
  scan_semantic_tokens_ob_30_holds : scan_semantic_tokens_ob_30_Prop
  scan_semantic_tokens_ob_31_holds : scan_semantic_tokens_ob_31_Prop
  scan_semantic_tokens_ob_32_holds : scan_semantic_tokens_ob_32_Prop
  scan_semantic_tokens_ob_33_holds : scan_semantic_tokens_ob_33_Prop
  scan_semantic_tokens_ob_34_holds : scan_semantic_tokens_ob_34_Prop
  scan_semantic_tokens_ob_35_holds : scan_semantic_tokens_ob_35_Prop
  scan_semantic_tokens_ob_36_holds : scan_semantic_tokens_ob_36_Prop
  scan_semantic_tokens_ob_37_holds : scan_semantic_tokens_ob_37_Prop
  scan_semantic_tokens_ob_38_holds : scan_semantic_tokens_ob_38_Prop
  scan_semantic_tokens_ob_39_holds : scan_semantic_tokens_ob_39_Prop
  scan_semantic_tokens_ob_40_holds : scan_semantic_tokens_ob_40_Prop
  scan_semantic_tokens_ob_41_holds : scan_semantic_tokens_ob_41_Prop

end LspTokens
