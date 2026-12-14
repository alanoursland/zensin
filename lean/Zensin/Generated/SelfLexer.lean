/- Auto-generated Lean 4 formal model and proof obligations for `SelfLexer`.
   Every `must(...)`, contract boundary, and UB-safety check in `.zs` becomes
   an explicit Lean 4 theorem obligation below. -/

namespace SelfLexer

abbrev Word := BitVec 64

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

/- Contiguous memory state record -/
structure MemState where
  src_buf : Word → Word
  tok_kinds : Word → Word
  tok_vals : Word → Word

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

/- =========================================================================
   Extracted Proof Obligations (`must`, Preconditions, Postconditions, UB-Free)
   ========================================================================= -/

/-- [INTERNAL_MUST] at 171:9: Assertion 'must(idx < TOK_CAP)' -/
abbrev emit_token_ob_0_Prop : Prop :=
  ∀ (idx : Word) (h0 : ((idx < (TOK_CAP - (1#64))) = true)),
    ((idx < TOK_CAP) = true)

/-- [UB_BOUNDS] at 172:18: Index in bounds 'idx < 256' for 'tok_kinds' -/
abbrev emit_token_ob_1_Prop : Prop :=
  ∀ (idx : Word) (h0 : ((idx < (TOK_CAP - (1#64))) = true)) (h1 : ((idx < TOK_CAP) = true)),
    ((idx < (0x100#64)) = true)

/-- [UB_BOUNDS] at 173:17: Index in bounds 'idx < 256' for 'tok_vals' -/
abbrev emit_token_ob_2_Prop : Prop :=
  ∀ (idx : Word) (h0 : ((idx < (TOK_CAP - (1#64))) = true)) (h1 : ((idx < TOK_CAP) = true)),
    ((idx < (0x100#64)) = true)

/-- [UB_BOUNDS] at 184:39: Index in bounds 'prev_idx < 256' for 'tok_kinds' -/
abbrev maybe_emit_newline_ob_0_Prop : Prop :=
  ∀ (paren_depth : Word) (count : Word) (prev_idx : Word) (h0 : ((paren_depth == (0#64)) = true)) (h1 : (((0#64) < count) = true)) (h2 : ((prev_idx == (count - (1#64))) = true)) (h3 : ((prev_idx < TOK_CAP) = true)),
    ((prev_idx < (0x100#64)) = true)

/-- [UB_BOUNDS] at 195:21: Index in bounds 'idx < 256' for 'tok_kinds' -/
abbrev read_tok_kind_ob_0_Prop : Prop :=
  ∀ (idx : Word) (h0 : ((ValidTokIdx idx) = true)),
    ((idx < (0x100#64)) = true)

/-- [UB_BOUNDS] at 199:20: Index in bounds 'idx < 256' for 'tok_vals' -/
abbrev read_tok_val_ob_0_Prop : Prop :=
  ∀ (idx : Word) (h0 : ((ValidTokIdx idx) = true)),
    ((idx < (0x100#64)) = true)

/-- [LOOP_INV_INIT] at 207:36: Loop invariant holds on entry: 'i <= src_len' -/
abbrev tokenize_buffer_ob_0_Prop : Prop :=
  ∀ (src_len : Word) (i : Word) (count : Word) (paren_depth : Word) (h0 : ((ValidSrcLen src_len) = true)) (h1 : ((i == (0#64)) = true)) (h2 : ((count == (0#64)) = true)) (h3 : ((paren_depth == (0#64)) = true)),
    ((i <= src_len) = true)

/-- [LOOP_INV_INIT] at 207:56: Loop invariant holds on entry: 'src_len <= SRC_CAP' -/
abbrev tokenize_buffer_ob_1_Prop : Prop :=
  ∀ (src_len : Word) (i : Word) (count : Word) (paren_depth : Word) (h0 : ((ValidSrcLen src_len) = true)) (h1 : ((i == (0#64)) = true)) (h2 : ((count == (0#64)) = true)) (h3 : ((paren_depth == (0#64)) = true)),
    ((src_len <= SRC_CAP) = true)

/-- [INTERNAL_MUST] at 208:9: Assertion 'must(i < SRC_CAP)' -/
abbrev tokenize_buffer_ob_2_Prop : Prop :=
  ∀ (src_len : Word) (i : Word) (count : Word) (h0 : ((ValidSrcLen src_len) = true)) (h1 : ((count == (0#64)) = true)) (h2 : ((i <= src_len) = true)) (h3 : ((src_len <= SRC_CAP) = true)) (h4 : ((i < src_len) = true)),
    ((i < SRC_CAP) = true)

/-- [UB_BOUNDS] at 209:25: Index in bounds 'i < 256' for 'src_buf' -/
abbrev tokenize_buffer_ob_3_Prop : Prop :=
  ∀ (src_len : Word) (i : Word) (count : Word) (h0 : ((ValidSrcLen src_len) = true)) (h1 : ((count == (0#64)) = true)) (h2 : ((i <= src_len) = true)) (h3 : ((src_len <= SRC_CAP) = true)) (h4 : ((i < src_len) = true)) (h5 : ((i < SRC_CAP) = true)),
    ((i < (0x100#64)) = true)

/-- [UB_BOUNDS] at 218:64: Index in bounds 'i + 1 < 256' for 'src_buf' -/
abbrev tokenize_buffer_ob_4_Prop : Prop :=
  ∀ (mem : MemState) (src_len : Word) (i : Word) (count : Word) (ch : Word) (h0 : ((ValidSrcLen src_len) = true)) (h1 : ((count == (0#64)) = true)) (h2 : ((i <= src_len) = true)) (h3 : ((src_len <= SRC_CAP) = true)) (h4 : ((i < src_len) = true)) (h5 : ((i < SRC_CAP) = true)) (h6 : ((ch == (mem.src_buf i)) = true)) (h7 : ((!(ch == (10#64))) = true)) (h8 : ((!(((ch == (13#64)) || (ch == (0x20#64))) || (ch == (9#64)))) = true)) (h9 : (((ch == (0x2f#64)) && ((i + (1#64)) < src_len)) = true)),
    (((i + (1#64)) < (0x100#64)) = true)

/-- [INTERNAL_MUST] at 221:13: Assertion 'must(after_slashes <= src_len)' -/
abbrev tokenize_buffer_ob_5_Prop : Prop :=
  ∀ (mem : MemState) (src_len : Word) (i : Word) (count : Word) (ch : Word) (after_slashes : Word) (h0 : ((ValidSrcLen src_len) = true)) (h1 : ((count == (0#64)) = true)) (h2 : ((i <= src_len) = true)) (h3 : ((src_len <= SRC_CAP) = true)) (h4 : ((i < src_len) = true)) (h5 : ((i < SRC_CAP) = true)) (h6 : ((ch == (mem.src_buf i)) = true)) (h7 : ((!(ch == (10#64))) = true)) (h8 : ((!(((ch == (13#64)) || (ch == (0x20#64))) || (ch == (9#64)))) = true)) (h9 : ((((ch == (0x2f#64)) && ((i + (1#64)) < src_len)) && ((mem.src_buf (i + (1#64))) == (0x2f#64))) = true)) (h10 : ((after_slashes == (i + (2#64))) = true)),
    ((after_slashes <= src_len) = true)

/-- [UB_BOUNDS] at 223:44: Index in bounds 'i < 256' for 'src_buf' -/
abbrev tokenize_buffer_ob_6_Prop : Prop :=
  ∀ (src_len : Word) (i : Word) (count : Word) (ch : Word) (after_slashes : Word) (h0 : ((ValidSrcLen src_len) = true)) (h1 : ((count == (0#64)) = true)) (h2 : ((src_len <= SRC_CAP) = true)) (h3 : ((!(ch == (10#64))) = true)) (h4 : ((!(((ch == (13#64)) || (ch == (0x20#64))) || (ch == (9#64)))) = true)) (h5 : ((after_slashes <= src_len) = true)) (h6 : ((i == after_slashes) = true)) (h7 : ((i < src_len) = true)),
    ((i < (0x100#64)) = true)

/-- [LOOP_INV_INIT] at 223:68: Loop invariant holds on entry: 'i <= src_len' -/
abbrev tokenize_buffer_ob_7_Prop : Prop :=
  ∀ (src_len : Word) (i : Word) (count : Word) (ch : Word) (after_slashes : Word) (h0 : ((ValidSrcLen src_len) = true)) (h1 : ((count == (0#64)) = true)) (h2 : ((src_len <= SRC_CAP) = true)) (h3 : ((!(ch == (10#64))) = true)) (h4 : ((!(((ch == (13#64)) || (ch == (0x20#64))) || (ch == (9#64)))) = true)) (h5 : ((after_slashes <= src_len) = true)) (h6 : ((i == after_slashes) = true)),
    ((i <= src_len) = true)

/-- [LOOP_INV_INIT] at 223:88: Loop invariant holds on entry: 'src_len <= SRC_CAP' -/
abbrev tokenize_buffer_ob_8_Prop : Prop :=
  ∀ (src_len : Word) (i : Word) (count : Word) (ch : Word) (after_slashes : Word) (h0 : ((ValidSrcLen src_len) = true)) (h1 : ((count == (0#64)) = true)) (h2 : ((src_len <= SRC_CAP) = true)) (h3 : ((!(ch == (10#64))) = true)) (h4 : ((!(((ch == (13#64)) || (ch == (0x20#64))) || (ch == (9#64)))) = true)) (h5 : ((after_slashes <= src_len) = true)) (h6 : ((i == after_slashes) = true)),
    ((src_len <= SRC_CAP) = true)

/-- [UB_BOUNDS] at 229:62: Index in bounds 'i + 1 < 256' for 'src_buf' -/
abbrev tokenize_buffer_ob_9_Prop : Prop :=
  ∀ (mem : MemState) (src_len : Word) (i : Word) (count : Word) (ch : Word) (val : Word) (h0 : ((ValidSrcLen src_len) = true)) (h1 : ((count == (0#64)) = true)) (h2 : ((i <= src_len) = true)) (h3 : ((src_len <= SRC_CAP) = true)) (h4 : ((i < src_len) = true)) (h5 : ((i < SRC_CAP) = true)) (h6 : ((ch == (mem.src_buf i)) = true)) (h7 : ((!(ch == (10#64))) = true)) (h8 : ((!(((ch == (13#64)) || (ch == (0x20#64))) || (ch == (9#64)))) = true)) (h9 : ((!(((ch == (0x2f#64)) && ((i + (1#64)) < src_len)) && ((mem.src_buf (i + (1#64))) == (0x2f#64)))) = true)) (h10 : ((is_digit ch) = true)) (h11 : ((val == (0#64)) = true)) (h12 : (((ch == (0x30#64)) && ((i + (1#64)) < src_len)) = true)),
    (((i + (1#64)) < (0x100#64)) = true)

/-- [UB_BOUNDS] at 229:89: Index in bounds 'i + 1 < 256' for 'src_buf' -/
abbrev tokenize_buffer_ob_10_Prop : Prop :=
  ∀ (mem : MemState) (src_len : Word) (i : Word) (count : Word) (ch : Word) (val : Word) (h0 : ((ValidSrcLen src_len) = true)) (h1 : ((count == (0#64)) = true)) (h2 : ((i <= src_len) = true)) (h3 : ((src_len <= SRC_CAP) = true)) (h4 : ((i < src_len) = true)) (h5 : ((i < SRC_CAP) = true)) (h6 : ((ch == (mem.src_buf i)) = true)) (h7 : ((!(ch == (10#64))) = true)) (h8 : ((!(((ch == (13#64)) || (ch == (0x20#64))) || (ch == (9#64)))) = true)) (h9 : ((!(((ch == (0x2f#64)) && ((i + (1#64)) < src_len)) && ((mem.src_buf (i + (1#64))) == (0x2f#64)))) = true)) (h10 : ((is_digit ch) = true)) (h11 : ((val == (0#64)) = true)) (h12 : (((ch == (0x30#64)) && ((i + (1#64)) < src_len)) = true)) (h13 : ((!((mem.src_buf (i + (1#64))) == (0x78#64))) = true)),
    (((i + (1#64)) < (0x100#64)) = true)

/-- [INTERNAL_MUST] at 231:17: Assertion 'must(hex_start <= src_len)' -/
abbrev tokenize_buffer_ob_11_Prop : Prop :=
  ∀ (mem : MemState) (src_len : Word) (i : Word) (count : Word) (ch : Word) (val : Word) (hex_start : Word) (h0 : ((ValidSrcLen src_len) = true)) (h1 : ((count == (0#64)) = true)) (h2 : ((i <= src_len) = true)) (h3 : ((src_len <= SRC_CAP) = true)) (h4 : ((i < src_len) = true)) (h5 : ((i < SRC_CAP) = true)) (h6 : ((ch == (mem.src_buf i)) = true)) (h7 : ((!(ch == (10#64))) = true)) (h8 : ((!(((ch == (13#64)) || (ch == (0x20#64))) || (ch == (9#64)))) = true)) (h9 : ((!(((ch == (0x2f#64)) && ((i + (1#64)) < src_len)) && ((mem.src_buf (i + (1#64))) == (0x2f#64)))) = true)) (h10 : ((is_digit ch) = true)) (h11 : ((val == (0#64)) = true)) (h12 : ((((ch == (0x30#64)) && ((i + (1#64)) < src_len)) && (((mem.src_buf (i + (1#64))) == (0x78#64)) || ((mem.src_buf (i + (1#64))) == (0x58#64)))) = true)) (h13 : ((hex_start == (i + (2#64))) = true)),
    ((hex_start <= src_len) = true)

/-- [UB_BOUNDS] at 233:68: Index in bounds 'i < 256' for 'src_buf' -/
abbrev tokenize_buffer_ob_12_Prop : Prop :=
  ∀ (src_len : Word) (i : Word) (count : Word) (ch : Word) (val : Word) (hex_start : Word) (h0 : ((ValidSrcLen src_len) = true)) (h1 : ((count == (0#64)) = true)) (h2 : ((src_len <= SRC_CAP) = true)) (h3 : ((!(ch == (10#64))) = true)) (h4 : ((!(((ch == (13#64)) || (ch == (0x20#64))) || (ch == (9#64)))) = true)) (h5 : ((is_digit ch) = true)) (h6 : ((val == (0#64)) = true)) (h7 : ((hex_start <= src_len) = true)) (h8 : ((i == hex_start) = true)) (h9 : ((i < src_len) = true)),
    ((i < (0x100#64)) = true)

/-- [LOOP_INV_INIT] at 233:86: Loop invariant holds on entry: 'i <= src_len' -/
abbrev tokenize_buffer_ob_13_Prop : Prop :=
  ∀ (src_len : Word) (i : Word) (count : Word) (ch : Word) (val : Word) (hex_start : Word) (h0 : ((ValidSrcLen src_len) = true)) (h1 : ((count == (0#64)) = true)) (h2 : ((src_len <= SRC_CAP) = true)) (h3 : ((!(ch == (10#64))) = true)) (h4 : ((!(((ch == (13#64)) || (ch == (0x20#64))) || (ch == (9#64)))) = true)) (h5 : ((is_digit ch) = true)) (h6 : ((val == (0#64)) = true)) (h7 : ((hex_start <= src_len) = true)) (h8 : ((i == hex_start) = true)),
    ((i <= src_len) = true)

/-- [LOOP_INV_INIT] at 233:106: Loop invariant holds on entry: 'src_len <= SRC_CAP' -/
abbrev tokenize_buffer_ob_14_Prop : Prop :=
  ∀ (src_len : Word) (i : Word) (count : Word) (ch : Word) (val : Word) (hex_start : Word) (h0 : ((ValidSrcLen src_len) = true)) (h1 : ((count == (0#64)) = true)) (h2 : ((src_len <= SRC_CAP) = true)) (h3 : ((!(ch == (10#64))) = true)) (h4 : ((!(((ch == (13#64)) || (ch == (0x20#64))) || (ch == (9#64)))) = true)) (h5 : ((is_digit ch) = true)) (h6 : ((val == (0#64)) = true)) (h7 : ((hex_start <= src_len) = true)) (h8 : ((i == hex_start) = true)),
    ((src_len <= SRC_CAP) = true)

/-- [UB_BOUNDS] at 234:37: Index in bounds 'i < 256' for 'src_buf' -/
abbrev tokenize_buffer_ob_15_Prop : Prop :=
  ∀ (mem : MemState) (src_len : Word) (i : Word) (count : Word) (ch : Word) (hex_start : Word) (h0 : ((ValidSrcLen src_len) = true)) (h1 : ((count == (0#64)) = true)) (h2 : ((src_len <= SRC_CAP) = true)) (h3 : ((!(ch == (10#64))) = true)) (h4 : ((!(((ch == (13#64)) || (ch == (0x20#64))) || (ch == (9#64)))) = true)) (h5 : ((is_digit ch) = true)) (h6 : ((hex_start <= src_len) = true)) (h7 : ((i <= src_len) = true)) (h8 : ((src_len <= SRC_CAP) = true)) (h9 : (((i < src_len) && (is_hex_or_underscore (mem.src_buf i))) = true)),
    ((i < (0x100#64)) = true)

/-- [UB_SHIFT] at 236:36: Shift amount < 64 in 'val << 4' -/
abbrev tokenize_buffer_ob_16_Prop : Prop :=
  ∀ (mem : MemState) (src_len : Word) (i : Word) (count : Word) (ch : Word) (hex_start : Word) (hc : Word) (h0 : ((ValidSrcLen src_len) = true)) (h1 : ((count == (0#64)) = true)) (h2 : ((src_len <= SRC_CAP) = true)) (h3 : ((!(ch == (10#64))) = true)) (h4 : ((!(((ch == (13#64)) || (ch == (0x20#64))) || (ch == (9#64)))) = true)) (h5 : ((is_digit ch) = true)) (h6 : ((hex_start <= src_len) = true)) (h7 : ((i <= src_len) = true)) (h8 : ((src_len <= SRC_CAP) = true)) (h9 : (((i < src_len) && (is_hex_or_underscore (mem.src_buf i))) = true)) (h10 : ((hc == (mem.src_buf i)) = true)) (h11 : ((hc != (0x5f#64)) = true)),
    (((4#64) < (0x40#64)) = true)

/-- [UB_BOUNDS] at 241:57: Index in bounds 'i < 256' for 'src_buf' -/
abbrev tokenize_buffer_ob_17_Prop : Prop :=
  ∀ (mem : MemState) (src_len : Word) (i : Word) (count : Word) (ch : Word) (val : Word) (h0 : ((ValidSrcLen src_len) = true)) (h1 : ((count == (0#64)) = true)) (h2 : ((i <= src_len) = true)) (h3 : ((src_len <= SRC_CAP) = true)) (h4 : ((i < src_len) = true)) (h5 : ((i < SRC_CAP) = true)) (h6 : ((ch == (mem.src_buf i)) = true)) (h7 : ((!(ch == (10#64))) = true)) (h8 : ((!(((ch == (13#64)) || (ch == (0x20#64))) || (ch == (9#64)))) = true)) (h9 : ((!(((ch == (0x2f#64)) && ((i + (1#64)) < src_len)) && ((mem.src_buf (i + (1#64))) == (0x2f#64)))) = true)) (h10 : ((is_digit ch) = true)) (h11 : ((val == (0#64)) = true)) (h12 : ((!(((ch == (0x30#64)) && ((i + (1#64)) < src_len)) && (((mem.src_buf (i + (1#64))) == (0x78#64)) || ((mem.src_buf (i + (1#64))) == (0x58#64))))) = true)) (h13 : ((i < src_len) = true)),
    ((i < (0x100#64)) = true)

/-- [UB_BOUNDS] at 241:73: Index in bounds 'i < 256' for 'src_buf' -/
abbrev tokenize_buffer_ob_18_Prop : Prop :=
  ∀ (mem : MemState) (src_len : Word) (i : Word) (count : Word) (ch : Word) (val : Word) (h0 : ((ValidSrcLen src_len) = true)) (h1 : ((count == (0#64)) = true)) (h2 : ((i <= src_len) = true)) (h3 : ((src_len <= SRC_CAP) = true)) (h4 : ((i < src_len) = true)) (h5 : ((i < SRC_CAP) = true)) (h6 : ((ch == (mem.src_buf i)) = true)) (h7 : ((!(ch == (10#64))) = true)) (h8 : ((!(((ch == (13#64)) || (ch == (0x20#64))) || (ch == (9#64)))) = true)) (h9 : ((!(((ch == (0x2f#64)) && ((i + (1#64)) < src_len)) && ((mem.src_buf (i + (1#64))) == (0x2f#64)))) = true)) (h10 : ((is_digit ch) = true)) (h11 : ((val == (0#64)) = true)) (h12 : ((!(((ch == (0x30#64)) && ((i + (1#64)) < src_len)) && (((mem.src_buf (i + (1#64))) == (0x78#64)) || ((mem.src_buf (i + (1#64))) == (0x58#64))))) = true)) (h13 : ((i < src_len) = true)) (h14 : ((!(is_digit (mem.src_buf i))) = true)),
    ((i < (0x100#64)) = true)

/-- [LOOP_INV_INIT] at 241:98: Loop invariant holds on entry: 'i <= src_len' -/
abbrev tokenize_buffer_ob_19_Prop : Prop :=
  ∀ (mem : MemState) (src_len : Word) (i : Word) (count : Word) (ch : Word) (val : Word) (h0 : ((ValidSrcLen src_len) = true)) (h1 : ((count == (0#64)) = true)) (h2 : ((i <= src_len) = true)) (h3 : ((src_len <= SRC_CAP) = true)) (h4 : ((i < src_len) = true)) (h5 : ((i < SRC_CAP) = true)) (h6 : ((ch == (mem.src_buf i)) = true)) (h7 : ((!(ch == (10#64))) = true)) (h8 : ((!(((ch == (13#64)) || (ch == (0x20#64))) || (ch == (9#64)))) = true)) (h9 : ((!(((ch == (0x2f#64)) && ((i + (1#64)) < src_len)) && ((mem.src_buf (i + (1#64))) == (0x2f#64)))) = true)) (h10 : ((is_digit ch) = true)) (h11 : ((val == (0#64)) = true)) (h12 : ((!(((ch == (0x30#64)) && ((i + (1#64)) < src_len)) && (((mem.src_buf (i + (1#64))) == (0x78#64)) || ((mem.src_buf (i + (1#64))) == (0x58#64))))) = true)),
    ((i <= src_len) = true)

/-- [LOOP_INV_INIT] at 241:118: Loop invariant holds on entry: 'src_len <= SRC_CAP' -/
abbrev tokenize_buffer_ob_20_Prop : Prop :=
  ∀ (mem : MemState) (src_len : Word) (i : Word) (count : Word) (ch : Word) (val : Word) (h0 : ((ValidSrcLen src_len) = true)) (h1 : ((count == (0#64)) = true)) (h2 : ((i <= src_len) = true)) (h3 : ((src_len <= SRC_CAP) = true)) (h4 : ((i < src_len) = true)) (h5 : ((i < SRC_CAP) = true)) (h6 : ((ch == (mem.src_buf i)) = true)) (h7 : ((!(ch == (10#64))) = true)) (h8 : ((!(((ch == (13#64)) || (ch == (0x20#64))) || (ch == (9#64)))) = true)) (h9 : ((!(((ch == (0x2f#64)) && ((i + (1#64)) < src_len)) && ((mem.src_buf (i + (1#64))) == (0x2f#64)))) = true)) (h10 : ((is_digit ch) = true)) (h11 : ((val == (0#64)) = true)) (h12 : ((!(((ch == (0x30#64)) && ((i + (1#64)) < src_len)) && (((mem.src_buf (i + (1#64))) == (0x78#64)) || ((mem.src_buf (i + (1#64))) == (0x58#64))))) = true)),
    ((src_len <= SRC_CAP) = true)

/-- [UB_BOUNDS] at 242:37: Index in bounds 'i < 256' for 'src_buf' -/
abbrev tokenize_buffer_ob_21_Prop : Prop :=
  ∀ (mem : MemState) (src_len : Word) (i : Word) (count : Word) (ch : Word) (h0 : ((ValidSrcLen src_len) = true)) (h1 : ((count == (0#64)) = true)) (h2 : ((src_len <= SRC_CAP) = true)) (h3 : ((!(ch == (10#64))) = true)) (h4 : ((!(((ch == (13#64)) || (ch == (0x20#64))) || (ch == (9#64)))) = true)) (h5 : ((is_digit ch) = true)) (h6 : ((i <= src_len) = true)) (h7 : ((src_len <= SRC_CAP) = true)) (h8 : (((i < src_len) && ((is_digit (mem.src_buf i)) || ((mem.src_buf i) == (0x5f#64)))) = true)),
    ((i < (0x100#64)) = true)

/-- [UB_BOUNDS] at 254:66: Index in bounds 'i < 256' for 'src_buf' -/
abbrev tokenize_buffer_ob_22_Prop : Prop :=
  ∀ (mem : MemState) (src_len : Word) (i : Word) (count : Word) (ch : Word) (packed : Word) (char_len : Word) (h0 : ((ValidSrcLen src_len) = true)) (h1 : ((count == (0#64)) = true)) (h2 : ((i <= src_len) = true)) (h3 : ((src_len <= SRC_CAP) = true)) (h4 : ((i < src_len) = true)) (h5 : ((i < SRC_CAP) = true)) (h6 : ((ch == (mem.src_buf i)) = true)) (h7 : ((!(ch == (10#64))) = true)) (h8 : ((!(((ch == (13#64)) || (ch == (0x20#64))) || (ch == (9#64)))) = true)) (h9 : ((!(((ch == (0x2f#64)) && ((i + (1#64)) < src_len)) && ((mem.src_buf (i + (1#64))) == (0x2f#64)))) = true)) (h10 : ((!(is_digit ch)) = true)) (h11 : ((is_alpha_or_underscore ch) = true)) (h12 : ((packed == (0#64)) = true)) (h13 : ((char_len == (0#64)) = true)) (h14 : ((i < src_len) = true)),
    ((i < (0x100#64)) = true)

/-- [LOOP_INV_INIT] at 254:84: Loop invariant holds on entry: 'i <= src_len' -/
abbrev tokenize_buffer_ob_23_Prop : Prop :=
  ∀ (mem : MemState) (src_len : Word) (i : Word) (count : Word) (ch : Word) (packed : Word) (char_len : Word) (h0 : ((ValidSrcLen src_len) = true)) (h1 : ((count == (0#64)) = true)) (h2 : ((i <= src_len) = true)) (h3 : ((src_len <= SRC_CAP) = true)) (h4 : ((i < src_len) = true)) (h5 : ((i < SRC_CAP) = true)) (h6 : ((ch == (mem.src_buf i)) = true)) (h7 : ((!(ch == (10#64))) = true)) (h8 : ((!(((ch == (13#64)) || (ch == (0x20#64))) || (ch == (9#64)))) = true)) (h9 : ((!(((ch == (0x2f#64)) && ((i + (1#64)) < src_len)) && ((mem.src_buf (i + (1#64))) == (0x2f#64)))) = true)) (h10 : ((!(is_digit ch)) = true)) (h11 : ((is_alpha_or_underscore ch) = true)) (h12 : ((packed == (0#64)) = true)) (h13 : ((char_len == (0#64)) = true)),
    ((i <= src_len) = true)

/-- [LOOP_INV_INIT] at 254:104: Loop invariant holds on entry: 'src_len <= SRC_CAP' -/
abbrev tokenize_buffer_ob_24_Prop : Prop :=
  ∀ (mem : MemState) (src_len : Word) (i : Word) (count : Word) (ch : Word) (packed : Word) (char_len : Word) (h0 : ((ValidSrcLen src_len) = true)) (h1 : ((count == (0#64)) = true)) (h2 : ((i <= src_len) = true)) (h3 : ((src_len <= SRC_CAP) = true)) (h4 : ((i < src_len) = true)) (h5 : ((i < SRC_CAP) = true)) (h6 : ((ch == (mem.src_buf i)) = true)) (h7 : ((!(ch == (10#64))) = true)) (h8 : ((!(((ch == (13#64)) || (ch == (0x20#64))) || (ch == (9#64)))) = true)) (h9 : ((!(((ch == (0x2f#64)) && ((i + (1#64)) < src_len)) && ((mem.src_buf (i + (1#64))) == (0x2f#64)))) = true)) (h10 : ((!(is_digit ch)) = true)) (h11 : ((is_alpha_or_underscore ch) = true)) (h12 : ((packed == (0#64)) = true)) (h13 : ((char_len == (0#64)) = true)),
    ((src_len <= SRC_CAP) = true)

/-- [UB_BOUNDS] at 255:33: Index in bounds 'i < 256' for 'src_buf' -/
abbrev tokenize_buffer_ob_25_Prop : Prop :=
  ∀ (mem : MemState) (src_len : Word) (i : Word) (count : Word) (ch : Word) (h0 : ((ValidSrcLen src_len) = true)) (h1 : ((count == (0#64)) = true)) (h2 : ((src_len <= SRC_CAP) = true)) (h3 : ((!(ch == (10#64))) = true)) (h4 : ((!(((ch == (13#64)) || (ch == (0x20#64))) || (ch == (9#64)))) = true)) (h5 : ((!(is_digit ch)) = true)) (h6 : ((is_alpha_or_underscore ch) = true)) (h7 : ((i <= src_len) = true)) (h8 : ((src_len <= SRC_CAP) = true)) (h9 : (((i < src_len) && (is_alnum_or_underscore (mem.src_buf i))) = true)),
    ((i < (0x100#64)) = true)

/-- [UB_SHIFT] at 257:38: Shift amount < 64 in 'packed << 8' -/
abbrev tokenize_buffer_ob_26_Prop : Prop :=
  ∀ (mem : MemState) (src_len : Word) (i : Word) (count : Word) (ch : Word) (char_len : Word) (ic : Word) (h0 : ((ValidSrcLen src_len) = true)) (h1 : ((count == (0#64)) = true)) (h2 : ((src_len <= SRC_CAP) = true)) (h3 : ((!(ch == (10#64))) = true)) (h4 : ((!(((ch == (13#64)) || (ch == (0x20#64))) || (ch == (9#64)))) = true)) (h5 : ((!(is_digit ch)) = true)) (h6 : ((is_alpha_or_underscore ch) = true)) (h7 : ((i <= src_len) = true)) (h8 : ((src_len <= SRC_CAP) = true)) (h9 : (((i < src_len) && (is_alnum_or_underscore (mem.src_buf i))) = true)) (h10 : ((ic == (mem.src_buf i)) = true)) (h11 : ((char_len < (8#64)) = true)),
    (((8#64) < (0x40#64)) = true)

/-- [UB_BOUNDS] at 270:57: Index in bounds 'i + 1 < 256' for 'src_buf' -/
abbrev tokenize_buffer_ob_27_Prop : Prop :=
  ∀ (mem : MemState) (src_len : Word) (i : Word) (count : Word) (ch : Word) (two_k : Word) (h0 : ((ValidSrcLen src_len) = true)) (h1 : ((count == (0#64)) = true)) (h2 : ((i <= src_len) = true)) (h3 : ((src_len <= SRC_CAP) = true)) (h4 : ((i < src_len) = true)) (h5 : ((i < SRC_CAP) = true)) (h6 : ((ch == (mem.src_buf i)) = true)) (h7 : ((!(ch == (10#64))) = true)) (h8 : ((!(((ch == (13#64)) || (ch == (0x20#64))) || (ch == (9#64)))) = true)) (h9 : ((!(((ch == (0x2f#64)) && ((i + (1#64)) < src_len)) && ((mem.src_buf (i + (1#64))) == (0x2f#64)))) = true)) (h10 : ((!(is_digit ch)) = true)) (h11 : ((!(is_alpha_or_underscore ch)) = true)) (h12 : ((two_k == (0#64)) = true)) (h13 : (((i + (1#64)) < src_len) = true)),
    (((i + (1#64)) < (0x100#64)) = true)

/-- [UB_BOUNDS] at 299:18: Index in bounds 'count < 256' for 'tok_kinds' -/
abbrev tokenize_buffer_ob_28_Prop : Prop :=
  ∀ (src_len : Word) (i : Word) (count : Word) (h0 : ((ValidSrcLen src_len) = true)) (h1 : ((count == (0#64)) = true)) (h2 : ((i <= src_len) = true)) (h3 : ((src_len <= SRC_CAP) = true)) (h4 : ((!(i < src_len)) = true)) (h5 : ((count < TOK_CAP) = true)),
    ((count < (0x100#64)) = true)

/-- [UB_BOUNDS] at 300:17: Index in bounds 'count < 256' for 'tok_vals' -/
abbrev tokenize_buffer_ob_29_Prop : Prop :=
  ∀ (src_len : Word) (i : Word) (count : Word) (h0 : ((ValidSrcLen src_len) = true)) (h1 : ((count == (0#64)) = true)) (h2 : ((i <= src_len) = true)) (h3 : ((src_len <= SRC_CAP) = true)) (h4 : ((!(i < src_len)) = true)) (h5 : ((count < TOK_CAP) = true)),
    ((count < (0x100#64)) = true)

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
