/- Companion Lean 4 Proof Suite for `SelfLexer`.
   Fill or refine tactic proofs below; `zsc audit` rejects `sorry` and unauthorized axioms. -/
import Zensin.Generated.SelfLexer

namespace SelfLexerProofs
open SelfLexer

/-- Discharges [INTERNAL_MUST] (171:9): Assertion 'must(idx < TOK_CAP)' -/
theorem emit_token_ob_0_proof : emit_token_ob_0_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_BOUNDS] (172:18): Index in bounds 'idx < 256' for 'tok_kinds' -/
theorem emit_token_ob_1_proof : emit_token_ob_1_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_BOUNDS] (173:17): Index in bounds 'idx < 256' for 'tok_vals' -/
theorem emit_token_ob_2_proof : emit_token_ob_2_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_BOUNDS] (184:39): Index in bounds 'prev_idx < 256' for 'tok_kinds' -/
theorem maybe_emit_newline_ob_0_proof : maybe_emit_newline_ob_0_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_BOUNDS] (195:21): Index in bounds 'idx < 256' for 'tok_kinds' -/
theorem read_tok_kind_ob_0_proof : read_tok_kind_ob_0_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_BOUNDS] (199:20): Index in bounds 'idx < 256' for 'tok_vals' -/
theorem read_tok_val_ob_0_proof : read_tok_val_ob_0_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [LOOP_INV_INIT] (207:36): Loop invariant holds on entry: 'i <= src_len' -/
theorem tokenize_buffer_ob_0_proof : tokenize_buffer_ob_0_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [LOOP_INV_INIT] (207:56): Loop invariant holds on entry: 'src_len <= SRC_CAP' -/
theorem tokenize_buffer_ob_1_proof : tokenize_buffer_ob_1_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [INTERNAL_MUST] (208:9): Assertion 'must(i < SRC_CAP)' -/
theorem tokenize_buffer_ob_2_proof : tokenize_buffer_ob_2_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_BOUNDS] (209:25): Index in bounds 'i < 256' for 'src_buf' -/
theorem tokenize_buffer_ob_3_proof : tokenize_buffer_ob_3_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_BOUNDS] (218:64): Index in bounds 'i + 1 < 256' for 'src_buf' -/
theorem tokenize_buffer_ob_4_proof : tokenize_buffer_ob_4_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [INTERNAL_MUST] (221:13): Assertion 'must(after_slashes <= src_len)' -/
theorem tokenize_buffer_ob_5_proof : tokenize_buffer_ob_5_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_BOUNDS] (223:44): Index in bounds 'i < 256' for 'src_buf' -/
theorem tokenize_buffer_ob_6_proof : tokenize_buffer_ob_6_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [LOOP_INV_INIT] (223:68): Loop invariant holds on entry: 'i <= src_len' -/
theorem tokenize_buffer_ob_7_proof : tokenize_buffer_ob_7_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [LOOP_INV_INIT] (223:88): Loop invariant holds on entry: 'src_len <= SRC_CAP' -/
theorem tokenize_buffer_ob_8_proof : tokenize_buffer_ob_8_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_BOUNDS] (229:62): Index in bounds 'i + 1 < 256' for 'src_buf' -/
theorem tokenize_buffer_ob_9_proof : tokenize_buffer_ob_9_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_BOUNDS] (229:89): Index in bounds 'i + 1 < 256' for 'src_buf' -/
theorem tokenize_buffer_ob_10_proof : tokenize_buffer_ob_10_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [INTERNAL_MUST] (231:17): Assertion 'must(hex_start <= src_len)' -/
theorem tokenize_buffer_ob_11_proof : tokenize_buffer_ob_11_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_BOUNDS] (233:68): Index in bounds 'i < 256' for 'src_buf' -/
theorem tokenize_buffer_ob_12_proof : tokenize_buffer_ob_12_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [LOOP_INV_INIT] (233:86): Loop invariant holds on entry: 'i <= src_len' -/
theorem tokenize_buffer_ob_13_proof : tokenize_buffer_ob_13_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [LOOP_INV_INIT] (233:106): Loop invariant holds on entry: 'src_len <= SRC_CAP' -/
theorem tokenize_buffer_ob_14_proof : tokenize_buffer_ob_14_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_BOUNDS] (234:37): Index in bounds 'i < 256' for 'src_buf' -/
theorem tokenize_buffer_ob_15_proof : tokenize_buffer_ob_15_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_SHIFT] (236:36): Shift amount < 64 in 'val << 4' -/
theorem tokenize_buffer_ob_16_proof : tokenize_buffer_ob_16_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_BOUNDS] (241:57): Index in bounds 'i < 256' for 'src_buf' -/
theorem tokenize_buffer_ob_17_proof : tokenize_buffer_ob_17_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_BOUNDS] (241:73): Index in bounds 'i < 256' for 'src_buf' -/
theorem tokenize_buffer_ob_18_proof : tokenize_buffer_ob_18_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [LOOP_INV_INIT] (241:98): Loop invariant holds on entry: 'i <= src_len' -/
theorem tokenize_buffer_ob_19_proof : tokenize_buffer_ob_19_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [LOOP_INV_INIT] (241:118): Loop invariant holds on entry: 'src_len <= SRC_CAP' -/
theorem tokenize_buffer_ob_20_proof : tokenize_buffer_ob_20_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_BOUNDS] (242:37): Index in bounds 'i < 256' for 'src_buf' -/
theorem tokenize_buffer_ob_21_proof : tokenize_buffer_ob_21_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_BOUNDS] (254:66): Index in bounds 'i < 256' for 'src_buf' -/
theorem tokenize_buffer_ob_22_proof : tokenize_buffer_ob_22_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [LOOP_INV_INIT] (254:84): Loop invariant holds on entry: 'i <= src_len' -/
theorem tokenize_buffer_ob_23_proof : tokenize_buffer_ob_23_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [LOOP_INV_INIT] (254:104): Loop invariant holds on entry: 'src_len <= SRC_CAP' -/
theorem tokenize_buffer_ob_24_proof : tokenize_buffer_ob_24_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_BOUNDS] (255:33): Index in bounds 'i < 256' for 'src_buf' -/
theorem tokenize_buffer_ob_25_proof : tokenize_buffer_ob_25_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_SHIFT] (257:38): Shift amount < 64 in 'packed << 8' -/
theorem tokenize_buffer_ob_26_proof : tokenize_buffer_ob_26_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_BOUNDS] (270:57): Index in bounds 'i + 1 < 256' for 'src_buf' -/
theorem tokenize_buffer_ob_27_proof : tokenize_buffer_ob_27_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_BOUNDS] (299:18): Index in bounds 'count < 256' for 'tok_kinds' -/
theorem tokenize_buffer_ob_28_proof : tokenize_buffer_ob_28_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_BOUNDS] (300:17): Index in bounds 'count < 256' for 'tok_vals' -/
theorem tokenize_buffer_ob_29_proof : tokenize_buffer_ob_29_Prop := by
  intros
  first | bv_decide | simp_all

theorem verified_module : SelfLexer.ProofSuite where
  emit_token_ob_0_holds := emit_token_ob_0_proof
  emit_token_ob_1_holds := emit_token_ob_1_proof
  emit_token_ob_2_holds := emit_token_ob_2_proof
  maybe_emit_newline_ob_0_holds := maybe_emit_newline_ob_0_proof
  read_tok_kind_ob_0_holds := read_tok_kind_ob_0_proof
  read_tok_val_ob_0_holds := read_tok_val_ob_0_proof
  tokenize_buffer_ob_0_holds := tokenize_buffer_ob_0_proof
  tokenize_buffer_ob_1_holds := tokenize_buffer_ob_1_proof
  tokenize_buffer_ob_2_holds := tokenize_buffer_ob_2_proof
  tokenize_buffer_ob_3_holds := tokenize_buffer_ob_3_proof
  tokenize_buffer_ob_4_holds := tokenize_buffer_ob_4_proof
  tokenize_buffer_ob_5_holds := tokenize_buffer_ob_5_proof
  tokenize_buffer_ob_6_holds := tokenize_buffer_ob_6_proof
  tokenize_buffer_ob_7_holds := tokenize_buffer_ob_7_proof
  tokenize_buffer_ob_8_holds := tokenize_buffer_ob_8_proof
  tokenize_buffer_ob_9_holds := tokenize_buffer_ob_9_proof
  tokenize_buffer_ob_10_holds := tokenize_buffer_ob_10_proof
  tokenize_buffer_ob_11_holds := tokenize_buffer_ob_11_proof
  tokenize_buffer_ob_12_holds := tokenize_buffer_ob_12_proof
  tokenize_buffer_ob_13_holds := tokenize_buffer_ob_13_proof
  tokenize_buffer_ob_14_holds := tokenize_buffer_ob_14_proof
  tokenize_buffer_ob_15_holds := tokenize_buffer_ob_15_proof
  tokenize_buffer_ob_16_holds := tokenize_buffer_ob_16_proof
  tokenize_buffer_ob_17_holds := tokenize_buffer_ob_17_proof
  tokenize_buffer_ob_18_holds := tokenize_buffer_ob_18_proof
  tokenize_buffer_ob_19_holds := tokenize_buffer_ob_19_proof
  tokenize_buffer_ob_20_holds := tokenize_buffer_ob_20_proof
  tokenize_buffer_ob_21_holds := tokenize_buffer_ob_21_proof
  tokenize_buffer_ob_22_holds := tokenize_buffer_ob_22_proof
  tokenize_buffer_ob_23_holds := tokenize_buffer_ob_23_proof
  tokenize_buffer_ob_24_holds := tokenize_buffer_ob_24_proof
  tokenize_buffer_ob_25_holds := tokenize_buffer_ob_25_proof
  tokenize_buffer_ob_26_holds := tokenize_buffer_ob_26_proof
  tokenize_buffer_ob_27_holds := tokenize_buffer_ob_27_proof
  tokenize_buffer_ob_28_holds := tokenize_buffer_ob_28_proof
  tokenize_buffer_ob_29_holds := tokenize_buffer_ob_29_proof

end SelfLexerProofs
