/- Companion Lean 4 Proof Suite for `LspTokens`.
   Verified by the Lean 4 kernel (`lake build`) and `#print axioms` gate in `zsc audit`. -/
import Std.Tactic.BVDecide
import Zensin.Tactics
import Zensin.Generated.LspTokens

namespace LspTokensProofs
open LspTokens
open Zensin.Tactics

/-- Discharges [UB_BOUNDS] (122:20): Index in bounds 'idx < 40960' for 'lsp_data' -/
theorem read_lsp_data_ob_0_proof : read_lsp_data_ob_0_Prop := by
  zs_discharge

/-- Discharges [INTERNAL_MUST] (138:9): Assertion 'must(base + 4 < LSP_DATA_CAP)' -/
theorem emit_lsp_token_ob_0_proof : emit_lsp_token_ob_0_Prop := by
  zs_discharge

/-- Discharges [UB_BOUNDS] (152:21): Index in bounds 'base < 40960' for 'lsp_data' -/
theorem emit_lsp_token_ob_1_proof : emit_lsp_token_ob_1_Prop := by
  zs_discharge

/-- Discharges [UB_BOUNDS] (153:21): Index in bounds 'base + 1 < 40960' for 'lsp_data' -/
theorem emit_lsp_token_ob_2_proof : emit_lsp_token_ob_2_Prop := by
  zs_discharge

/-- Discharges [UB_BOUNDS] (154:21): Index in bounds 'base + 2 < 40960' for 'lsp_data' -/
theorem emit_lsp_token_ob_3_proof : emit_lsp_token_ob_3_Prop := by
  zs_discharge

/-- Discharges [UB_BOUNDS] (155:21): Index in bounds 'base + 3 < 40960' for 'lsp_data' -/
theorem emit_lsp_token_ob_4_proof : emit_lsp_token_ob_4_Prop := by
  zs_discharge

/-- Discharges [UB_BOUNDS] (156:21): Index in bounds 'base + 4 < 40960' for 'lsp_data' -/
theorem emit_lsp_token_ob_5_proof : emit_lsp_token_ob_5_Prop := by
  zs_discharge

/-- Discharges [LOOP_INV_INIT] (175:36): Loop invariant holds on entry: 'i <= src_len' -/
theorem scan_semantic_tokens_ob_0_proof : scan_semantic_tokens_ob_0_Prop := by
  zs_discharge

/-- Discharges [LOOP_INV_INIT] (175:56): Loop invariant holds on entry: 'src_len <= LSP_SRC_CAP' -/
theorem scan_semantic_tokens_ob_1_proof : scan_semantic_tokens_ob_1_Prop := by
  zs_discharge

/-- Discharges [INTERNAL_MUST] (176:9): Assertion 'must(i < LSP_SRC_CAP)' -/
theorem scan_semantic_tokens_ob_2_proof : scan_semantic_tokens_ob_2_Prop := by
  zs_discharge

/-- Discharges [UB_BOUNDS] (177:25): Index in bounds 'i < 65536' for 'lsp_src' -/
theorem scan_semantic_tokens_ob_3_proof : scan_semantic_tokens_ob_3_Prop := by
  zs_discharge

/-- Discharges [UB_BOUNDS] (188:64): Index in bounds 'i + 1 < 65536' for 'lsp_src' -/
theorem scan_semantic_tokens_ob_4_proof : scan_semantic_tokens_ob_4_Prop := by
  zs_discharge

/-- Discharges [INTERNAL_MUST] (193:13): Assertion 'must(after_slashes <= src_len)' -/
theorem scan_semantic_tokens_ob_5_proof : scan_semantic_tokens_ob_5_Prop := by
  zs_discharge

/-- Discharges [UB_BOUNDS] (196:44): Index in bounds 'i < 65536' for 'lsp_src' -/
theorem scan_semantic_tokens_ob_6_proof : scan_semantic_tokens_ob_6_Prop := by
  zs_discharge

/-- Discharges [UB_BOUNDS] (196:66): Index in bounds 'i < 65536' for 'lsp_src' -/
theorem scan_semantic_tokens_ob_7_proof : scan_semantic_tokens_ob_7_Prop := by
  zs_discharge

/-- Discharges [LOOP_INV_INIT] (196:90): Loop invariant holds on entry: 'i <= src_len' -/
theorem scan_semantic_tokens_ob_8_proof : scan_semantic_tokens_ob_8_Prop := by
  zs_discharge

/-- Discharges [LOOP_INV_INIT] (196:110): Loop invariant holds on entry: 'src_len <= LSP_SRC_CAP' -/
theorem scan_semantic_tokens_ob_9_proof : scan_semantic_tokens_ob_9_Prop := by
  zs_discharge

/-- Discharges [UB_BOUNDS] (203:64): Index in bounds 'i + 1 < 65536' for 'lsp_src' -/
theorem scan_semantic_tokens_ob_10_proof : scan_semantic_tokens_ob_10_Prop := by
  zs_discharge

/-- Discharges [INTERNAL_MUST] (209:13): Assertion 'must(after_open <= src_len)' -/
theorem scan_semantic_tokens_ob_11_proof : scan_semantic_tokens_ob_11_Prop := by
  zs_discharge

/-- Discharges [LOOP_INV_INIT] (212:61): Loop invariant holds on entry: 'i <= src_len' -/
theorem scan_semantic_tokens_ob_12_proof : scan_semantic_tokens_ob_12_Prop := by
  zs_discharge

/-- Discharges [LOOP_INV_INIT] (212:81): Loop invariant holds on entry: 'src_len <= LSP_SRC_CAP' -/
theorem scan_semantic_tokens_ob_13_proof : scan_semantic_tokens_ob_13_Prop := by
  zs_discharge

/-- Discharges [UB_BOUNDS] (213:33): Index in bounds 'i < 65536' for 'lsp_src' -/
theorem scan_semantic_tokens_ob_14_proof : scan_semantic_tokens_ob_14_Prop := by
  zs_discharge

/-- Discharges [UB_BOUNDS] (225:72): Index in bounds 'i + 1 < 65536' for 'lsp_src' -/
theorem scan_semantic_tokens_ob_15_proof : scan_semantic_tokens_ob_15_Prop := by
  zs_discharge

/-- Discharges [INTERNAL_MUST] (228:21): Assertion 'must(next_open <= src_len)' -/
theorem scan_semantic_tokens_ob_16_proof : scan_semantic_tokens_ob_16_Prop := by
  zs_discharge

/-- Discharges [UB_BOUNDS] (232:72): Index in bounds 'i + 1 < 65536' for 'lsp_src' -/
theorem scan_semantic_tokens_ob_17_proof : scan_semantic_tokens_ob_17_Prop := by
  zs_discharge

/-- Discharges [INTERNAL_MUST] (235:21): Assertion 'must(next_close <= src_len)' -/
theorem scan_semantic_tokens_ob_18_proof : scan_semantic_tokens_ob_18_Prop := by
  zs_discharge

/-- Discharges [UB_BOUNDS] (252:62): Index in bounds 'i + 1 < 65536' for 'lsp_src' -/
theorem scan_semantic_tokens_ob_19_proof : scan_semantic_tokens_ob_19_Prop := by
  zs_discharge

/-- Discharges [UB_BOUNDS] (252:89): Index in bounds 'i + 1 < 65536' for 'lsp_src' -/
theorem scan_semantic_tokens_ob_20_proof : scan_semantic_tokens_ob_20_Prop := by
  zs_discharge

/-- Discharges [INTERNAL_MUST] (254:17): Assertion 'must(hex_i <= src_len)' -/
theorem scan_semantic_tokens_ob_21_proof : scan_semantic_tokens_ob_21_Prop := by
  zs_discharge

/-- Discharges [UB_BOUNDS] (257:68): Index in bounds 'i < 65536' for 'lsp_src' -/
theorem scan_semantic_tokens_ob_22_proof : scan_semantic_tokens_ob_22_Prop := by
  zs_discharge

/-- Discharges [LOOP_INV_INIT] (257:86): Loop invariant holds on entry: 'i <= src_len' -/
theorem scan_semantic_tokens_ob_23_proof : scan_semantic_tokens_ob_23_Prop := by
  zs_discharge

/-- Discharges [LOOP_INV_INIT] (257:106): Loop invariant holds on entry: 'src_len <= LSP_SRC_CAP' -/
theorem scan_semantic_tokens_ob_24_proof : scan_semantic_tokens_ob_24_Prop := by
  zs_discharge

/-- Discharges [UB_BOUNDS] (261:69): Index in bounds 'i + 1 < 65536' for 'lsp_src' -/
theorem scan_semantic_tokens_ob_25_proof : scan_semantic_tokens_ob_25_Prop := by
  zs_discharge

/-- Discharges [UB_BOUNDS] (261:95): Index in bounds 'i + 1 < 65536' for 'lsp_src' -/
theorem scan_semantic_tokens_ob_26_proof : scan_semantic_tokens_ob_26_Prop := by
  zs_discharge

/-- Discharges [INTERNAL_MUST] (263:17): Assertion 'must(bin_i <= src_len)' -/
theorem scan_semantic_tokens_ob_27_proof : scan_semantic_tokens_ob_27_Prop := by
  zs_discharge

/-- Discharges [UB_BOUNDS] (266:68): Index in bounds 'i < 65536' for 'lsp_src' -/
theorem scan_semantic_tokens_ob_28_proof : scan_semantic_tokens_ob_28_Prop := by
  zs_discharge

/-- Discharges [LOOP_INV_INIT] (266:86): Loop invariant holds on entry: 'i <= src_len' -/
theorem scan_semantic_tokens_ob_29_proof : scan_semantic_tokens_ob_29_Prop := by
  zs_discharge

/-- Discharges [LOOP_INV_INIT] (266:106): Loop invariant holds on entry: 'src_len <= LSP_SRC_CAP' -/
theorem scan_semantic_tokens_ob_30_proof : scan_semantic_tokens_ob_30_Prop := by
  zs_discharge

/-- Discharges [UB_BOUNDS] (271:57): Index in bounds 'i < 65536' for 'lsp_src' -/
theorem scan_semantic_tokens_ob_31_proof : scan_semantic_tokens_ob_31_Prop := by
  zs_discharge

/-- Discharges [UB_BOUNDS] (271:73): Index in bounds 'i < 65536' for 'lsp_src' -/
theorem scan_semantic_tokens_ob_32_proof : scan_semantic_tokens_ob_32_Prop := by
  zs_discharge

/-- Discharges [LOOP_INV_INIT] (271:98): Loop invariant holds on entry: 'i <= src_len' -/
theorem scan_semantic_tokens_ob_33_proof : scan_semantic_tokens_ob_33_Prop := by
  zs_discharge

/-- Discharges [LOOP_INV_INIT] (271:118): Loop invariant holds on entry: 'src_len <= LSP_SRC_CAP' -/
theorem scan_semantic_tokens_ob_34_proof : scan_semantic_tokens_ob_34_Prop := by
  zs_discharge

/-- Discharges [UB_BOUNDS] (289:66): Index in bounds 'i < 65536' for 'lsp_src' -/
theorem scan_semantic_tokens_ob_35_proof : scan_semantic_tokens_ob_35_Prop := by
  zs_discharge

/-- Discharges [LOOP_INV_INIT] (289:84): Loop invariant holds on entry: 'i <= src_len' -/
theorem scan_semantic_tokens_ob_36_proof : scan_semantic_tokens_ob_36_Prop := by
  zs_discharge

/-- Discharges [LOOP_INV_INIT] (289:104): Loop invariant holds on entry: 'src_len <= LSP_SRC_CAP' -/
theorem scan_semantic_tokens_ob_37_proof : scan_semantic_tokens_ob_37_Prop := by
  zs_discharge

/-- Discharges [UB_BOUNDS] (290:33): Index in bounds 'i < 65536' for 'lsp_src' -/
theorem scan_semantic_tokens_ob_38_proof : scan_semantic_tokens_ob_38_Prop := by
  zs_discharge

/-- Discharges [UB_SHIFT] (295:38): Shift amount < 64 in 'packed << 8' -/
theorem scan_semantic_tokens_ob_39_proof : scan_semantic_tokens_ob_39_Prop := by
  zs_discharge

/-- Discharges [UB_BOUNDS] (342:52): Index in bounds 'i < 65536' for 'lsp_src' -/
theorem scan_semantic_tokens_ob_40_proof : scan_semantic_tokens_ob_40_Prop := by
  zs_discharge

/-- Discharges [UB_BOUNDS] (354:46): Index in bounds 'i + 1 < 65536' for 'lsp_src' -/
theorem scan_semantic_tokens_ob_41_proof : scan_semantic_tokens_ob_41_Prop := by
  zs_discharge

theorem verified_module : LspTokens.ProofSuite where
  read_lsp_data_ob_0_holds := read_lsp_data_ob_0_proof
  emit_lsp_token_ob_0_holds := emit_lsp_token_ob_0_proof
  emit_lsp_token_ob_1_holds := emit_lsp_token_ob_1_proof
  emit_lsp_token_ob_2_holds := emit_lsp_token_ob_2_proof
  emit_lsp_token_ob_3_holds := emit_lsp_token_ob_3_proof
  emit_lsp_token_ob_4_holds := emit_lsp_token_ob_4_proof
  emit_lsp_token_ob_5_holds := emit_lsp_token_ob_5_proof
  scan_semantic_tokens_ob_0_holds := scan_semantic_tokens_ob_0_proof
  scan_semantic_tokens_ob_1_holds := scan_semantic_tokens_ob_1_proof
  scan_semantic_tokens_ob_2_holds := scan_semantic_tokens_ob_2_proof
  scan_semantic_tokens_ob_3_holds := scan_semantic_tokens_ob_3_proof
  scan_semantic_tokens_ob_4_holds := scan_semantic_tokens_ob_4_proof
  scan_semantic_tokens_ob_5_holds := scan_semantic_tokens_ob_5_proof
  scan_semantic_tokens_ob_6_holds := scan_semantic_tokens_ob_6_proof
  scan_semantic_tokens_ob_7_holds := scan_semantic_tokens_ob_7_proof
  scan_semantic_tokens_ob_8_holds := scan_semantic_tokens_ob_8_proof
  scan_semantic_tokens_ob_9_holds := scan_semantic_tokens_ob_9_proof
  scan_semantic_tokens_ob_10_holds := scan_semantic_tokens_ob_10_proof
  scan_semantic_tokens_ob_11_holds := scan_semantic_tokens_ob_11_proof
  scan_semantic_tokens_ob_12_holds := scan_semantic_tokens_ob_12_proof
  scan_semantic_tokens_ob_13_holds := scan_semantic_tokens_ob_13_proof
  scan_semantic_tokens_ob_14_holds := scan_semantic_tokens_ob_14_proof
  scan_semantic_tokens_ob_15_holds := scan_semantic_tokens_ob_15_proof
  scan_semantic_tokens_ob_16_holds := scan_semantic_tokens_ob_16_proof
  scan_semantic_tokens_ob_17_holds := scan_semantic_tokens_ob_17_proof
  scan_semantic_tokens_ob_18_holds := scan_semantic_tokens_ob_18_proof
  scan_semantic_tokens_ob_19_holds := scan_semantic_tokens_ob_19_proof
  scan_semantic_tokens_ob_20_holds := scan_semantic_tokens_ob_20_proof
  scan_semantic_tokens_ob_21_holds := scan_semantic_tokens_ob_21_proof
  scan_semantic_tokens_ob_22_holds := scan_semantic_tokens_ob_22_proof
  scan_semantic_tokens_ob_23_holds := scan_semantic_tokens_ob_23_proof
  scan_semantic_tokens_ob_24_holds := scan_semantic_tokens_ob_24_proof
  scan_semantic_tokens_ob_25_holds := scan_semantic_tokens_ob_25_proof
  scan_semantic_tokens_ob_26_holds := scan_semantic_tokens_ob_26_proof
  scan_semantic_tokens_ob_27_holds := scan_semantic_tokens_ob_27_proof
  scan_semantic_tokens_ob_28_holds := scan_semantic_tokens_ob_28_proof
  scan_semantic_tokens_ob_29_holds := scan_semantic_tokens_ob_29_proof
  scan_semantic_tokens_ob_30_holds := scan_semantic_tokens_ob_30_proof
  scan_semantic_tokens_ob_31_holds := scan_semantic_tokens_ob_31_proof
  scan_semantic_tokens_ob_32_holds := scan_semantic_tokens_ob_32_proof
  scan_semantic_tokens_ob_33_holds := scan_semantic_tokens_ob_33_proof
  scan_semantic_tokens_ob_34_holds := scan_semantic_tokens_ob_34_proof
  scan_semantic_tokens_ob_35_holds := scan_semantic_tokens_ob_35_proof
  scan_semantic_tokens_ob_36_holds := scan_semantic_tokens_ob_36_proof
  scan_semantic_tokens_ob_37_holds := scan_semantic_tokens_ob_37_proof
  scan_semantic_tokens_ob_38_holds := scan_semantic_tokens_ob_38_proof
  scan_semantic_tokens_ob_39_holds := scan_semantic_tokens_ob_39_proof
  scan_semantic_tokens_ob_40_holds := scan_semantic_tokens_ob_40_proof
  scan_semantic_tokens_ob_41_holds := scan_semantic_tokens_ob_41_proof

end LspTokensProofs
