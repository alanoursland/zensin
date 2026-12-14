/- Companion Lean 4 Proof Suite for `MicrokernelIpc`.
   Fill or refine tactic proofs below; `zsc audit` rejects `sorry` and unauthorized axioms. -/
import Zensin.Generated.MicrokernelIpc

namespace MicrokernelIpcProofs
open MicrokernelIpc

/-- Discharges [UB_SHIFT] (63:23): Shift amount < 64 in 'w0 >> 19' -/
theorem compute_ipc_tag_ob_0_proof : compute_ipc_tag_ob_0_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_SHIFT] (63:36): Shift amount < 64 in 'w0 << 11' -/
theorem compute_ipc_tag_ob_1_proof : compute_ipc_tag_ob_1_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_SHIFT] (64:18): Shift amount < 64 in 'w1 << 17' -/
theorem compute_ipc_tag_ob_2_proof : compute_ipc_tag_ob_2_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_SHIFT] (64:31): Shift amount < 64 in 'w1 >> 9' -/
theorem compute_ipc_tag_ob_3_proof : compute_ipc_tag_ob_3_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_SHIFT] (65:18): Shift amount < 64 in 'w2 << 23' -/
theorem compute_ipc_tag_ob_4_proof : compute_ipc_tag_ob_4_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_SHIFT] (65:31): Shift amount < 64 in 'w2 >> 5' -/
theorem compute_ipc_tag_ob_5_proof : compute_ipc_tag_ob_5_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [INTERNAL_MUST] (75:5): Assertion 'must(base + 3 < 16)' -/
theorem init_endpoint_ob_0_proof : init_endpoint_ob_0_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_BOUNDS] (77:14): Index in bounds 'base < 16' for 'endpoints' -/
theorem init_endpoint_ob_1_proof : init_endpoint_ob_1_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_BOUNDS] (78:14): Index in bounds 'base + 1 < 16' for 'endpoints' -/
theorem init_endpoint_ob_2_proof : init_endpoint_ob_2_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_BOUNDS] (79:14): Index in bounds 'base + 2 < 16' for 'endpoints' -/
theorem init_endpoint_ob_3_proof : init_endpoint_ob_3_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_BOUNDS] (80:14): Index in bounds 'base + 3 < 16' for 'endpoints' -/
theorem init_endpoint_ob_4_proof : init_endpoint_ob_4_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [INTERNAL_MUST] (85:5): Assertion 'must(base + 3 < 32)' -/
theorem spawn_thread_ob_0_proof : spawn_thread_ob_0_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_BOUNDS] (86:14): Index in bounds 'base < 32' for 'tcb_table' -/
theorem spawn_thread_ob_1_proof : spawn_thread_ob_1_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_BOUNDS] (87:14): Index in bounds 'base + 1 < 32' for 'tcb_table' -/
theorem spawn_thread_ob_2_proof : spawn_thread_ob_2_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_BOUNDS] (88:14): Index in bounds 'base + 2 < 32' for 'tcb_table' -/
theorem spawn_thread_ob_3_proof : spawn_thread_ob_3_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_BOUNDS] (89:14): Index in bounds 'base + 3 < 32' for 'tcb_table' -/
theorem spawn_thread_ob_4_proof : spawn_thread_ob_4_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [INTERNAL_MUST] (94:5): Assertion 'must(base < 32)' -/
theorem read_thread_state_ob_0_proof : read_thread_state_ob_0_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_BOUNDS] (95:21): Index in bounds 'base < 32' for 'tcb_table' -/
theorem read_thread_state_ob_1_proof : read_thread_state_ob_1_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [INTERNAL_MUST] (100:5): Assertion 'must(base + 2 < 32)' -/
theorem read_thread_msg_ob_0_proof : read_thread_msg_ob_0_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_BOUNDS] (101:21): Index in bounds 'base + 2 < 32' for 'tcb_table' -/
theorem read_thread_msg_ob_1_proof : read_thread_msg_ob_1_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [INTERNAL_MUST] (106:5): Assertion 'must(base + 3 < 32)' -/
theorem read_thread_badge_ob_0_proof : read_thread_badge_ob_0_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_BOUNDS] (107:21): Index in bounds 'base + 3 < 32' for 'tcb_table' -/
theorem read_thread_badge_ob_1_proof : read_thread_badge_ob_1_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [INTERNAL_MUST] (118:5): Assertion 'must(idx + 3 < 64)' -/
theorem mint_ep_cap_ob_0_proof : mint_ep_cap_ob_0_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_SHIFT] (119:25): Shift amount < 64 in 'badge << 16' -/
theorem mint_ep_cap_ob_1_proof : mint_ep_cap_ob_1_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_BOUNDS] (122:12): Index in bounds 'idx < 64' for 'ep_caps' -/
theorem mint_ep_cap_ob_2_proof : mint_ep_cap_ob_2_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_BOUNDS] (123:12): Index in bounds 'idx + 1 < 64' for 'ep_caps' -/
theorem mint_ep_cap_ob_3_proof : mint_ep_cap_ob_3_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_BOUNDS] (124:12): Index in bounds 'idx + 2 < 64' for 'ep_caps' -/
theorem mint_ep_cap_ob_4_proof : mint_ep_cap_ob_4_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_BOUNDS] (125:12): Index in bounds 'idx + 3 < 64' for 'ep_caps' -/
theorem mint_ep_cap_ob_5_proof : mint_ep_cap_ob_5_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [INTERNAL_MUST] (138:5): Assertion 'must(p_idx + 3 < 64)' -/
theorem derive_ep_cap_ob_0_proof : derive_ep_cap_ob_0_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [INTERNAL_MUST] (139:5): Assertion 'must(c_idx + 3 < 64)' -/
theorem derive_ep_cap_ob_1_proof : derive_ep_cap_ob_1_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_BOUNDS] (141:26): Index in bounds 'p_idx < 64' for 'ep_caps' -/
theorem derive_ep_cap_ob_2_proof : derive_ep_cap_ob_2_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_BOUNDS] (142:23): Index in bounds 'p_idx + 1 < 64' for 'ep_caps' -/
theorem derive_ep_cap_ob_3_proof : derive_ep_cap_ob_3_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_BOUNDS] (143:27): Index in bounds 'p_idx + 2 < 64' for 'ep_caps' -/
theorem derive_ep_cap_ob_4_proof : derive_ep_cap_ob_4_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_BOUNDS] (144:24): Index in bounds 'p_idx + 3 < 64' for 'ep_caps' -/
theorem derive_ep_cap_ob_5_proof : derive_ep_cap_ob_5_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [INTERNAL_MUST] (159:5): Assertion 'must(c_rights & ~p_rights == 0)' -/
theorem derive_ep_cap_ob_6_proof : derive_ep_cap_ob_6_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_SHIFT] (164:28): Shift amount < 64 in 'p_packed >> 16' -/
theorem derive_ep_cap_ob_7_proof : derive_ep_cap_ob_7_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_SHIFT] (172:33): Shift amount < 64 in 'final_badge << 16' -/
theorem derive_ep_cap_ob_8_proof : derive_ep_cap_ob_8_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_BOUNDS] (175:12): Index in bounds 'c_idx < 64' for 'ep_caps' -/
theorem derive_ep_cap_ob_9_proof : derive_ep_cap_ob_9_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_BOUNDS] (176:12): Index in bounds 'c_idx + 1 < 64' for 'ep_caps' -/
theorem derive_ep_cap_ob_10_proof : derive_ep_cap_ob_10_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_BOUNDS] (177:12): Index in bounds 'c_idx + 2 < 64' for 'ep_caps' -/
theorem derive_ep_cap_ob_11_proof : derive_ep_cap_ob_11_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_BOUNDS] (178:12): Index in bounds 'c_idx + 3 < 64' for 'ep_caps' -/
theorem derive_ep_cap_ob_12_proof : derive_ep_cap_ob_12_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [INTERNAL_MUST] (184:5): Assertion 'must(c_idx + 3 < 64)' -/
theorem ipc_wait_recv_ob_0_proof : ipc_wait_recv_ob_0_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_BOUNDS] (186:24): Index in bounds 'c_idx < 64' for 'ep_caps' -/
theorem ipc_wait_recv_ob_1_proof : ipc_wait_recv_ob_1_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_BOUNDS] (187:21): Index in bounds 'c_idx + 1 < 64' for 'ep_caps' -/
theorem ipc_wait_recv_ob_2_proof : ipc_wait_recv_ob_2_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_BOUNDS] (188:25): Index in bounds 'c_idx + 2 < 64' for 'ep_caps' -/
theorem ipc_wait_recv_ob_3_proof : ipc_wait_recv_ob_3_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_BOUNDS] (189:24): Index in bounds 'c_idx + 3 < 64' for 'ep_caps' -/
theorem ipc_wait_recv_ob_4_proof : ipc_wait_recv_ob_4_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [INTERNAL_MUST] (209:5): Assertion 'must(ep_base + 3 < 16)' -/
theorem ipc_wait_recv_ob_5_proof : ipc_wait_recv_ob_5_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_BOUNDS] (210:27): Index in bounds 'ep_base < 16' for 'endpoints' -/
theorem ipc_wait_recv_ob_6_proof : ipc_wait_recv_ob_6_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_BOUNDS] (211:26): Index in bounds 'ep_base + 1 < 16' for 'endpoints' -/
theorem ipc_wait_recv_ob_7_proof : ipc_wait_recv_ob_7_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_BOUNDS] (212:25): Index in bounds 'ep_base + 2 < 16' for 'endpoints' -/
theorem ipc_wait_recv_ob_8_proof : ipc_wait_recv_ob_8_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_BOUNDS] (213:27): Index in bounds 'ep_base + 3 < 16' for 'endpoints' -/
theorem ipc_wait_recv_ob_9_proof : ipc_wait_recv_ob_9_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [INTERNAL_MUST] (223:5): Assertion 'must(tcb_base < 32)' -/
theorem ipc_wait_recv_ob_10_proof : ipc_wait_recv_ob_10_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_BOUNDS] (224:17): Index in bounds 'tcb_base < 32' for 'tcb_table' -/
theorem ipc_wait_recv_ob_11_proof : ipc_wait_recv_ob_11_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_BOUNDS] (228:29): Index in bounds 'tcb_base < 32' for 'tcb_table' -/
theorem ipc_wait_recv_ob_12_proof : ipc_wait_recv_ob_12_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_BOUNDS] (230:14): Index in bounds 'ep_base < 16' for 'endpoints' -/
theorem ipc_wait_recv_ob_13_proof : ipc_wait_recv_ob_13_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_BOUNDS] (231:14): Index in bounds 'ep_base + 3 < 16' for 'endpoints' -/
theorem ipc_wait_recv_ob_14_proof : ipc_wait_recv_ob_14_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [INTERNAL_MUST] (237:5): Assertion 'must(c_idx + 3 < 64)' -/
theorem ipc_send_sync_ob_0_proof : ipc_send_sync_ob_0_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_BOUNDS] (239:24): Index in bounds 'c_idx < 64' for 'ep_caps' -/
theorem ipc_send_sync_ob_1_proof : ipc_send_sync_ob_1_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_BOUNDS] (240:21): Index in bounds 'c_idx + 1 < 64' for 'ep_caps' -/
theorem ipc_send_sync_ob_2_proof : ipc_send_sync_ob_2_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_BOUNDS] (241:25): Index in bounds 'c_idx + 2 < 64' for 'ep_caps' -/
theorem ipc_send_sync_ob_3_proof : ipc_send_sync_ob_3_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_BOUNDS] (242:24): Index in bounds 'c_idx + 3 < 64' for 'ep_caps' -/
theorem ipc_send_sync_ob_4_proof : ipc_send_sync_ob_4_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [INTERNAL_MUST] (261:5): Assertion 'must(ep_base + 3 < 16)' -/
theorem ipc_send_sync_ob_5_proof : ipc_send_sync_ob_5_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_BOUNDS] (262:29): Index in bounds 'ep_base < 16' for 'endpoints' -/
theorem ipc_send_sync_ob_6_proof : ipc_send_sync_ob_6_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_BOUNDS] (263:26): Index in bounds 'ep_base + 1 < 16' for 'endpoints' -/
theorem ipc_send_sync_ob_7_proof : ipc_send_sync_ob_7_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_BOUNDS] (264:25): Index in bounds 'ep_base + 2 < 16' for 'endpoints' -/
theorem ipc_send_sync_ob_8_proof : ipc_send_sync_ob_8_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_BOUNDS] (265:27): Index in bounds 'ep_base + 3 < 16' for 'endpoints' -/
theorem ipc_send_sync_ob_9_proof : ipc_send_sync_ob_9_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [INTERNAL_MUST] (281:5): Assertion 'must(recv_base + 3 < 32)' -/
theorem ipc_send_sync_ob_10_proof : ipc_send_sync_ob_10_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_BOUNDS] (282:17): Index in bounds 'recv_base < 32' for 'tcb_table' -/
theorem ipc_send_sync_ob_11_proof : ipc_send_sync_ob_11_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_SHIFT] (287:31): Shift amount < 64 in 'packed >> 16' -/
theorem ipc_send_sync_ob_12_proof : ipc_send_sync_ob_12_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_BOUNDS] (288:29): Index in bounds 'recv_base + 2 < 32' for 'tcb_table' -/
theorem ipc_send_sync_ob_13_proof : ipc_send_sync_ob_13_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_BOUNDS] (289:29): Index in bounds 'recv_base + 3 < 32' for 'tcb_table' -/
theorem ipc_send_sync_ob_14_proof : ipc_send_sync_ob_14_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_BOUNDS] (290:29): Index in bounds 'recv_base < 32' for 'tcb_table' -/
theorem ipc_send_sync_ob_15_proof : ipc_send_sync_ob_15_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_BOUNDS] (294:14): Index in bounds 'ep_base < 16' for 'endpoints' -/
theorem ipc_send_sync_ob_16_proof : ipc_send_sync_ob_16_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_BOUNDS] (295:14): Index in bounds 'ep_base + 1 < 16' for 'endpoints' -/
theorem ipc_send_sync_ob_17_proof : ipc_send_sync_ob_17_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_BOUNDS] (296:14): Index in bounds 'ep_base + 3 < 16' for 'endpoints' -/
theorem ipc_send_sync_ob_18_proof : ipc_send_sync_ob_18_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [LOOP_INV_INIT] (303:47): Loop invariant holds on entry: 'step >= 1' -/
theorem schedule_next_ready_ob_0_proof : schedule_next_ready_ob_0_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [LOOP_INV_INIT] (303:58): Loop invariant holds on entry: 'step <= MAX_THREADS + 1' -/
theorem schedule_next_ready_ob_1_proof : schedule_next_ready_ob_1_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_DIV] (304:41): Divisor nonzero in '(current_tid + step) % MAX_THREADS' -/
theorem schedule_next_ready_ob_2_proof : schedule_next_ready_ob_2_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [INTERNAL_MUST] (305:9): Assertion 'must(cand < MAX_THREADS)' -/
theorem schedule_next_ready_ob_3_proof : schedule_next_ready_ob_3_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [INTERNAL_MUST] (307:9): Assertion 'must(tcb_base < 32)' -/
theorem schedule_next_ready_ob_4_proof : schedule_next_ready_ob_4_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [UB_BOUNDS] (308:21): Index in bounds 'tcb_base < 32' for 'tcb_table' -/
theorem schedule_next_ready_ob_5_proof : schedule_next_ready_ob_5_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [RETURN_POSTCOND] (309:13): Postcondition 'next_tid < MAX_THREADS || next_tid == NO_THREAD' at return -/
theorem schedule_next_ready_ob_6_proof : schedule_next_ready_ob_6_Prop := by
  intros
  first | bv_decide | simp_all

/-- Discharges [RETURN_POSTCOND] (313:5): Postcondition 'next_tid < MAX_THREADS || next_tid == NO_THREAD' at return -/
theorem schedule_next_ready_ob_7_proof : schedule_next_ready_ob_7_Prop := by
  intros
  first | bv_decide | simp_all

theorem verified_module : MicrokernelIpc.ProofSuite where
  compute_ipc_tag_ob_0_holds := compute_ipc_tag_ob_0_proof
  compute_ipc_tag_ob_1_holds := compute_ipc_tag_ob_1_proof
  compute_ipc_tag_ob_2_holds := compute_ipc_tag_ob_2_proof
  compute_ipc_tag_ob_3_holds := compute_ipc_tag_ob_3_proof
  compute_ipc_tag_ob_4_holds := compute_ipc_tag_ob_4_proof
  compute_ipc_tag_ob_5_holds := compute_ipc_tag_ob_5_proof
  init_endpoint_ob_0_holds := init_endpoint_ob_0_proof
  init_endpoint_ob_1_holds := init_endpoint_ob_1_proof
  init_endpoint_ob_2_holds := init_endpoint_ob_2_proof
  init_endpoint_ob_3_holds := init_endpoint_ob_3_proof
  init_endpoint_ob_4_holds := init_endpoint_ob_4_proof
  spawn_thread_ob_0_holds := spawn_thread_ob_0_proof
  spawn_thread_ob_1_holds := spawn_thread_ob_1_proof
  spawn_thread_ob_2_holds := spawn_thread_ob_2_proof
  spawn_thread_ob_3_holds := spawn_thread_ob_3_proof
  spawn_thread_ob_4_holds := spawn_thread_ob_4_proof
  read_thread_state_ob_0_holds := read_thread_state_ob_0_proof
  read_thread_state_ob_1_holds := read_thread_state_ob_1_proof
  read_thread_msg_ob_0_holds := read_thread_msg_ob_0_proof
  read_thread_msg_ob_1_holds := read_thread_msg_ob_1_proof
  read_thread_badge_ob_0_holds := read_thread_badge_ob_0_proof
  read_thread_badge_ob_1_holds := read_thread_badge_ob_1_proof
  mint_ep_cap_ob_0_holds := mint_ep_cap_ob_0_proof
  mint_ep_cap_ob_1_holds := mint_ep_cap_ob_1_proof
  mint_ep_cap_ob_2_holds := mint_ep_cap_ob_2_proof
  mint_ep_cap_ob_3_holds := mint_ep_cap_ob_3_proof
  mint_ep_cap_ob_4_holds := mint_ep_cap_ob_4_proof
  mint_ep_cap_ob_5_holds := mint_ep_cap_ob_5_proof
  derive_ep_cap_ob_0_holds := derive_ep_cap_ob_0_proof
  derive_ep_cap_ob_1_holds := derive_ep_cap_ob_1_proof
  derive_ep_cap_ob_2_holds := derive_ep_cap_ob_2_proof
  derive_ep_cap_ob_3_holds := derive_ep_cap_ob_3_proof
  derive_ep_cap_ob_4_holds := derive_ep_cap_ob_4_proof
  derive_ep_cap_ob_5_holds := derive_ep_cap_ob_5_proof
  derive_ep_cap_ob_6_holds := derive_ep_cap_ob_6_proof
  derive_ep_cap_ob_7_holds := derive_ep_cap_ob_7_proof
  derive_ep_cap_ob_8_holds := derive_ep_cap_ob_8_proof
  derive_ep_cap_ob_9_holds := derive_ep_cap_ob_9_proof
  derive_ep_cap_ob_10_holds := derive_ep_cap_ob_10_proof
  derive_ep_cap_ob_11_holds := derive_ep_cap_ob_11_proof
  derive_ep_cap_ob_12_holds := derive_ep_cap_ob_12_proof
  ipc_wait_recv_ob_0_holds := ipc_wait_recv_ob_0_proof
  ipc_wait_recv_ob_1_holds := ipc_wait_recv_ob_1_proof
  ipc_wait_recv_ob_2_holds := ipc_wait_recv_ob_2_proof
  ipc_wait_recv_ob_3_holds := ipc_wait_recv_ob_3_proof
  ipc_wait_recv_ob_4_holds := ipc_wait_recv_ob_4_proof
  ipc_wait_recv_ob_5_holds := ipc_wait_recv_ob_5_proof
  ipc_wait_recv_ob_6_holds := ipc_wait_recv_ob_6_proof
  ipc_wait_recv_ob_7_holds := ipc_wait_recv_ob_7_proof
  ipc_wait_recv_ob_8_holds := ipc_wait_recv_ob_8_proof
  ipc_wait_recv_ob_9_holds := ipc_wait_recv_ob_9_proof
  ipc_wait_recv_ob_10_holds := ipc_wait_recv_ob_10_proof
  ipc_wait_recv_ob_11_holds := ipc_wait_recv_ob_11_proof
  ipc_wait_recv_ob_12_holds := ipc_wait_recv_ob_12_proof
  ipc_wait_recv_ob_13_holds := ipc_wait_recv_ob_13_proof
  ipc_wait_recv_ob_14_holds := ipc_wait_recv_ob_14_proof
  ipc_send_sync_ob_0_holds := ipc_send_sync_ob_0_proof
  ipc_send_sync_ob_1_holds := ipc_send_sync_ob_1_proof
  ipc_send_sync_ob_2_holds := ipc_send_sync_ob_2_proof
  ipc_send_sync_ob_3_holds := ipc_send_sync_ob_3_proof
  ipc_send_sync_ob_4_holds := ipc_send_sync_ob_4_proof
  ipc_send_sync_ob_5_holds := ipc_send_sync_ob_5_proof
  ipc_send_sync_ob_6_holds := ipc_send_sync_ob_6_proof
  ipc_send_sync_ob_7_holds := ipc_send_sync_ob_7_proof
  ipc_send_sync_ob_8_holds := ipc_send_sync_ob_8_proof
  ipc_send_sync_ob_9_holds := ipc_send_sync_ob_9_proof
  ipc_send_sync_ob_10_holds := ipc_send_sync_ob_10_proof
  ipc_send_sync_ob_11_holds := ipc_send_sync_ob_11_proof
  ipc_send_sync_ob_12_holds := ipc_send_sync_ob_12_proof
  ipc_send_sync_ob_13_holds := ipc_send_sync_ob_13_proof
  ipc_send_sync_ob_14_holds := ipc_send_sync_ob_14_proof
  ipc_send_sync_ob_15_holds := ipc_send_sync_ob_15_proof
  ipc_send_sync_ob_16_holds := ipc_send_sync_ob_16_proof
  ipc_send_sync_ob_17_holds := ipc_send_sync_ob_17_proof
  ipc_send_sync_ob_18_holds := ipc_send_sync_ob_18_proof
  schedule_next_ready_ob_0_holds := schedule_next_ready_ob_0_proof
  schedule_next_ready_ob_1_holds := schedule_next_ready_ob_1_proof
  schedule_next_ready_ob_2_holds := schedule_next_ready_ob_2_proof
  schedule_next_ready_ob_3_holds := schedule_next_ready_ob_3_proof
  schedule_next_ready_ob_4_holds := schedule_next_ready_ob_4_proof
  schedule_next_ready_ob_5_holds := schedule_next_ready_ob_5_proof
  schedule_next_ready_ob_6_holds := schedule_next_ready_ob_6_proof
  schedule_next_ready_ob_7_holds := schedule_next_ready_ob_7_proof

end MicrokernelIpcProofs
