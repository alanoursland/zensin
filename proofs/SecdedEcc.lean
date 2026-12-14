/- Universal 64-Bit Lean 4 Proofs for Branchless Extended Hamming(64, 57) SECDED Capabilities
   (`examples/secded_ecc.zs`).
   Proves three hardware fault-tolerance laws across all 2^57 capability payloads:
   1. Lossless Clean Round-Trip (`parity == 0`, `syndrome == 0`, `gather(encode(d)) == d`).
   2. 100% Single-Bit Self-Healing (`cw ^^^ (1 <<< syndrome(cw)) == encode(d)` for all 64 bits).
   3. 100% Double-Bit Fault Trapping (`parity == 0 && syndrome != 0` for all 2,016 bit pairs `i != j`). -/

import Std.Tactic.BVDecide
import Gen.SecdedEcc

namespace Proofs.SecdedEcc
open Gen.SecdedEcc

/-- Clean SECDED codewords have zero parity, zero syndrome, and decode losslessly. -/
theorem secded_roundtrip_exact :
    ∀ (d : Word),
      (ValidData57 d) = true →
      let cw := secded_encode d
      ((parity64 cw == 0#64) &&
       (secded_syndrome cw == 0#64) &&
       (gather_64_to_57 cw == d)) = true := by
  intros
  bv_decide

/-- Any single-bit flip `0 <= b < 64` produces `parity64 == 1` and is 100% self-healed
    in one branchless step `cw ^^^ (1 <<< secded_syndrome cw)` back to `secded_encode d`. -/
theorem secded_heals_any_1bit_flip :
    ∀ (d b : Word),
      (ValidData57 d) = true →
      (b < 64#64) = true →
      let clean := secded_encode d
      let corrupted := clean ^^^ (1#64 <<< b)
      ((parity64 corrupted == 1#64) &&
       ((corrupted ^^^ (1#64 <<< (secded_syndrome corrupted))) == clean) &&
       (gather_64_to_57 (corrupted ^^^ (1#64 <<< (secded_syndrome corrupted))) == d)) = true := by
  intros
  bv_decide

/-- Any double-bit flip `0 <= i < 64`, `0 <= j < 64` (`i != j`) produces `parity64 == 0`
    and `secded_syndrome != 0`, guaranteeing 100% deterministic trapping (`ECC_FAULT_2BIT`)
    with zero miscorrections across all C(64, 2) = 2,016 bit pairs. -/
theorem secded_detects_any_2bit_flip :
    ∀ (d i j : Word),
      (ValidData57 d) = true →
      (i < 64#64) = true →
      (j < 64#64) = true →
      (i != j) = true →
      let corrupted := ((secded_encode d) ^^^ (1#64 <<< i)) ^^^ (1#64 <<< j)
      ((parity64 corrupted == 0#64) &&
       (secded_syndrome corrupted != 0#64)) = true := by
  intros
  bv_decide

end Proofs.SecdedEcc
