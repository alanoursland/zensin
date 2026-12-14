/- Auto-generated Lean 4 formal model, stateful semantics, and proof obligations for `SecdedEcc`.
   Every `must(...)`, contract boundary, and UB-safety check in `.zs` becomes
   an explicit Lean 4 theorem obligation below. -/

namespace SecdedEcc

set_option linter.unusedVariables false

abbrev Word := BitVec 64

/-- First-class functional lens for Zs `#` / `@` references (`u64#`). -/
structure MemRef (M : Type) (α : Type) where
  get : M → α
  set : M → α → M

abbrev MAX_DATA57 : Word := (0x1ffffffffffffff#64)
abbrev SYN_MASK_0 : Word := (0xaaaaaaaaaaaaaaaa#64)
abbrev SYN_MASK_1 : Word := (0xcccccccccccccccc#64)
abbrev SYN_MASK_2 : Word := (0xf0f0f0f0f0f0f0f0#64)
abbrev SYN_MASK_3 : Word := (0xff00ff00ff00ff00#64)
abbrev SYN_MASK_4 : Word := (0xffff0000ffff0000#64)
abbrev SYN_MASK_5 : Word := (0xffffffff00000000#64)
abbrev ECC_OK : Word := (0#64)
abbrev ECC_HEALED_1BIT : Word := (1#64)
abbrev ECC_FAULT_2BIT : Word := (0xdead#64)
abbrev VAULT_SLOTS : Word := (0x10#64)

/-- Contiguous module memory state record. -/
structure MemState where
  ecc_vault : Word → Word
  ecc_stats : Word → Word

@[simp] def MemState.set_ecc_vault (m : MemState) (idx : Word) (val : Word) : MemState :=
  { m with ecc_vault := fun i => if i == idx then val else m.ecc_vault i }

@[simp] def MemState.ref_ecc_vault (idx : Word) : MemRef MemState Word :=
  { get := fun m => m.ecc_vault idx, set := fun m v => m.set_ecc_vault idx v }

@[simp] def MemState.set_ecc_stats (m : MemState) (idx : Word) (val : Word) : MemState :=
  { m with ecc_stats := fun i => if i == idx then val else m.ecc_stats i }

@[simp] def MemState.ref_ecc_stats (idx : Word) : MemRef MemState Word :=
  { get := fun m => m.ecc_stats idx, set := fun m v => m.set_ecc_stats idx v }

abbrev ValidData57 (d : Word) : Bool :=
  (d <= MAX_DATA57)

abbrev ValidVaultSlot (s : Word) : Bool :=
  (s < VAULT_SLOTS)

abbrev parity64 (x : Word) : Word :=
  let t0 := (x ^^^ (x >>> (0x20#64)))
  let t1 := (t0 ^^^ (t0 >>> (0x10#64)))
  let t2 := (t1 ^^^ (t1 >>> (8#64)))
  let t3 := (t2 ^^^ (t2 >>> (4#64)))
  let t4 := (t3 ^^^ (t3 >>> (2#64)))
  let t5 := (t4 ^^^ (t4 >>> (1#64)))
  (t5 &&& (1#64))

abbrev secded_syndrome (cw : Word) : Word :=
  let b0 := (parity64 (cw &&& SYN_MASK_0))
  let b1 := ((parity64 (cw &&& SYN_MASK_1)) <<< (1#64))
  let b2 := ((parity64 (cw &&& SYN_MASK_2)) <<< (2#64))
  let b3 := ((parity64 (cw &&& SYN_MASK_3)) <<< (3#64))
  let b4 := ((parity64 (cw &&& SYN_MASK_4)) <<< (4#64))
  let b5 := ((parity64 (cw &&& SYN_MASK_5)) <<< (5#64))
  let s := ((((((b0 ||| b1) ||| b2) ||| b3) ||| b4) ||| b5) &&& (0x3f#64))
  s

abbrev scatter_57_to_64 (d : Word) : Word :=
  let c0 := ((d &&& (1#64)) <<< (3#64))
  let c1 := ((d &&& (14#64)) <<< (4#64))
  let c2 := ((d &&& (0x7f0#64)) <<< (5#64))
  let c3 := ((d &&& (0x3fff800#64)) <<< (6#64))
  let c4 := ((d &&& (0x1fffffffc000000#64)) <<< (7#64))
  ((((c0 ||| c1) ||| c2) ||| c3) ||| c4)

abbrev gather_64_to_57 (cw : Word) : Word :=
  let d0 := ((cw >>> (3#64)) &&& (1#64))
  let d1 := ((cw >>> (4#64)) &&& (14#64))
  let d2 := ((cw >>> (5#64)) &&& (0x7f0#64))
  let d3 := ((cw >>> (6#64)) &&& (0x3fff800#64))
  let d4 := ((cw >>> (7#64)) &&& (0x1fffffffc000000#64))
  let out := (((((d0 ||| d1) ||| d2) ||| d3) ||| d4) &&& MAX_DATA57)
  out

abbrev secded_encode (payload : Word) : Word :=
  let base := (scatter_57_to_64 payload)
  let p1 := ((parity64 (base &&& SYN_MASK_0)) <<< (1#64))
  let p2 := ((parity64 (base &&& SYN_MASK_1)) <<< (2#64))
  let p4 := ((parity64 (base &&& SYN_MASK_2)) <<< (4#64))
  let p8 := ((parity64 (base &&& SYN_MASK_3)) <<< (8#64))
  let p16 := ((parity64 (base &&& SYN_MASK_4)) <<< (0x10#64))
  let p32 := ((parity64 (base &&& SYN_MASK_5)) <<< (0x20#64))
  let with_hamming := ((((((base ||| p1) ||| p2) ||| p4) ||| p8) ||| p16) ||| p32)
  let p0 := (parity64 with_hamming)
  (with_hamming ||| p0)

def vault_store_cap (mem : MemState) (slot : Word) (payload : Word) : Option (Unit × MemState) :=
  let mem : MemState := mem.set_ecc_vault slot (secded_encode payload)
  some ((), mem)

def vault_read_and_heal (mem : MemState) (slot : Word) (out_payload : (MemRef MemState Word)) : Option (Word × MemState) :=
  let cw : Word := (mem.ecc_vault slot)
  let syn : Word := (secded_syndrome cw)
  let ov_p : Word := (parity64 cw)
  if ((ov_p == (0#64)) && (syn == (0#64))) = true then
    let mem : MemState := (out_payload).set mem (gather_64_to_57 cw)
    let mem : MemState := mem.set_ecc_stats (0#64) ((mem.ecc_stats (0#64)) + (1#64))
    some (ECC_OK, mem)
  else
    if (ov_p == (1#64)) = true then
      if !((syn < (0x40#64)) = true) then none else
      let healed_cw : Word := (cw ^^^ ((1#64) <<< syn))
      let mem : MemState := mem.set_ecc_vault slot healed_cw
      let mem : MemState := (out_payload).set mem (gather_64_to_57 healed_cw)
      let mem : MemState := mem.set_ecc_stats (1#64) ((mem.ecc_stats (1#64)) + (1#64))
      some (ECC_HEALED_1BIT, mem)
    else
      let mem : MemState := (out_payload).set mem (0#64)
      let mem : MemState := mem.set_ecc_stats (2#64) ((mem.ecc_stats (2#64)) + (1#64))
      some (ECC_FAULT_2BIT, mem)

/- =========================================================================
   Extracted Proof Obligations (`must`, Preconditions, Postconditions, UB-Free)
   ========================================================================= -/

/-- [UB_SHIFT] at 37:21: Shift amount < 64 in 'x >> 32' -/
abbrev parity64_ob_0_Prop : Prop :=
  (((0x20#64) < (0x40#64)) = true)

/-- [UB_SHIFT] at 38:23: Shift amount < 64 in 't0 >> 16' -/
abbrev parity64_ob_1_Prop : Prop :=
  ∀ (x : Word) (t0 : Word),
    ((t0 == (x ^^^ (x >>> (0x20#64)))) = true) → (((0x10#64) < (0x40#64)) = true)

/-- [UB_SHIFT] at 39:23: Shift amount < 64 in 't1 >> 8' -/
abbrev parity64_ob_2_Prop : Prop :=
  ∀ (x : Word) (t0 : Word) (t1 : Word),
    ((t0 == (x ^^^ (x >>> (0x20#64)))) = true) → ((t1 == (t0 ^^^ (t0 >>> (0x10#64)))) = true) → (((8#64) < (0x40#64)) = true)

/-- [UB_SHIFT] at 40:23: Shift amount < 64 in 't2 >> 4' -/
abbrev parity64_ob_3_Prop : Prop :=
  ∀ (x : Word) (t0 : Word) (t1 : Word) (t2 : Word),
    ((t0 == (x ^^^ (x >>> (0x20#64)))) = true) → ((t1 == (t0 ^^^ (t0 >>> (0x10#64)))) = true) → ((t2 == (t1 ^^^ (t1 >>> (8#64)))) = true) → (((4#64) < (0x40#64)) = true)

/-- [UB_SHIFT] at 41:23: Shift amount < 64 in 't3 >> 2' -/
abbrev parity64_ob_4_Prop : Prop :=
  ∀ (x : Word) (t0 : Word) (t1 : Word) (t2 : Word) (t3 : Word),
    ((t0 == (x ^^^ (x >>> (0x20#64)))) = true) → ((t1 == (t0 ^^^ (t0 >>> (0x10#64)))) = true) → ((t2 == (t1 ^^^ (t1 >>> (8#64)))) = true) → ((t3 == (t2 ^^^ (t2 >>> (4#64)))) = true) → (((2#64) < (0x40#64)) = true)

/-- [UB_SHIFT] at 42:23: Shift amount < 64 in 't4 >> 1' -/
abbrev parity64_ob_5_Prop : Prop :=
  ∀ (x : Word) (t0 : Word) (t1 : Word) (t2 : Word) (t3 : Word) (t4 : Word),
    ((t0 == (x ^^^ (x >>> (0x20#64)))) = true) → ((t1 == (t0 ^^^ (t0 >>> (0x10#64)))) = true) → ((t2 == (t1 ^^^ (t1 >>> (8#64)))) = true) → ((t3 == (t2 ^^^ (t2 >>> (4#64)))) = true) → ((t4 == (t3 ^^^ (t3 >>> (2#64)))) = true) → (((1#64) < (0x40#64)) = true)

/-- [RETURN_POSTCOND] at 43:5: Postcondition 'p <= 1' at return -/
abbrev parity64_ob_6_Prop : Prop :=
  ∀ (x : Word) (t0 : Word) (t1 : Word) (t2 : Word) (t3 : Word) (t4 : Word) (t5 : Word),
    ((t0 == (x ^^^ (x >>> (0x20#64)))) = true) → ((t1 == (t0 ^^^ (t0 >>> (0x10#64)))) = true) → ((t2 == (t1 ^^^ (t1 >>> (8#64)))) = true) → ((t3 == (t2 ^^^ (t2 >>> (4#64)))) = true) → ((t4 == (t3 ^^^ (t3 >>> (2#64)))) = true) → ((t5 == (t4 ^^^ (t4 >>> (1#64)))) = true) → (((t5 &&& (1#64)) <= (1#64)) = true)

/-- [UB_SHIFT] at 49:40: Shift amount < 64 in 'parity64(cw & SYN_MASK_1) << 1' -/
abbrev secded_syndrome_ob_0_Prop : Prop :=
  ∀ (cw : Word) (b0 : Word),
    ((b0 == (parity64 (cw &&& SYN_MASK_0))) = true) → ((b0 <= (1#64)) = true) → (((1#64) < (0x40#64)) = true)

/-- [UB_SHIFT] at 50:40: Shift amount < 64 in 'parity64(cw & SYN_MASK_2) << 2' -/
abbrev secded_syndrome_ob_1_Prop : Prop :=
  ∀ (cw : Word) (b0 : Word) (b1 : Word),
    ((b0 == (parity64 (cw &&& SYN_MASK_0))) = true) → ((b0 <= (1#64)) = true) → ((b1 == ((parity64 (cw &&& SYN_MASK_1)) <<< (1#64))) = true) → (((2#64) < (0x40#64)) = true)

/-- [UB_SHIFT] at 51:40: Shift amount < 64 in 'parity64(cw & SYN_MASK_3) << 3' -/
abbrev secded_syndrome_ob_2_Prop : Prop :=
  ∀ (cw : Word) (b0 : Word) (b1 : Word) (b2 : Word),
    ((b0 == (parity64 (cw &&& SYN_MASK_0))) = true) → ((b0 <= (1#64)) = true) → ((b1 == ((parity64 (cw &&& SYN_MASK_1)) <<< (1#64))) = true) → ((b2 == ((parity64 (cw &&& SYN_MASK_2)) <<< (2#64))) = true) → (((3#64) < (0x40#64)) = true)

/-- [UB_SHIFT] at 52:40: Shift amount < 64 in 'parity64(cw & SYN_MASK_4) << 4' -/
abbrev secded_syndrome_ob_3_Prop : Prop :=
  ∀ (cw : Word) (b0 : Word) (b1 : Word) (b2 : Word) (b3 : Word),
    ((b0 == (parity64 (cw &&& SYN_MASK_0))) = true) → ((b0 <= (1#64)) = true) → ((b1 == ((parity64 (cw &&& SYN_MASK_1)) <<< (1#64))) = true) → ((b2 == ((parity64 (cw &&& SYN_MASK_2)) <<< (2#64))) = true) → ((b3 == ((parity64 (cw &&& SYN_MASK_3)) <<< (3#64))) = true) → (((4#64) < (0x40#64)) = true)

/-- [UB_SHIFT] at 53:40: Shift amount < 64 in 'parity64(cw & SYN_MASK_5) << 5' -/
abbrev secded_syndrome_ob_4_Prop : Prop :=
  ∀ (cw : Word) (b0 : Word) (b1 : Word) (b2 : Word) (b3 : Word) (b4 : Word),
    ((b0 == (parity64 (cw &&& SYN_MASK_0))) = true) → ((b0 <= (1#64)) = true) → ((b1 == ((parity64 (cw &&& SYN_MASK_1)) <<< (1#64))) = true) → ((b2 == ((parity64 (cw &&& SYN_MASK_2)) <<< (2#64))) = true) → ((b3 == ((parity64 (cw &&& SYN_MASK_3)) <<< (3#64))) = true) → ((b4 == ((parity64 (cw &&& SYN_MASK_4)) <<< (4#64))) = true) → (((5#64) < (0x40#64)) = true)

/-- [RETURN_POSTCOND] at 55:5: Postcondition 'syn < 64' at return -/
abbrev secded_syndrome_ob_5_Prop : Prop :=
  ∀ (cw : Word) (b0 : Word) (b1 : Word) (b2 : Word) (b3 : Word) (b4 : Word) (b5 : Word) (s : Word),
    ((b0 == (parity64 (cw &&& SYN_MASK_0))) = true) → ((b0 <= (1#64)) = true) → ((b1 == ((parity64 (cw &&& SYN_MASK_1)) <<< (1#64))) = true) → ((b2 == ((parity64 (cw &&& SYN_MASK_2)) <<< (2#64))) = true) → ((b3 == ((parity64 (cw &&& SYN_MASK_3)) <<< (3#64))) = true) → ((b4 == ((parity64 (cw &&& SYN_MASK_4)) <<< (4#64))) = true) → ((b5 == ((parity64 (cw &&& SYN_MASK_5)) <<< (5#64))) = true) → ((s == ((((((b0 ||| b1) ||| b2) ||| b3) ||| b4) ||| b5) &&& (0x3f#64))) = true) → ((s < (0x40#64)) = true)

/-- [UB_SHIFT] at 59:24: Shift amount < 64 in '(d & 0x1) << 3' -/
abbrev scatter_57_to_64_ob_0_Prop : Prop :=
  ∀ (d : Word),
    ((ValidData57 d) = true) → (((3#64) < (0x40#64)) = true)

/-- [UB_SHIFT] at 60:24: Shift amount < 64 in '(d & 0xE) << 4' -/
abbrev scatter_57_to_64_ob_1_Prop : Prop :=
  ∀ (d : Word) (c0 : Word),
    ((ValidData57 d) = true) → ((c0 == ((d &&& (1#64)) <<< (3#64))) = true) → (((4#64) < (0x40#64)) = true)

/-- [UB_SHIFT] at 61:26: Shift amount < 64 in '(d & 0x7F0) << 5' -/
abbrev scatter_57_to_64_ob_2_Prop : Prop :=
  ∀ (d : Word) (c0 : Word) (c1 : Word),
    ((ValidData57 d) = true) → ((c0 == ((d &&& (1#64)) <<< (3#64))) = true) → ((c1 == ((d &&& (14#64)) <<< (4#64))) = true) → (((5#64) < (0x40#64)) = true)

/-- [UB_SHIFT] at 62:30: Shift amount < 64 in '(d & 0x3FFF800) << 6' -/
abbrev scatter_57_to_64_ob_3_Prop : Prop :=
  ∀ (d : Word) (c0 : Word) (c1 : Word) (c2 : Word),
    ((ValidData57 d) = true) → ((c0 == ((d &&& (1#64)) <<< (3#64))) = true) → ((c1 == ((d &&& (14#64)) <<< (4#64))) = true) → ((c2 == ((d &&& (0x7f0#64)) <<< (5#64))) = true) → (((6#64) < (0x40#64)) = true)

/-- [UB_SHIFT] at 63:39: Shift amount < 64 in '(d & 0x01FFFFFFFC000000) << 7' -/
abbrev scatter_57_to_64_ob_4_Prop : Prop :=
  ∀ (d : Word) (c0 : Word) (c1 : Word) (c2 : Word) (c3 : Word),
    ((ValidData57 d) = true) → ((c0 == ((d &&& (1#64)) <<< (3#64))) = true) → ((c1 == ((d &&& (14#64)) <<< (4#64))) = true) → ((c2 == ((d &&& (0x7f0#64)) <<< (5#64))) = true) → ((c3 == ((d &&& (0x3fff800#64)) <<< (6#64))) = true) → (((7#64) < (0x40#64)) = true)

/-- [UB_SHIFT] at 68:18: Shift amount < 64 in 'cw >> 3' -/
abbrev gather_64_to_57_ob_0_Prop : Prop :=
  (((3#64) < (0x40#64)) = true)

/-- [UB_SHIFT] at 69:18: Shift amount < 64 in 'cw >> 4' -/
abbrev gather_64_to_57_ob_1_Prop : Prop :=
  ∀ (cw : Word) (d0 : Word),
    ((d0 == ((cw >>> (3#64)) &&& (1#64))) = true) → (((4#64) < (0x40#64)) = true)

/-- [UB_SHIFT] at 70:18: Shift amount < 64 in 'cw >> 5' -/
abbrev gather_64_to_57_ob_2_Prop : Prop :=
  ∀ (cw : Word) (d0 : Word) (d1 : Word),
    ((d0 == ((cw >>> (3#64)) &&& (1#64))) = true) → ((d1 == ((cw >>> (4#64)) &&& (14#64))) = true) → (((5#64) < (0x40#64)) = true)

/-- [UB_SHIFT] at 71:18: Shift amount < 64 in 'cw >> 6' -/
abbrev gather_64_to_57_ob_3_Prop : Prop :=
  ∀ (cw : Word) (d0 : Word) (d1 : Word) (d2 : Word),
    ((d0 == ((cw >>> (3#64)) &&& (1#64))) = true) → ((d1 == ((cw >>> (4#64)) &&& (14#64))) = true) → ((d2 == ((cw >>> (5#64)) &&& (0x7f0#64))) = true) → (((6#64) < (0x40#64)) = true)

/-- [UB_SHIFT] at 72:18: Shift amount < 64 in 'cw >> 7' -/
abbrev gather_64_to_57_ob_4_Prop : Prop :=
  ∀ (cw : Word) (d0 : Word) (d1 : Word) (d2 : Word) (d3 : Word),
    ((d0 == ((cw >>> (3#64)) &&& (1#64))) = true) → ((d1 == ((cw >>> (4#64)) &&& (14#64))) = true) → ((d2 == ((cw >>> (5#64)) &&& (0x7f0#64))) = true) → ((d3 == ((cw >>> (6#64)) &&& (0x3fff800#64))) = true) → (((7#64) < (0x40#64)) = true)

/-- [RETURN_POSTCOND] at 74:5: Postcondition 'ValidData57(d)' at return -/
abbrev gather_64_to_57_ob_5_Prop : Prop :=
  ∀ (cw : Word) (d0 : Word) (d1 : Word) (d2 : Word) (d3 : Word) (d4 : Word) (out : Word),
    ((d0 == ((cw >>> (3#64)) &&& (1#64))) = true) → ((d1 == ((cw >>> (4#64)) &&& (14#64))) = true) → ((d2 == ((cw >>> (5#64)) &&& (0x7f0#64))) = true) → ((d3 == ((cw >>> (6#64)) &&& (0x3fff800#64))) = true) → ((d4 == ((cw >>> (7#64)) &&& (0x1fffffffc000000#64))) = true) → ((out == (((((d0 ||| d1) ||| d2) ||| d3) ||| d4) &&& MAX_DATA57)) = true) → ((ValidData57 out) = true)

/-- [CALL_PRECOND] at 78:32: Precondition 'ValidData57(d)' for call to 'scatter_57_to_64' -/
abbrev secded_encode_ob_0_Prop : Prop :=
  ∀ (payload : Word),
    ((ValidData57 payload) = true) → ((ValidData57 payload) = true)

/-- [UB_SHIFT] at 79:42: Shift amount < 64 in 'parity64(base & SYN_MASK_0) << 1' -/
abbrev secded_encode_ob_1_Prop : Prop :=
  ∀ (payload : Word) (base : Word),
    ((ValidData57 payload) = true) → ((base == (scatter_57_to_64 payload)) = true) → (((1#64) < (0x40#64)) = true)

/-- [UB_SHIFT] at 80:42: Shift amount < 64 in 'parity64(base & SYN_MASK_1) << 2' -/
abbrev secded_encode_ob_2_Prop : Prop :=
  ∀ (payload : Word) (base : Word) (p1 : Word),
    ((ValidData57 payload) = true) → ((base == (scatter_57_to_64 payload)) = true) → ((p1 == ((parity64 (base &&& SYN_MASK_0)) <<< (1#64))) = true) → (((2#64) < (0x40#64)) = true)

/-- [UB_SHIFT] at 81:42: Shift amount < 64 in 'parity64(base & SYN_MASK_2) << 4' -/
abbrev secded_encode_ob_3_Prop : Prop :=
  ∀ (payload : Word) (base : Word) (p1 : Word) (p2 : Word),
    ((ValidData57 payload) = true) → ((base == (scatter_57_to_64 payload)) = true) → ((p1 == ((parity64 (base &&& SYN_MASK_0)) <<< (1#64))) = true) → ((p2 == ((parity64 (base &&& SYN_MASK_1)) <<< (2#64))) = true) → (((4#64) < (0x40#64)) = true)

/-- [UB_SHIFT] at 82:42: Shift amount < 64 in 'parity64(base & SYN_MASK_3) << 8' -/
abbrev secded_encode_ob_4_Prop : Prop :=
  ∀ (payload : Word) (base : Word) (p1 : Word) (p2 : Word) (p4 : Word),
    ((ValidData57 payload) = true) → ((base == (scatter_57_to_64 payload)) = true) → ((p1 == ((parity64 (base &&& SYN_MASK_0)) <<< (1#64))) = true) → ((p2 == ((parity64 (base &&& SYN_MASK_1)) <<< (2#64))) = true) → ((p4 == ((parity64 (base &&& SYN_MASK_2)) <<< (4#64))) = true) → (((8#64) < (0x40#64)) = true)

/-- [UB_SHIFT] at 83:43: Shift amount < 64 in 'parity64(base & SYN_MASK_4) << 16' -/
abbrev secded_encode_ob_5_Prop : Prop :=
  ∀ (payload : Word) (base : Word) (p1 : Word) (p2 : Word) (p4 : Word) (p8 : Word),
    ((ValidData57 payload) = true) → ((base == (scatter_57_to_64 payload)) = true) → ((p1 == ((parity64 (base &&& SYN_MASK_0)) <<< (1#64))) = true) → ((p2 == ((parity64 (base &&& SYN_MASK_1)) <<< (2#64))) = true) → ((p4 == ((parity64 (base &&& SYN_MASK_2)) <<< (4#64))) = true) → ((p8 == ((parity64 (base &&& SYN_MASK_3)) <<< (8#64))) = true) → (((0x10#64) < (0x40#64)) = true)

/-- [UB_SHIFT] at 84:43: Shift amount < 64 in 'parity64(base & SYN_MASK_5) << 32' -/
abbrev secded_encode_ob_6_Prop : Prop :=
  ∀ (payload : Word) (base : Word) (p1 : Word) (p2 : Word) (p4 : Word) (p8 : Word) (p16 : Word),
    ((ValidData57 payload) = true) → ((base == (scatter_57_to_64 payload)) = true) → ((p1 == ((parity64 (base &&& SYN_MASK_0)) <<< (1#64))) = true) → ((p2 == ((parity64 (base &&& SYN_MASK_1)) <<< (2#64))) = true) → ((p4 == ((parity64 (base &&& SYN_MASK_2)) <<< (4#64))) = true) → ((p8 == ((parity64 (base &&& SYN_MASK_3)) <<< (8#64))) = true) → ((p16 == ((parity64 (base &&& SYN_MASK_4)) <<< (0x10#64))) = true) → (((0x20#64) < (0x40#64)) = true)

/-- [CALL_PRECOND] at 92:36: Precondition 'ValidData57(payload)' for call to 'secded_encode' -/
abbrev vault_store_cap_ob_0_Prop : Prop :=
  ∀ (slot : Word) (payload : Word),
    ((ValidVaultSlot slot) = true) → ((ValidData57 payload) = true) → ((ValidData57 payload) = true)

/-- [UB_BOUNDS] at 92:14: Index in bounds 'slot < 16' for 'ecc_vault' -/
abbrev vault_store_cap_ob_1_Prop : Prop :=
  ∀ (slot : Word) (payload : Word),
    ((ValidVaultSlot slot) = true) → ((ValidData57 payload) = true) → ((slot < (0x10#64)) = true)

/-- [UB_BOUNDS] at 96:23: Index in bounds 'slot < 16' for 'ecc_vault' -/
abbrev vault_read_and_heal_ob_0_Prop : Prop :=
  ∀ (slot : Word),
    ((ValidVaultSlot slot) = true) → ((slot < (0x10#64)) = true)

/-- [UB_BOUNDS] at 102:33: Index in bounds '0 < 3' for 'ecc_stats' -/
abbrev vault_read_and_heal_ob_1_Prop : Prop :=
  ∀ (slot : Word) (out_payload : Word) (cw : Word) (syn : Word) (ov_p : Word),
    ((ValidVaultSlot slot) = true) → ((syn == (secded_syndrome cw)) = true) → ((syn < (0x40#64)) = true) → ((ov_p == (parity64 cw)) = true) → ((ov_p <= (1#64)) = true) → (((ov_p == (0#64)) && (syn == (0#64))) = true) → ((out_payload == (gather_64_to_57 cw)) = true) → (((0#64) < (3#64)) = true)

/-- [UB_BOUNDS] at 102:18: Index in bounds '0 < 3' for 'ecc_stats' -/
abbrev vault_read_and_heal_ob_2_Prop : Prop :=
  ∀ (slot : Word) (out_payload : Word) (cw : Word) (syn : Word) (ov_p : Word),
    ((ValidVaultSlot slot) = true) → ((syn == (secded_syndrome cw)) = true) → ((syn < (0x40#64)) = true) → ((ov_p == (parity64 cw)) = true) → ((ov_p <= (1#64)) = true) → (((ov_p == (0#64)) && (syn == (0#64))) = true) → ((out_payload == (gather_64_to_57 cw)) = true) → (((0#64) < (3#64)) = true)

/-- [INTERNAL_MUST] at 109:9: Assertion 'must(syn < 64)' -/
abbrev vault_read_and_heal_ob_3_Prop : Prop :=
  ∀ (mem : MemState) (slot : Word) (cw : Word) (syn : Word) (ov_p : Word),
    ((ValidVaultSlot slot) = true) → ((cw == (mem.ecc_vault slot)) = true) → ((syn == (secded_syndrome cw)) = true) → ((syn < (0x40#64)) = true) → ((ov_p == (parity64 cw)) = true) → ((ov_p <= (1#64)) = true) → ((!((ov_p == (0#64)) && (syn == (0#64)))) = true) → ((ov_p == (1#64)) = true) → ((syn < (0x40#64)) = true)

/-- [UB_SHIFT] at 110:33: Shift amount < 64 in '1 << syn' -/
abbrev vault_read_and_heal_ob_4_Prop : Prop :=
  ∀ (mem : MemState) (slot : Word) (cw : Word) (syn : Word) (ov_p : Word),
    ((ValidVaultSlot slot) = true) → ((cw == (mem.ecc_vault slot)) = true) → ((syn == (secded_syndrome cw)) = true) → ((syn < (0x40#64)) = true) → ((ov_p == (parity64 cw)) = true) → ((ov_p <= (1#64)) = true) → ((!((ov_p == (0#64)) && (syn == (0#64)))) = true) → ((ov_p == (1#64)) = true) → ((syn < (0x40#64)) = true) → ((syn < (0x40#64)) = true)

/-- [UB_BOUNDS] at 111:18: Index in bounds 'slot < 16' for 'ecc_vault' -/
abbrev vault_read_and_heal_ob_5_Prop : Prop :=
  ∀ (mem : MemState) (slot : Word) (cw : Word) (syn : Word) (ov_p : Word) (healed_cw : Word),
    ((ValidVaultSlot slot) = true) → ((cw == (mem.ecc_vault slot)) = true) → ((syn == (secded_syndrome cw)) = true) → ((syn < (0x40#64)) = true) → ((ov_p == (parity64 cw)) = true) → ((ov_p <= (1#64)) = true) → ((!((ov_p == (0#64)) && (syn == (0#64)))) = true) → ((ov_p == (1#64)) = true) → ((syn < (0x40#64)) = true) → ((healed_cw == (cw ^^^ ((1#64) <<< syn))) = true) → ((slot < (0x10#64)) = true)

/-- [UB_BOUNDS] at 113:33: Index in bounds '1 < 3' for 'ecc_stats' -/
abbrev vault_read_and_heal_ob_6_Prop : Prop :=
  ∀ (slot : Word) (out_payload : Word) (cw : Word) (syn : Word) (ov_p : Word) (healed_cw : Word),
    ((ValidVaultSlot slot) = true) → ((syn == (secded_syndrome cw)) = true) → ((syn < (0x40#64)) = true) → ((ov_p == (parity64 cw)) = true) → ((ov_p <= (1#64)) = true) → ((!((ov_p == (0#64)) && (syn == (0#64)))) = true) → ((ov_p == (1#64)) = true) → ((syn < (0x40#64)) = true) → ((healed_cw == (cw ^^^ ((1#64) <<< syn))) = true) → ((out_payload == (gather_64_to_57 healed_cw)) = true) → (((1#64) < (3#64)) = true)

/-- [UB_BOUNDS] at 113:18: Index in bounds '1 < 3' for 'ecc_stats' -/
abbrev vault_read_and_heal_ob_7_Prop : Prop :=
  ∀ (slot : Word) (out_payload : Word) (cw : Word) (syn : Word) (ov_p : Word) (healed_cw : Word),
    ((ValidVaultSlot slot) = true) → ((syn == (secded_syndrome cw)) = true) → ((syn < (0x40#64)) = true) → ((ov_p == (parity64 cw)) = true) → ((ov_p <= (1#64)) = true) → ((!((ov_p == (0#64)) && (syn == (0#64)))) = true) → ((ov_p == (1#64)) = true) → ((syn < (0x40#64)) = true) → ((healed_cw == (cw ^^^ ((1#64) <<< syn))) = true) → ((out_payload == (gather_64_to_57 healed_cw)) = true) → (((1#64) < (3#64)) = true)

/-- [UB_BOUNDS] at 119:29: Index in bounds '2 < 3' for 'ecc_stats' -/
abbrev vault_read_and_heal_ob_8_Prop : Prop :=
  ∀ (slot : Word) (out_payload : Word) (cw : Word) (syn : Word) (ov_p : Word),
    ((ValidVaultSlot slot) = true) → ((syn == (secded_syndrome cw)) = true) → ((syn < (0x40#64)) = true) → ((ov_p == (parity64 cw)) = true) → ((ov_p <= (1#64)) = true) → ((!((ov_p == (0#64)) && (syn == (0#64)))) = true) → ((!(ov_p == (1#64))) = true) → ((out_payload == (0#64)) = true) → (((2#64) < (3#64)) = true)

/-- [UB_BOUNDS] at 119:14: Index in bounds '2 < 3' for 'ecc_stats' -/
abbrev vault_read_and_heal_ob_9_Prop : Prop :=
  ∀ (slot : Word) (out_payload : Word) (cw : Word) (syn : Word) (ov_p : Word),
    ((ValidVaultSlot slot) = true) → ((syn == (secded_syndrome cw)) = true) → ((syn < (0x40#64)) = true) → ((ov_p == (parity64 cw)) = true) → ((ov_p <= (1#64)) = true) → ((!((ov_p == (0#64)) && (syn == (0#64)))) = true) → ((!(ov_p == (1#64))) = true) → ((out_payload == (0#64)) = true) → (((2#64) < (3#64)) = true)

/-- Complete module proof gate: every obligation must be inhabited without `sorry`. -/
structure ProofSuite : Prop where
  parity64_ob_0_holds : parity64_ob_0_Prop
  parity64_ob_1_holds : parity64_ob_1_Prop
  parity64_ob_2_holds : parity64_ob_2_Prop
  parity64_ob_3_holds : parity64_ob_3_Prop
  parity64_ob_4_holds : parity64_ob_4_Prop
  parity64_ob_5_holds : parity64_ob_5_Prop
  parity64_ob_6_holds : parity64_ob_6_Prop
  secded_syndrome_ob_0_holds : secded_syndrome_ob_0_Prop
  secded_syndrome_ob_1_holds : secded_syndrome_ob_1_Prop
  secded_syndrome_ob_2_holds : secded_syndrome_ob_2_Prop
  secded_syndrome_ob_3_holds : secded_syndrome_ob_3_Prop
  secded_syndrome_ob_4_holds : secded_syndrome_ob_4_Prop
  secded_syndrome_ob_5_holds : secded_syndrome_ob_5_Prop
  scatter_57_to_64_ob_0_holds : scatter_57_to_64_ob_0_Prop
  scatter_57_to_64_ob_1_holds : scatter_57_to_64_ob_1_Prop
  scatter_57_to_64_ob_2_holds : scatter_57_to_64_ob_2_Prop
  scatter_57_to_64_ob_3_holds : scatter_57_to_64_ob_3_Prop
  scatter_57_to_64_ob_4_holds : scatter_57_to_64_ob_4_Prop
  gather_64_to_57_ob_0_holds : gather_64_to_57_ob_0_Prop
  gather_64_to_57_ob_1_holds : gather_64_to_57_ob_1_Prop
  gather_64_to_57_ob_2_holds : gather_64_to_57_ob_2_Prop
  gather_64_to_57_ob_3_holds : gather_64_to_57_ob_3_Prop
  gather_64_to_57_ob_4_holds : gather_64_to_57_ob_4_Prop
  gather_64_to_57_ob_5_holds : gather_64_to_57_ob_5_Prop
  secded_encode_ob_0_holds : secded_encode_ob_0_Prop
  secded_encode_ob_1_holds : secded_encode_ob_1_Prop
  secded_encode_ob_2_holds : secded_encode_ob_2_Prop
  secded_encode_ob_3_holds : secded_encode_ob_3_Prop
  secded_encode_ob_4_holds : secded_encode_ob_4_Prop
  secded_encode_ob_5_holds : secded_encode_ob_5_Prop
  secded_encode_ob_6_holds : secded_encode_ob_6_Prop
  vault_store_cap_ob_0_holds : vault_store_cap_ob_0_Prop
  vault_store_cap_ob_1_holds : vault_store_cap_ob_1_Prop
  vault_read_and_heal_ob_0_holds : vault_read_and_heal_ob_0_Prop
  vault_read_and_heal_ob_1_holds : vault_read_and_heal_ob_1_Prop
  vault_read_and_heal_ob_2_holds : vault_read_and_heal_ob_2_Prop
  vault_read_and_heal_ob_3_holds : vault_read_and_heal_ob_3_Prop
  vault_read_and_heal_ob_4_holds : vault_read_and_heal_ob_4_Prop
  vault_read_and_heal_ob_5_holds : vault_read_and_heal_ob_5_Prop
  vault_read_and_heal_ob_6_holds : vault_read_and_heal_ob_6_Prop
  vault_read_and_heal_ob_7_holds : vault_read_and_heal_ob_7_Prop
  vault_read_and_heal_ob_8_holds : vault_read_and_heal_ob_8_Prop
  vault_read_and_heal_ob_9_holds : vault_read_and_heal_ob_9_Prop

end SecdedEcc
