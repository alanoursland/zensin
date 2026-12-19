/- Deflate.Progress: decoding steps never add bits to the input, and some always remove at
   least one. The decoder's loops recur on the bits that remain, and these facts are how Lean
   sees that they end.

   Copyright (c) 2026 Alan Oursland. MIT License, see LICENSE at the repository root.
   See specs/Deflate/README.md. -/
import Deflate.Huffman

namespace Deflate

/-- A decoding step that never adds bits to the input. -/
def Reads {α : Type} (d : Decoder α) : Prop :=
  ∀ r a r', d.run r = .ok (a, r') → r'.bits.length ≤ r.bits.length

/-- A decoding step that always reads at least one bit, when it succeeds. -/
def ReadsSome {α : Type} (d : Decoder α) : Prop :=
  ∀ r a r', d.run r = .ok (a, r') → r'.bits.length < r.bits.length

theorem run_bind {α β : Type} (x : Decoder α) (f : α → Decoder β) (r : Reader) :
    (x >>= f).run r =
      match x.run r with
      | .ok (a, r') => (f a).run r'
      | .error e => .error e := by
  simp only [StateT.run_bind]
  cases x.run r <;> rfl

theorem ReadsSome.reads {α : Type} {d : Decoder α} (h : ReadsSome d) : Reads d :=
  fun r a r' hr => Nat.le_of_lt (h r a r' hr)

theorem Reads.pure {α : Type} (a : α) : Reads (Pure.pure a : Decoder α) := by
  intro r b r' h
  simp only [StateT.run_pure] at h
  cases h; exact Nat.le_refl _

theorem Reads.fail {α : Type} (e : Error) : Reads (Deflate.fail e : Decoder α) := by
  intro r b r' h; cases h

theorem Reads.bind {α β : Type} {x : Decoder α} {f : α → Decoder β} (hx : Reads x)
    (hf : ∀ a, Reads (f a)) : Reads (x >>= f) := by
  intro r b r' h
  rw [run_bind] at h
  split at h
  · rename_i a r₁ h₁
    exact Nat.le_trans (hf a r₁ b r' h) (hx r a r₁ h₁)
  · cases h

theorem ReadsSome.bind {α β : Type} {x : Decoder α} {f : α → Decoder β} (hx : ReadsSome x)
    (hf : ∀ a, Reads (f a)) : ReadsSome (x >>= f) := by
  intro r b r' h
  rw [run_bind] at h
  split at h
  · rename_i a r₁ h₁
    exact Nat.lt_of_le_of_lt (hf a r₁ b r' h) (hx r a r₁ h₁)
  · cases h

theorem readBit_readsSome : ReadsSome readBit := by
  intro r b r' h
  simp only [readBit, run_bind, StateT.run_get, Deflate.fail] at h
  obtain ⟨bits, pos⟩ := r
  cases bits with
  | nil => cases h
  | cons x xs =>
    simp at h
    obtain ⟨-, rfl⟩ := h
    simp

theorem readBits_reads : ∀ n, Reads (readBits n)
  | 0 => Reads.pure _
  | n + 1 => by
    unfold readBits
    exact readBit_readsSome.reads.bind fun _ => (readBits_reads n).bind fun _ => Reads.pure _

theorem readBits_readsSome (n : Nat) : ReadsSome (readBits (n + 1)) := by
  unfold readBits
  exact readBit_readsSome.bind fun _ => (readBits_reads n).bind fun _ => Reads.pure _

theorem skipToByte_reads : Reads skipToByte := by
  intro r a r' h
  simp only [skipToByte, StateT.run_modify] at h
  cases h
  simp

/-- `decodeFrom` reads at least one bit, and no more bits than there are. -/
theorem decodeFrom_length (c : Code) :
    ∀ (bits : List Bool) (len code s n : Nat), decodeFrom c len code bits = .ok (s, n) →
      len < n ∧ n ≤ len + bits.length
  | [], len, code, s, n, h => by unfold decodeFrom at h; split at h <;> cases h
  | b :: rest, len, code, s, n, h => by
    unfold decodeFrom at h
    split at h
    · cases h
    · simp only at h
      split at h
      · cases h; simp
      · have := decodeFrom_length c rest _ _ s n h
        simp; omega

theorem decodeSymbol_readsSome (c : Code) : ReadsSome (decodeSymbol c) := by
  intro r a r' h
  cases hd : decodeFrom c 0 0 r.bits with
  | error e =>
    simp [decodeSymbol, hd, StateT.run_get, Deflate.fail] at h
    cases h
  | ok p =>
    obtain ⟨s, n⟩ := p
    simp [decodeSymbol, hd, StateT.run_get] at h
    obtain ⟨-, rfl⟩ := h
    have := decodeFrom_length c r.bits 0 0 _ n hd
    simp; omega

end Deflate
