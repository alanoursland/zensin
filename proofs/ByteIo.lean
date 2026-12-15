import Std.Tactic.BVDecide
import Gen.ByteIo

namespace Proofs.ByteIo
open Gen.ByteIo

/-- A successful byte write updates exactly one physical cell inside the packet.
    The byte can be read back through the read-only projection of the same view. -/
theorem packet_write_isolated (m : MemState) (off len i v : Word)
    (hOff : off < 256) (hLen : len ≤ 256 - off) (hi : i < len) (hv : v < 256) :
    let view := MemState.slice_packet off len
    off + i < 256 ∧ ∃ m',
      view.set m i v = some m' ∧
      view.get m' i = some v ∧
      ∀ j, j ≠ off + i → m'.packet j = m.packet j := by
  have mask : v &&& 255#64 = v := by bv_decide
  refine ⟨by bv_decide, m.set_packet (off + i) v, ?_, ?_, ?_⟩
  · simp [MemState.slice_packet, hi]
    exact hv
  · simp [MemState.slice_packet, hi, mask]
  · intro j hj
    simp [hj]

/-- Even a short receive exposes only its returned prefix to the transmit hook.
    The sender may itself perform a partial transfer. -/
theorem echo_short_transfer (ext : ExtEnv) (m : MemState) (off count : Word)
    (hReceive : ∀ s b n, (ext.receive s b n).1 ≤ n)
    (hTransmit : ∀ s b n, (ext.transmit s b n).1 ≤ n) :
    let rx := ext.receive m (MemState.slice_packet off count) count
    let src := (MemState.slice_packet off rx.1).toByteSlice
    let tx := ext.transmit rx.2 src rx.1
    echo ext m off count = some tx ∧ tx.1 ≤ rx.1 ∧ rx.1 ≤ count ∧
      ∀ i, rx.1 ≤ i → src.get rx.2 i = none := by
  refine ⟨rfl, hTransmit _ _ _, hReceive _ _ _, ?_⟩
  intro i hi
  simpa [MemState.slice_packet] using hi

end Proofs.ByteIo
