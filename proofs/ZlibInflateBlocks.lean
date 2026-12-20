/- `blocks` in examples/zlib_inflate.zs decodes the blocks of a DEFLATE stream as
   `Deflate.blocks` does (RFC 1951 §3.2.3).

   Copyright (c) 2026 Alan Oursland. MIT License, see LICENSE at the repository root. -/
import ZlibInflateDynamic

namespace Proofs.ZlibInflate

open Gen.ZlibInflate Deflate Deflate.Proofs Deflate.Relation

/-! ## The specification, unfolded -/

theorem readBytes_grows : ∀ (n : Nat) (out : Array UInt8) (r : Reader) o r',
    (readBytes out n).run r = .ok (o, r') → out.size ≤ o.size
  | 0, out, r, o, r', h => by
    simp only [readBytes, Pure.pure, StateT.pure, Except.pure, StateT.run, Except.ok.injEq,
      Prod.mk.injEq] at h
    rw [h.1]; exact Nat.le_refl _
  | n + 1, out, r, o, r', h => by
    simp only [readBytes, run_bind] at h
    split at h
    · have := readBytes_grows n _ _ o r' h
      simp at this; omega
    · cases h

theorem storedBlock_grows {out o : Array UInt8} {r r' : Reader}
    (h : (storedBlock out).run r = .ok (o, r')) : out.size ≤ o.size := by
  rw [storedBlock_eq] at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · exact readBytes_grows _ _ _ _ _ h

theorem blockData_grows {out o : Array UInt8} {bt : Nat} {r r' : Reader}
    (h : (blockData huffman out bt).run r = .ok (o, r')) : out.size ≤ o.size := by
  unfold blockData at h
  split at h
  · exact storedBlock_grows h
  · exact compressedData_grows _ _ _ out r o r' (Nat.le_refl _) h
  · rw [run_bind] at h
    split at h
    · exact compressedData_grows _ _ _ out _ o r' (Nat.le_refl _) h
    · cases h
  · cases h

theorem block_run (out : Array UInt8) (r : Reader) :
    (block huffman out).run r =
      match (readBits 1).run r with
      | .error e => .error e
      | .ok (fin, r₁) =>
        match (readBits 2).run r₁ with
        | .error e => .error e
        | .ok (bt, r₂) =>
          match (blockData huffman out bt).run r₂ with
          | .error e => .error e
          | .ok (o, r₃) => .ok ((fin == 1, o), r₃) := by
  simp only [block, run_bind]
  cases (readBits 1).run r with
  | error e => rfl
  | ok p =>
    obtain ⟨fin, r₁⟩ := p
    simp only
    cases (readBits 2).run r₁ with
    | error e => rfl
    | ok q =>
      obtain ⟨bt, r₂⟩ := q
      simp only
      cases (blockData huffman out bt).run r₂ with
      | error e => rfl
      | ok t => obtain ⟨o, r₃⟩ := t; rfl

theorem blocks_eq (out : Array UInt8) (r : Reader) :
    Deflate.blocks huffman out r =
      match (block huffman out).run r with
      | .error e => .error e
      | .ok ((final, out'), r') => if final then .ok (out', r') else Deflate.blocks huffman out' r' := by
  rw [Deflate.blocks]
  split <;> rename_i h <;> simp only [h]

theorem blocks_grows : ∀ n (out : Array UInt8) (r : Reader) o r', r.bits.length ≤ n →
    Deflate.blocks huffman out r = .ok (o, r') → out.size ≤ o.size := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro out r o r' hn h
  rw [blocks_eq] at h
  split at h
  · cases h
  · rename_i final out' r₁ h₁
    have hlt := block_readsSome huffman out r _ r₁ h₁
    have hg : out.size ≤ out'.size := by
      rw [block_run] at h₁
      split at h₁
      · cases h₁
      · split at h₁
        · cases h₁
        · split at h₁
          · cases h₁
          · rename_i o' r₃ hd
            simp only [Except.ok.injEq, Prod.mk.injEq] at h₁
            rw [← h₁.1.2]; exact blockData_grows hd
    split at h
    · simp only [Except.ok.injEq, Prod.mk.injEq] at h; rw [← h.1]; exact hg
    · have := ih r₁.bits.length (by omega) out' r₁ o r' (Nat.le_refl _) h; omega

/-! ## The loop -/

/-- The code agrees with the specification, up to the output cap: when the specification
    accepts with output that fits, the code accepts with the same output and position; in every
    other case it rejects. -/
def Agr (inp : List UInt8) (base : Nat) (S : Word → Word)
    (spec : Except Error (Array UInt8 × Reader))
    (V : Option (ExecStep (Word × MemState) MemState)) : Prop :=
  (∀ o r', spec = .ok (o, r') →
    (o.size ≤ 2 ^ 23 → ∃ m', V = some (.done (0#64, m')) ∧ Reading m' inp base r' ∧ OutIs m' o ∧
      m'.out_start = S) ∧
    (2 ^ 23 < o.size → ∃ m', V = some (.done (ERR, m')) ∧ Full m')) ∧
  (∀ e, spec = .error e → ∃ m', V = some (.done (ERR, m')))

/-- A block whose output is already past the cap: whatever follows, the code is right to
    reject. -/
theorem agr_big {inp : List UInt8} {base fin : Nat} {S : Word → Word} {o : Array UInt8} {r₃ : Reader}
    {V : Option (ExecStep (Word × MemState) MemState)} (hbig : 2 ^ 23 < o.size) {m' : MemState}
    (hV : V = some (.done (ERR, m'))) (hF : Full m') :
    Agr inp base S (if (fin == 1) = true then .ok (o, r₃) else Deflate.blocks huffman o r₃) V := by
  refine ⟨fun o' r' h => ⟨fun ho => ?_, fun _ => ⟨m', hV, hF⟩⟩, fun _ _ => ⟨m', hV⟩⟩
  split at h
  · simp only [Except.ok.injEq, Prod.mk.injEq] at h; rw [← h.1] at ho; omega
  · have := blocks_grows _ o r₃ o' r' (Nat.le_refl _) h; omega

/-- A block that the code decoded: the stream ends if it was the final block, and goes on
    otherwise. -/
theorem agr_tail {inp : List UInt8} {base fin : Nat} {o : Array UInt8} {r₃ : Reader}
    {m₃ : MemState} {S : Word → Word} (hR : Reading m₃ inp base r₃) (hO : OutIs m₃ o)
    (hS : m₃.out_start = S)
    {V : Option (ExecStep (Word × MemState) MemState)}
    (h1 : fin = 1 → V = some (.done (0#64, m₃)))
    (h0 : fin ≠ 1 → Agr inp base S (Deflate.blocks huffman o r₃) V) :
    Agr inp base S (if (fin == 1) = true then .ok (o, r₃) else Deflate.blocks huffman o r₃) V := by
  by_cases hf : fin = 1
  · subst hf
    simp only [beq_self_eq_true, ite_true]
    refine ⟨fun o' r' h => ?_, fun e h => (nomatch h)⟩
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨fun _ => ⟨m₃, h1 rfl, hR, hO, hS⟩, fun hb => absurd hO.cap (by omega)⟩
  · have : (fin == 1) = false := by simp [hf]
    simp only [this, Bool.false_eq_true, ite_false]
    exact h0 hf

theorem blocks_loop {inp : List UInt8} {base : Nat} {S : Word → Word} (hb8 : base % 8 = 0) :
    ∀ n (r : Reader) (out : Array UInt8) (m : MemState) (fuel : Nat),
    r.bits.length ≤ n → r.bits.length + 70000 < fuel → Reading m inp base r → OutIs m out →
    m.out_start = S → Agr inp base S (Deflate.blocks huffman out r) (Gen.ZlibInflate.blocks.__loop_0 fuel m) := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro r out m fuel hn hf hR hO hS
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
  rw [Gen.ZlibInflate.blocks.__loop_0.eq_2, blocks_eq, block_run]
  simp only [ite_true]
  cases h1 : (readBits 1).run r with
  | error e =>
    rw [show (1#64) = w 1 from rfl, read_bits_fail hR (by decide) (show 1 < f by omega) h1]
    simp only [beq_self_eq_true, ite_true]
    exact ⟨fun _ _ h => (nomatch h), fun _ _ => ⟨_, rfl⟩⟩
  | ok p =>
  obtain ⟨fin, r₁⟩ := p
  obtain ⟨hrb1, hR₁⟩ := read_bits_ok hR (by decide) (show 1 < f by omega) h1
  have hfin := readBits_lt h1
  have hr₁ := readBits_readsSome 0 r fin r₁ h1
  simp only [show (1#64) = w 1 from rfl, hrb1, ne_ERR (show fin < 2 ^ 63 by omega),
    Bool.false_eq_true, ite_false]
  cases h2 : (readBits 2).run r₁ with
  | error e =>
    rw [show (2#64) = w 2 from rfl, read_bits_fail hR₁ (by decide) (show 2 < f by omega) h2]
    simp only [beq_self_eq_true, ite_true]
    exact ⟨fun _ _ h => (nomatch h), fun _ _ => ⟨_, rfl⟩⟩
  | ok p =>
  obtain ⟨bt, r₂⟩ := p
  obtain ⟨hrb2, hR₂⟩ := read_bits_ok hR₁ (by decide) (show 2 < f by omega) h2
  have hbt := readBits_lt h2
  have hr₂ := readBits_reads 2 r₁ bt r₂ h2
  simp only [show (2#64) = w 2 from rfl, hrb2, ne_ERR (show bt < 2 ^ 63 by omega),
    Bool.false_eq_true, ite_false]
  have hO₂ : OutIs ((m.set_bitpos 0#64 (w (base + r₁.pos))).set_bitpos 0#64 (w (base + r₂.pos))) out :=
    hO.of_eq rfl rfl
  rcases (by omega : bt = 0 ∨ bt = 1 ∨ bt = 2 ∨ bt = 3) with rfl | rfl | rfl | rfl
  · -- stored
    simp only [show (w 0 == 0#64) = true from rfl, ite_true]
    rw [show blockData huffman out 0 = storedBlock out from rfl]
    cases hs : (storedBlock out).run r₂ with
    | error e =>
      obtain ⟨m', hm'⟩ := (stored_spec hb8 hR₂ hO₂ (fuel := f) (by omega)).2 e hs
      simp only [hm', beq_self_eq_true, ite_true, bne_self_eq_false, Bool.false_eq_true, ite_false]
      exact ⟨fun _ _ h => (nomatch h), fun _ _ => ⟨_, rfl⟩⟩
    | ok q =>
      obtain ⟨o, r₃⟩ := q
      have hr₃ : r₃.bits.length ≤ r₂.bits.length := storedBlock_reads out r₂ o r₃ hs
      simp only
      by_cases hcap : o.size ≤ 2 ^ 23
      · obtain ⟨m₃, hst, hR₃, hO₃, hk₃⟩ := ((stored_spec hb8 hR₂ hO₂ (fuel := f) (by omega)).1 o r₃ hs).1 hcap
        simp only [hst, ne_ERR (show 0 < 2 ^ 63 by omega), show (0#64) = w 0 from rfl,
          Bool.false_eq_true, ite_false]
        by_cases hf1 : fin = 1
        · subst hf1
          simp only [beq_self_eq_true, ite_true]
          exact agr_tail hR₃ hO₃ (hk₃.out_start.trans hS) (fun _ => rfl) (fun h => absurd rfl h)
        · have hb : (w fin == w 1) = false := by rw [w_beq (by omega) (by omega)]; simp [hf1]
          simp only [hb, Bool.false_eq_true, ite_false]
          exact agr_tail hR₃ hO₃ (hk₃.out_start.trans hS) (fun h => absurd h hf1)
            (fun _ => ih r₃.bits.length (by omega) r₃ o _ f (Nat.le_refl _) (by omega) hR₃ hO₃ (hk₃.out_start.trans hS))
      · obtain ⟨m₃, hst, hF₃⟩ := ((stored_spec hb8 hR₂ hO₂ (fuel := f) (by omega)).1 o r₃ hs).2 (by omega)
        simp only [hst, beq_self_eq_true, ite_true]
        exact agr_big (by omega) rfl hF₃
  · -- fixed
    simp only [show (w 1 == 0#64) = false from rfl, beq_self_eq_true, Bool.false_eq_true,
      ite_false, ite_true]
    rw [show blockData huffman out 1 = compressedData huffman (Code.ofLens fixedLiteralLengths)
      (Code.ofLens fixedDistanceLengths) out from rfl]
    obtain ⟨m₄, hfx, hT0, hT1, hk⟩ := fixed_spec ((m.set_bitpos 0#64 (w (base + r₁.pos))).set_bitpos
      0#64 (w (base + r₂.pos))) (fuel := f) (by omega)
    simp only [hfx]
    have hcA : CodesAt m₄ inp base r₂ out fixedLiteralLengths fixedDistanceLengths S :=
      ⟨hR₂.of_io hk, hO₂.of_io hk, hT0, hT1, hk.out_start.trans hS⟩
    cases hs : StateT.run (compressedData huffman (Code.ofLens fixedLiteralLengths) (Code.ofLens fixedDistanceLengths) out) r₂ with
    | error e =>
      obtain ⟨m', hm'⟩ := (codes_spec usable_fixedLit usable_fixedDist (fuel := f) (by omega) hcA).2 e hs
      simp only [hm', beq_self_eq_true, ite_true, bne_self_eq_false, Bool.false_eq_true, ite_false]
      exact ⟨fun _ _ h => (nomatch h), fun _ _ => ⟨_, rfl⟩⟩
    | ok q =>
      obtain ⟨o, r₃⟩ := q
      have hr₃ : r₃.bits.length ≤ r₂.bits.length := compressedData_reads huffman _ _ out r₂ o r₃ hs
      simp only
      by_cases hcap : o.size ≤ 2 ^ 23
      · obtain ⟨m₃, hst, hc₃⟩ := ((codes_spec usable_fixedLit usable_fixedDist (fuel := f) (by omega) hcA).1 o r₃ hs).1 hcap
        simp only [hst, ne_ERR (show 0 < 2 ^ 63 by omega), show (0#64) = w 0 from rfl,
          Bool.false_eq_true, ite_false]
        by_cases hf1 : fin = 1
        · subst hf1
          simp only [beq_self_eq_true, ite_true]
          exact agr_tail hc₃.read hc₃.out hc₃.start (fun _ => rfl) (fun h => absurd rfl h)
        · have hb : (w fin == w 1) = false := by rw [w_beq (by omega) (by omega)]; simp [hf1]
          simp only [hb, Bool.false_eq_true, ite_false]
          exact agr_tail hc₃.read hc₃.out hc₃.start (fun h => absurd h hf1)
            (fun _ => ih r₃.bits.length (by omega) r₃ o _ f (Nat.le_refl _) (by omega) hc₃.read hc₃.out hc₃.start)
      · obtain ⟨m₃, hst, hF₃⟩ := ((codes_spec usable_fixedLit usable_fixedDist (fuel := f) (by omega) hcA).1 o r₃ hs).2 (by omega)
        simp only [hst, beq_self_eq_true, ite_true]
        exact agr_big (by omega) rfl hF₃
  · -- dynamic
    simp only [show (w 2 == 0#64) = false from rfl, show (w 2 == w 1) = false from rfl,
      beq_self_eq_true, Bool.false_eq_true, ite_false, ite_true]
    rw [show blockData huffman out 2 = (do
      let (lit, dist) ← dynamicCodes huffman
      compressedData huffman lit dist out) from rfl, run_bind]
    cases hd : (dynamicCodes huffman).run r₂ with
    | error e =>
      obtain ⟨m', hm'⟩ := (dynamic_spec hR₂ (fuel := f) (by omega)).2 e hd
      simp only [hm', bne_self_eq_false, Bool.false_eq_true, ite_false, beq_self_eq_true, ite_true]
      exact ⟨fun _ _ h => (nomatch h), fun _ _ => ⟨_, rfl⟩⟩
    | ok p =>
    obtain ⟨⟨lit, dist⟩, r₂'⟩ := p
    have hr₂' := dynamicCodes_reads huffman r₂ _ r₂' hd
    obtain ⟨m₄, litL, distL, hdy, rfl, rfl, hul, hud, hT0, hT1, hR₄, hio⟩ :=
      (dynamic_spec hR₂ (fuel := f) (by omega)).1 lit dist r₂' hd
    simp only [hdy, show (0#64 != ERR) = true from rfl, ite_true]
    have hcA : CodesAt m₄ inp base r₂' out litL distL S :=
      ⟨hR₄, hO₂.of_eq hio.out_len hio.window, hT0, hT1, hio.out_start.trans hS⟩
    cases hs : StateT.run (compressedData huffman (Code.ofLens litL) (Code.ofLens distL) out) r₂' with
    | error e =>
      obtain ⟨m', hm'⟩ := (codes_spec hul hud (fuel := f) (by omega) hcA).2 e hs
      simp only [hm', beq_self_eq_true, ite_true, bne_self_eq_false, Bool.false_eq_true, ite_false]
      exact ⟨fun _ _ h => (nomatch h), fun _ _ => ⟨_, rfl⟩⟩
    | ok q =>
      obtain ⟨o, r₃⟩ := q
      have hr₃ : r₃.bits.length ≤ r₂.bits.length := by have := compressedData_reads huffman _ _ out r₂' o r₃ hs; omega
      simp only
      by_cases hcap : o.size ≤ 2 ^ 23
      · obtain ⟨m₃, hst, hc₃⟩ := ((codes_spec hul hud (fuel := f) (by omega) hcA).1 o r₃ hs).1 hcap
        simp only [hst, ne_ERR (show 0 < 2 ^ 63 by omega), show (0#64) = w 0 from rfl,
          Bool.false_eq_true, ite_false]
        by_cases hf1 : fin = 1
        · subst hf1
          simp only [beq_self_eq_true, ite_true]
          exact agr_tail hc₃.read hc₃.out hc₃.start (fun _ => rfl) (fun h => absurd rfl h)
        · have hb : (w fin == w 1) = false := by rw [w_beq (by omega) (by omega)]; simp [hf1]
          simp only [hb, Bool.false_eq_true, ite_false]
          exact agr_tail hc₃.read hc₃.out hc₃.start (fun h => absurd h hf1)
            (fun _ => ih r₃.bits.length (by omega) r₃ o _ f (Nat.le_refl _) (by omega) hc₃.read hc₃.out hc₃.start)
      · obtain ⟨m₃, hst, hF₃⟩ := ((codes_spec hul hud (fuel := f) (by omega) hcA).1 o r₃ hs).2 (by omega)
        simp only [hst, beq_self_eq_true, ite_true]
        exact agr_big (by omega) rfl hF₃
  · -- reserved
    simp only [show (w 3 == 0#64) = false from rfl, show (w 3 == w 1) = false from rfl,
      show (w 3 == w 2) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ite_false, ite_true]
    exact ⟨fun _ _ h => (nomatch h), fun _ _ => ⟨_, rfl⟩⟩

/-- `blocks` decodes the blocks of a stream that starts at bit `start` as `Deflate.blocks`
    does, up to the output cap: what the specification accepts with output that fits, the code
    accepts with the same output, and it rejects everything else. -/
theorem blocks_spec {m : MemState} {inp : List UInt8} {base : Nat} {r : Reader}
    {out : Array UInt8} {start : Word} (hb8 : base % 8 = 0)
    (hR : Reading (m.set_bitpos 0#64 start) inp base r) (hO : OutIs m out) {fuel : Nat}
    (hf : r.bits.length + 70000 < fuel) :
    (∀ o r', Deflate.blocks huffman out r = .ok (o, r') →
      (o.size ≤ 2 ^ 23 → ∃ m', Gen.ZlibInflate.blocks m start fuel = some (0#64, m') ∧
        Reading m' inp base r' ∧ OutIs m' o ∧ m'.out_start = m.out_start) ∧
      (2 ^ 23 < o.size → ∃ m', Gen.ZlibInflate.blocks m start fuel = some (ERR, m') ∧ Full m')) ∧
    (∀ e, Deflate.blocks huffman out r = .error e →
      ∃ m', Gen.ZlibInflate.blocks m start fuel = some (ERR, m')) := by
  obtain ⟨hok, herr⟩ := blocks_loop hb8 r.bits.length r out _ fuel (Nat.le_refl _) hf hR
    (hO.of_eq rfl rfl) rfl
  refine ⟨fun o r' h => ⟨fun ho => ?_, fun ho => ?_⟩, fun e h => ?_⟩
  · obtain ⟨m', hl, hR', hO', hS'⟩ := (hok o r' h).1 ho
    exact ⟨m', by unfold Gen.ZlibInflate.blocks; simp only [hl], hR', hO', hS'⟩
  · obtain ⟨m', hl, hF⟩ := (hok o r' h).2 ho
    exact ⟨m', by unfold Gen.ZlibInflate.blocks; simp only [hl], hF⟩
  · obtain ⟨m', hl⟩ := herr e h
    exact ⟨m', by unfold Gen.ZlibInflate.blocks; simp only [hl]⟩

end Proofs.ZlibInflate
