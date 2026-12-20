/- `codes` in examples/zlib_inflate.zs decodes the data of a compressed block as
   `Deflate.compressedData` does (RFC 1951 §3.2.3, §3.2.5).

   Copyright (c) 2026 Alan Oursland. MIT License, see LICENSE at the repository root. -/
import ZlibInflateOutput

namespace Proofs.ZlibInflate

open Gen.ZlibInflate Deflate Deflate.Proofs Deflate.Relation

/-! ## The tables of §3.2.5 -/

theorem length_formulas : ∀ i : Fin 29,
    length_base (w i.val) = w ((lengthRanges.map (·.low)).getD i.val 0) ∧
    length_extra (w i.val) = w ((lengthRanges.map (·.extra)).getD i.val 0) := by decide

theorem dist_formulas : ∀ i : Fin 30,
    dist_base (w i.val) = w ((distanceRanges.map (·.low)).getD i.val 0) ∧
    dist_extra (w i.val) = w ((distanceRanges.map (·.extra)).getD i.val 0) := by decide

theorem lengthRanges_bounds : ∀ r ∈ lengthRanges, r.low ≤ 258 ∧ r.extra ≤ 5 := by decide

theorem distanceRanges_bounds : ∀ r ∈ distanceRanges, 1 ≤ r.low ∧ r.low ≤ 24577 ∧ r.extra ≤ 13 := by
  decide

theorem length_range {i : Nat} {lr : Range} (h : lengthRanges[i]? = some lr) :
    i < 29 ∧ length_base (w i) = w lr.low ∧ length_extra (w i) = w lr.extra ∧
      lr.low ≤ 258 ∧ lr.extra ≤ 5 := by
  have hi : i < 29 := by
    have := (List.getElem?_eq_some_iff.mp h).1; rwa [lengthRanges_count] at this
  have hf := length_formulas ⟨i, hi⟩
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, h, Option.map_some,
    Option.getD_some] at hf
  exact ⟨hi, hf.1, hf.2, lengthRanges_bounds lr (List.mem_of_getElem? h)⟩

theorem dist_range {d : Nat} {dr : Range} (h : distanceRanges[d]? = some dr) :
    d < 30 ∧ dist_base (w d) = w dr.low ∧ dist_extra (w d) = w dr.extra ∧
      1 ≤ dr.low ∧ dr.low ≤ 24577 ∧ dr.extra ≤ 13 := by
  have hd : d < 30 := by
    have := (List.getElem?_eq_some_iff.mp h).1; rwa [distanceRanges_count] at this
  have hf := dist_formulas ⟨d, hd⟩
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, h, Option.map_some,
    Option.getD_some] at hf
  exact ⟨hd, hf.1, hf.2, distanceRanges_bounds dr (List.mem_of_getElem? h)⟩

theorem length_range_none {i : Nat} (h : lengthRanges[i]? = none) : 29 ≤ i := by
  rw [List.getElem?_eq_none_iff, lengthRanges_count] at h; exact h

theorem dist_range_none {d : Nat} (h : distanceRanges[d]? = none) : 30 ≤ d := by
  rw [List.getElem?_eq_none_iff, distanceRanges_count] at h; exact h

/-! ## Reading -/

theorem readBits_lt {n v : Nat} {r r' : Reader} (h : (readBits n).run r = .ok (v, r')) :
    v < 2 ^ n := by
  obtain ⟨bits, pos⟩ := r
  by_cases hc : n ≤ bits.length
  · rw [readBits_run n bits pos hc] at h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.1]
    have := lsbVal_lt (bits.take n)
    simp at this; rwa [Nat.min_eq_left hc] at this
  · obtain ⟨e, he⟩ := readBits_short n bits pos (by omega)
    rw [he] at h; cases h

theorem decodeSymbol_lt {lens : List Nat} {r r' : Reader} {s : Nat}
    (h : (decodeSymbol (Code.ofLens lens)).run r = .ok (s, r')) : s < lens.length := by
  rw [decodeSymbol_run] at h
  split at h
  · rename_i s' n hd
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.1]
    exact (List.getElem?_eq_some_iff.mp (decodeFrom_sound hd).1).1
  · cases h

/-! ## The specification, unfolded -/

theorem compressedData_eq (L D : Code) (out : Array UInt8) (r : Reader) :
    compressedData huffman L D out r =
      match (decodeSymbol L).run r with
      | .error e => .error e
      | .ok (sym, r₁) =>
        if sym < 256 then compressedData huffman L D (out.push sym.toUInt8) r₁
        else if sym == 256 then .ok (out, r₁)
        else
          match (lengthDistance huffman D out sym).run r₁ with
          | .error e => .error e
          | .ok (out', r₂) => compressedData huffman L D out' r₂ := by
  rw [compressedData]
  split <;> rename_i h <;> simp only [huffman] at h <;> simp only [h]
  split
  · rfl
  · split
    · rfl
    · split <;> rename_i h' <;> simp only [h']

theorem run_StateT_pure {α : Type} (a : α) (r : Reader) :
    (StateT.pure a : Decoder α).run r = .ok (a, r) := rfl

set_option maxRecDepth 8192 in
theorem lengthDistance_eq (D : Code) (out : Array UInt8) (sym : Nat) (r₁ : Reader) :
    (lengthDistance huffman D out sym).run r₁ =
      match lengthRanges[sym - 257]? with
      | none => .error .invalidLength
      | some lr =>
        match (readBits lr.extra).run r₁ with
        | .error e => .error e
        | .ok (x, r₂) =>
          match (decodeSymbol D).run r₂ with
          | .error e => .error e
          | .ok (dsym, r₃) =>
            match distanceRanges[dsym]? with
            | none => .error .invalidDistanceSymbol
            | some dr =>
              match (readBits dr.extra).run r₃ with
              | .error e => .error e
              | .ok (y, r₄) => (copyMatch out (dr.low + y) (lr.low + x)).run r₄ := by
  unfold lengthDistance readRangeValue
  cases hlr : lengthRanges[sym - 257]? with
  | none => rfl
  | some lr =>
    simp only [run_bind, huffman]
    cases hx : (readBits lr.extra).run r₁ with
    | error e => rfl
    | ok p =>
      obtain ⟨x, r₂⟩ := p
      cases hs : (decodeSymbol D).run r₂ with
      | error e => simp only [StateT.run_pure, Pure.pure, Except.pure, run_StateT_pure, hs]
      | ok q =>
        obtain ⟨dsym, r₃⟩ := q
        cases hdr : distanceRanges[dsym]? with
        | none => simp only [StateT.run_pure, Pure.pure, Except.pure, run_StateT_pure, hs, hdr]; rfl
        | some dr =>
          simp only [StateT.run_pure, Pure.pure, Except.pure, run_StateT_pure, hs, hdr, run_bind]
          cases hy : (readBits dr.extra).run r₃ with
          | error e => rfl
          | ok p' => obtain ⟨y, r₄⟩ := p'; rfl

theorem copyMatch_grows {out o : Array UInt8} {d len : Nat} {r r' : Reader}
    (h : (copyMatch out d len).run r = .ok (o, r')) : out.size ≤ o.size := by
  by_cases hd : d ≤ out.size
  · rw [copyMatch_eq out hd] at h
    change Except.ok (copied out d len, r) = _ at h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.1, size_copied]; omega
  · unfold copyMatch at h
    simp [show d > out.size by omega, Deflate.fail, throw, throwThe, MonadExceptOf.throw,
      StateT.run, StateT.lift] at h
    simp [Functor.map, Except.map] at h

theorem lengthDistance_grows {D : Code} {out o : Array UInt8} {sym : Nat} {r r' : Reader}
    (h : (lengthDistance huffman D out sym).run r = .ok (o, r')) : out.size ≤ o.size := by
  rw [lengthDistance_eq] at h
  repeat' (split at h <;> try cases h)
  exact copyMatch_grows h

theorem compressedData_grows (L D : Code) : ∀ n (out : Array UInt8) (r : Reader) o r',
    r.bits.length ≤ n → compressedData huffman L D out r = .ok (o, r') → out.size ≤ o.size := by
  intro n
  induction n with
  | zero =>
    intro out r o r' hn h
    rw [compressedData_eq] at h
    split at h
    · cases h
    · rename_i sym r₁ hs
      have := decodeSymbol_readsSome L r sym r₁ hs; omega
  | succ n ih =>
    intro out r o r' hn h
    rw [compressedData_eq] at h
    split at h
    · cases h
    · rename_i sym r₁ hs
      have hr₁ := decodeSymbol_readsSome L r sym r₁ hs
      split at h
      · have := ih _ r₁ o r' (by omega) h
        simp at this; omega
      · split at h
        · simp only [Except.ok.injEq, Prod.mk.injEq] at h; rw [h.1]; exact Nat.le_refl _
        · split at h
          · cases h
          · rename_i out' r₂ hl
            have := ih _ r₂ o r' (by have := lengthDistance_reads huffman D out sym r₁ out' r₂ hl; omega) h
            have := lengthDistance_grows hl
            omega

/-! ## `codes` -/

/-- What `codes` works with: the input it reads, the output so far, and the tables that
    `build` made for the literal/length code (row 0) and the distance code (row 1). -/
structure CodesAt (m : MemState) (inp : List UInt8) (base : Nat) (r : Reader) (out : Array UInt8)
    (lit dist : List Nat) (S : Word → Word) : Prop where
  read : Reading m inp base r
  out : OutIs m out
  lit : TableFor m 0 lit
  dist : TableFor m 1 dist
  start : m.out_start = S

theorem CodesAt.keeps {m m' : MemState} {inp : List UInt8} {base : Nat} {r : Reader}
    {out out' : Array UInt8} {lit dist : List Nat} {S : Word → Word}
    (h : CodesAt m inp base r out lit dist S)
    (k : Keeps m m') (ho : OutIs m' out') : CodesAt m' inp base r out' lit dist S :=
  ⟨h.read.of_keeps k, ho, h.lit.of_keeps k, h.dist.of_keeps k, k.out_start.trans h.start⟩

theorem CodesAt.atPos {m : MemState} {inp : List UInt8} {base : Nat} {r r' : Reader}
    {out : Array UInt8} {lit dist : List Nat} {S : Word → Word}
    (h : CodesAt m inp base r out lit dist S) {q : Nat}
    (hr : Reading (atPos m q) inp base r') : CodesAt (atPos m q) inp base r' out lit dist S :=
  ⟨hr, h.out.atPos q, h.lit.of_eq rfl rfl, h.dist.of_eq rfl rfl, h.start⟩

theorem ne_ERR {s : Nat} (h : s < 2 ^ 63) : (w s == ERR) = false := by
  rw [show ERR = w (2 ^ 64 - 1) from rfl, w_beq (by omega) (by omega)]; simp; omega

theorem copyMatch_far {out : Array UInt8} {d len : Nat} (hd : out.size < d) (r : Reader) :
    (copyMatch out d len).run r = .error .distanceTooFar := by
  unfold copyMatch
  simp [show d > out.size by omega, Deflate.fail, throw, throwThe, MonadExceptOf.throw,
    StateT.run, StateT.lift]
  rfl

/-- A step that `codes` rejects: the specification rejects it too, or its output is too big. -/
theorem close_err {spec : Except Error (Array UInt8 × Reader)}
    {impl : Option (ExecStep (Word × MemState) MemState)} {P : MemState → Array UInt8 → Reader → Prop}
    (m' : MemState) (hi : impl = some (.done (ERR, m')))
    (hs : ∀ o r', spec = .ok (o, r') → 2 ^ 23 < o.size ∧ Full m') :
    (∀ o r', spec = .ok (o, r') →
      (o.size ≤ 2 ^ 23 → ∃ m', impl = some (.done (0#64, m')) ∧ P m' o r') ∧
      (2 ^ 23 < o.size → ∃ m', impl = some (.done (ERR, m')) ∧ Full m')) ∧
    (∀ e, spec = .error e → ∃ m', impl = some (.done (ERR, m'))) :=
  ⟨fun o r' h => ⟨fun ho => absurd (hs o r' h).1 (by omega), fun _ => ⟨m', hi, (hs o r' h).2⟩⟩,
    fun _ _ => ⟨m', hi⟩⟩

theorem codes_loop {inp : List UInt8} {base : Nat} {lit dist : List Nat} {S : Word → Word}
    (hul : Usable lit)
    (hud : Usable dist) : ∀ n (r : Reader) (out : Array UInt8) (m : MemState) (fuel : Nat),
    r.bits.length ≤ n → r.bits.length + 300 < fuel → CodesAt m inp base r out lit dist S →
    (∀ o r', compressedData huffman (Code.ofLens lit) (Code.ofLens dist) out r = .ok (o, r') →
      (o.size ≤ 2 ^ 23 →
        ∃ m', codes.__loop_0 fuel m = some (.done (0#64, m')) ∧ CodesAt m' inp base r' o lit dist S) ∧
      (2 ^ 23 < o.size → ∃ m', codes.__loop_0 fuel m = some (.done (ERR, m')) ∧ Full m')) ∧
    (∀ e, compressedData huffman (Code.ofLens lit) (Code.ofLens dist) out r = .error e →
      ∃ m', codes.__loop_0 fuel m = some (.done (ERR, m'))) := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro r out m fuel hn hf hc
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
  have hR := hc.read
  have hls := hul.size
  have hds := hud.size
  rw [codes.__loop_0.eq_2, compressedData_eq]
  simp only [ite_true]
  cases hs : (decodeSymbol (Code.ofLens lit)).run r with
  | error e =>
    obtain ⟨m', hd⟩ := decode_fail hul hc.lit hR (fuel := f) (by omega) hs
    simp only [hd]
    refine ⟨fun o r' h => ?_, fun _ _ => ⟨m', ?_⟩⟩
    · exact absurd h (by simp)
    · simp
  | ok p =>
    obtain ⟨sym, r₁⟩ := p
    obtain ⟨hd, hR₁⟩ := decode_ok hul hc.lit hR (fuel := f) (by omega) hs
    have hsym := decodeSymbol_lt hs
    have hr₁ := decodeSymbol_readsSome _ r sym r₁ hs
    have hc₁ := hc.atPos hR₁
    simp only [hd, ne_ERR (show sym < 2 ^ 63 by omega), Bool.false_eq_true, ite_false]
    by_cases h256 : sym < 256
    · have hlt : w sym < 0x100#64 := by
        rw [show (0x100#64) = w 256 from rfl, BitVec.lt_def, w_toNat (by omega), w_toNat (by omega)]
        exact h256
      simp only [hlt, h256, ite_true, decide_true]
      by_cases hcap : out.size < 2 ^ 23
      · obtain ⟨m₂, hp, hO₂, hk⟩ := put_ok hc₁.out h256 hcap
        simp only [hp, ne_ERR (show 0 < 2 ^ 63 by omega), show (0#64) = w 0 from rfl,
          Bool.false_eq_true, ite_false]
        exact ih r₁.bits.length (by omega) r₁ _ m₂ f (Nat.le_refl _) (by omega) (hc₁.keeps hk hO₂)
      · obtain ⟨m₂, hp, hF⟩ := put_full (v := sym) hc₁.out (by omega)
        simp only [hp, beq_self_eq_true, ite_true]
        refine ⟨fun o r' h => ⟨fun ho => ?_, fun _ => ⟨m₂, rfl, hF⟩⟩, fun _ _ => ⟨m₂, rfl⟩⟩
        have := compressedData_grows _ _ _ _ _ _ _ (Nat.le_refl _) h
        simp at this; omega
    · have hnlt : ¬ (w sym < 0x100#64) := by
        rw [show (0x100#64) = w 256 from rfl, BitVec.lt_def, w_toNat (by omega), w_toNat (by omega)]
        exact h256
      simp only [hnlt, h256, ite_false, decide_false, Bool.false_eq_true, ite_False_eq_True]
      by_cases he : sym = 256
      · subst he
        simp only [show (256#64) = w 256 from rfl, beq_self_eq_true, ite_true]
        refine ⟨fun o r' h => ?_, fun e h => absurd h (by simp)⟩
        simp only [beq_self_eq_true, ite_true, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨h1, h2⟩ := h
        subst h1; subst h2
        exact ⟨fun _ => ⟨_, rfl, hc₁⟩, fun hbig => absurd hc₁.out.cap (by omega)⟩
      · have h257 : 257 ≤ sym := by omega
        have hneq : (w sym == 256#64) = false := by
          rw [show (256#64) = w 256 from rfl, w_beq (by omega) (by omega)]; simp; omega
        have hsub : w sym - 257#64 = w (sym - 257) := by
          rw [show (257#64) = w 257 from rfl, w_sub (by omega) h257]
        have hneq' : (sym == 256) = false := by simp; omega
        simp only [hneq, hneq', hsub, Bool.false_eq_true, ite_false]
        rw [lengthDistance_eq]
        cases hlr : lengthRanges[sym - 257]? with
        | none =>
          have := length_range_none hlr
          have hge : (29#64 ≤ w (sym - 257)) := by
            rw [show (29#64) = w 29 from rfl, BitVec.le_def, w_toNat (by omega), w_toNat (by omega)]
            exact this
          simp only [hge, ite_True_eq_True]
          exact close_err _ rfl (fun o r' h => absurd h (by simp))
        | some lr =>
          obtain ⟨hi29, hlb, hle, hlow, hext⟩ := length_range hlr
          have hnge : ¬ (29#64 ≤ w (sym - 257)) := by
            rw [show (29#64) = w 29 from rfl, BitVec.le_def, w_toNat (by omega), w_toNat (by omega)]
            omega
          simp only [hnge, ite_False_eq_True, hle]
          cases hx : (readBits lr.extra).run r₁ with
          | error e =>
            rw [read_bits_fail hc₁.read (by omega) (show lr.extra < f by omega) hx]
            exact close_err _ rfl (fun o r' h => absurd h (by simp))
          | ok p =>
            obtain ⟨x, r₂⟩ := p
            obtain ⟨hrb, hR₂⟩ := read_bits_ok hc₁.read (by omega) (show lr.extra < f by omega) hx
            have hxl := readBits_lt hx
            have hx32 : 2 ^ lr.extra ≤ 2 ^ 5 := Nat.pow_le_pow_right (by decide) hext
            have hr₂ := readBits_reads lr.extra r₁ x r₂ hx
            have hc₂ := hc₁.atPos hR₂
            simp only [hrb, ne_ERR (show x < 2 ^ 63 by omega), Bool.false_eq_true, ite_false, hlb,
              w_add, show (1#64) = w 1 from rfl]
            cases hds : (decodeSymbol (Code.ofLens dist)).run r₂ with
            | error e =>
              obtain ⟨m', hd'⟩ := decode_fail hud hc₂.dist hc₂.read (fuel := f) (by omega) hds
              simp only [hd']
              exact close_err m' (by simp) (fun o r' h => absurd h (by simp))
            | ok q =>
              obtain ⟨dsym, r₃⟩ := q
              obtain ⟨hd', hR₃⟩ := decode_ok hud hc₂.dist hc₂.read (fuel := f) (by omega) hds
              have hdl := decodeSymbol_lt hds
              have hr₃ := decodeSymbol_readsSome _ r₂ dsym r₃ hds
              have hc₃ := hc₂.atPos hR₃
              simp only [hd', ne_ERR (show dsym < 2 ^ 63 by omega), Bool.false_eq_true, ite_false]
              cases hdr : distanceRanges[dsym]? with
              | none =>
                have := dist_range_none hdr
                have hge : (30#64 ≤ w dsym) := by
                  rw [show (30#64) = w 30 from rfl, BitVec.le_def, w_toNat (by omega),
                    w_toNat (by omega)]
                  exact this
                simp only [hge, ite_True_eq_True]
                exact close_err _ rfl (fun o r' h => absurd h (by simp))
              | some dr =>
                obtain ⟨hd30, hdb, hde, hd1, hdlow, hdext⟩ := dist_range hdr
                have hnge : ¬ (30#64 ≤ w dsym) := by
                  rw [show (30#64) = w 30 from rfl, BitVec.le_def, w_toNat (by omega),
                    w_toNat (by omega)]
                  omega
                simp only [hnge, ite_False_eq_True, hde]
                cases hy : (readBits dr.extra).run r₃ with
                | error e =>
                  rw [read_bits_fail hc₃.read (by omega) (show dr.extra < f by omega) hy]
                  exact close_err _ rfl (fun o r' h => absurd h (by simp))
                | ok p' =>
                  obtain ⟨y, r₄⟩ := p'
                  obtain ⟨hrb', hR₄⟩ := read_bits_ok hc₃.read (by omega) (show dr.extra < f by omega) hy
                  have hyl := readBits_lt hy
                  have hy13 : 2 ^ dr.extra ≤ 2 ^ 13 := Nat.pow_le_pow_right (by decide) hdext
                  have hr₄ := readBits_reads dr.extra r₃ y r₄ hy
                  have hc₄ := hc₃.atPos hR₄
                  simp only [hrb', ne_ERR (show y < 2 ^ 63 by omega), Bool.false_eq_true, ite_false,
                    hdb, w_add]
                  by_cases hfar : out.size < dr.low + y
                  · rw [copy_far hc₄.out (by omega) hfar, copyMatch_far hfar]
                    exact close_err _ rfl (fun o r' h => absurd h (by simp))
                  · by_cases hcap : out.size + (lr.low + x) ≤ 2 ^ 23
                    · obtain ⟨m₅, hcp, hO₅, hk⟩ := copy_ok hc₄.out (show 1 ≤ dr.low + y by omega) (by omega) hcap
                        (show lr.low + x < f by omega)
                      rw [hcp, copyMatch_eq out (by omega)]
                      simp only [ne_ERR (show 0 < 2 ^ 63 by omega), show (0#64) = w 0 from rfl,
                        Bool.false_eq_true, ite_false, StateT.run_pure, Pure.pure, Except.pure,
                        run_StateT_pure]
                      exact ih r₄.bits.length (by omega) r₄ _ m₅ f (Nat.le_refl _) (by omega)
                        (hc₄.keeps hk hO₅)
                    · obtain ⟨m₅, hcp, hF⟩ := copy_full (fuel := f) (len := lr.low + x) hc₄.out (show 1 ≤ dr.low + y by omega) (by omega) (by omega)
                        (by omega)
                      rw [hcp, copyMatch_eq out (by omega)]
                      refine close_err m₅ rfl (fun o r' h => ⟨?_, hF⟩)
                      simp only [StateT.run_pure, Pure.pure, Except.pure, run_StateT_pure] at h
                      have := compressedData_grows _ _ _ _ _ _ _ (Nat.le_refl _) h
                      rw [size_copied] at this
                      omega

/-- `codes` decodes a compressed block's data as `Deflate.compressedData` does: it accepts what
    the specification accepts, when the output fits, and rejects what it rejects. -/
theorem codes_spec {inp : List UInt8} {base : Nat} {lit dist : List Nat} {S : Word → Word}
    (hul : Usable lit)
    (hud : Usable dist) {r : Reader} {out : Array UInt8} {m : MemState} {fuel : Nat}
    (hf : r.bits.length + 300 < fuel) (hc : CodesAt m inp base r out lit dist S) :
    (∀ o r', compressedData huffman (Code.ofLens lit) (Code.ofLens dist) out r = .ok (o, r') →
      (o.size ≤ 2 ^ 23 → ∃ m', codes m fuel = some (0#64, m') ∧ CodesAt m' inp base r' o lit dist S) ∧
      (2 ^ 23 < o.size → ∃ m', codes m fuel = some (ERR, m') ∧ Full m')) ∧
    (∀ e, compressedData huffman (Code.ofLens lit) (Code.ofLens dist) out r = .error e →
      ∃ m', codes m fuel = some (ERR, m')) := by
  obtain ⟨hok, herr⟩ := codes_loop hul hud r.bits.length r out m fuel (Nat.le_refl _) hf hc
  refine ⟨fun o r' h => ⟨fun ho => ?_, fun ho => ?_⟩, fun e h => ?_⟩
  · obtain ⟨m', hl, hc'⟩ := (hok o r' h).1 ho
    exact ⟨m', by unfold codes; rw [hl], hc'⟩
  · obtain ⟨m', hl, hF⟩ := (hok o r' h).2 ho
    exact ⟨m', by unfold codes; rw [hl], hF⟩
  · obtain ⟨m', hl⟩ := herr e h
    exact ⟨m', by unfold codes; rw [hl]⟩

end Proofs.ZlibInflate
