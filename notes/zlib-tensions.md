# Tensions found while writing zlib in Zensin

**Status:** Working notes. They record where `examples/zlib_inflate.zs` pushed against Zs-0
as it stands. Nothing here changes the language. Each entry says what hurt, how the
program works around it, and what would relieve it.

The program is a zlib (RFC 1950) and DEFLATE (RFC 1951) decompressor. Its specification is
`specs/Deflate`. The goal is a proof that the generated Lean agrees with
`Deflate.inflate` and `Deflate.Zlib.decompress`, and verified C from the same source.

We look for three things, following *Growing a Language*:

- **Impossible:** what Zs-0 can't express at all.
- **Wordy:** what takes many more tokens than the idea needs.
- **Sugar:** patterns that recur often enough to deserve a short form.

Token counts matter: an AI writes most Zensin, and fewer tokens are faster and cheaper output.

---

## 1. Error propagation (wordy, sugar)

**What hurt.** A function returns one word, so a failure travels as a sentinel (`ERR`).
Every call that can fail is followed by a test:

```zs
let hlit = read_bits(5)
if hlit == ERR { return ERR }
```

`dynamic()` has 11 of these tests, `codes()` has 6, and the file has 23. Each is a
line that exists only to pass a failure upward.

**Sugar.** A postfix operator, in the manner of Rust's `?`, that returns the sentinel
when it sees it:

```zs
let hlit = read_bits(5)?          // if it is ERR, return ERR
```

Zs-0 has no sum types, so the sentinel would be part of the callee's contract, for example
`-> (v: u64) fails ERR`. Then `?` lowers to the same `if` with no new semantics, and the
generated Lean keeps its shape.

## 2. One return word (wordy)

**What hurt.** The bit reader has a position, the output has a length, and a failure
has a cause (bad stream, or full buffer). None of these fit in the one returned word, so
each is a `mem name[1]` cell: `bitpos[0]`, `out_len[0]`, `full[0]`. Reading a cell takes
`[0]` every time.

**Relief.** Scalar module globals, `mem bitpos: u64`, read as `bitpos`. Or multiple
returns, which `notes/tuples-calls-and-memory.md` already discusses (punted).

## 3. Lean keywords as identifiers (impossible, compiler bug)

**What hurt.** `let end = p + length` and a parameter named `from` passed the Zensin
front end and produced Lean that does not parse (`end`, `from` are Lean keywords). The
emitter copies identifiers through unchanged.

**Workaround.** Renamed to `stop`, `lo`, `hi`.

**Relief.** The emitter should mangle or «guillemet» identifiers that are Lean keywords.
This is a compiler fix, not a language change. Until then the front end should reject them
with a clear message.

## 4. No constant tables (wordy)

**What hurt.** DEFLATE has four small tables: the code-length order (19 entries), the
length bases and extra bits (29 rows), and the distance bases and extra bits (30 rows).
Zs-0 has no initialized arrays.

**Workaround.**
- The bases and extra bits are computed with shifts. The formulas are short, but they're
  not what the RFC prints, so a reader must check them against the tables (the proof
  suite does, row by row).
- The code-length order is packed five bits to an entry into two hex constants
  (`CL_ORDER_LO`, `CL_ORDER_HI`). A reader can't check these by eye. `self_lexer.zs` uses
  the same trick for keywords (`PACK_WHILE`).

**Relief.** A constant array, `const CL_ORDER: [19] = [16, 17, 18, 0, 8, ...]`, lowered
to a `def` list in Lean and a `static const` array in C. Its reads have a known range,
which would also help item 5.

## 5. Facts about memory contents (wordy)

**What hurt.** Obligations see the local variables and the contracts, but not what is
in memory. A length read from `lens[...]` is at most 15 because only values up to 15 are
ever stored, but no obligation can use that. So the program masks (`lens[base + s] & 15`)
or adds a runtime test (`if k >= 288 { return ERR }`, `in_byte` clamping its index) that
can never fire.

Each mask or test is a few tokens, and the proof of agreement then has to show that it
never changes the result.

**Relief.** A refinement on a memory array (`mem lens[320]: u64 where (lens[i] <= 15)`),
proved at each store, and assumed at each load. Field refinements on `struct` rows already
work this way (`FIELD_PRED`), so this extends an existing idea to plain arrays.

## 6. No array parameters (wordy)

**What hurt.** The three Huffman codes share one table each (`hcount`, `hsym`) indexed
by `16 * c + l` and `288 * c + j`, because a function can't take an array.

**Relief.** A slice parameter for internal functions, like `bytes(n)` for `ext fn`, or
a `struct` row per code with array fields.

## 7. Byte stores and contracts on returned values (wordy)

**What hurt.** A store to a `u8` array needs a proof that the value is below 256. When the
value comes from a call, the callee must say so in its contract
(`fn in_byte(p: u64) -> (b: u64) where (b < 256)`). That is the right design, but it means
naming the return value and writing the clause even for a one-line function.

## 8. A nested call loses its contract (surprise, wordy)

**What hurt.** `window[p + k] = in_byte(src + k)` failed its `BYTE_RANGE` obligation,
although `in_byte` promises `b < 256`. In the obligation, a call nested in an expression
becomes an uninterpreted function `in_byte : Word → Word`, and its postcondition is not
assumed. A call bound by `let` does get its postcondition as a hypothesis.

**Workaround.** `let b = in_byte(src + k)`, then store `b`.

**Relief.** Assume the postcondition for nested calls too (each call site already gets
its own temporary in the C lowering). Until then, the rule "bind every call whose contract
you need" should be in the language notes, because the failure looks like a wrong
contract.

## 9. Reassignment forgets, and names can't be reused (wordy)

**What hurt.** After

```zs
let hclen = read_bits(4)
if hclen == ERR { return ERR }
hclen = hclen + 4
```

the obligation knows nothing about `hclen`: the facts from `read_bits`'s contract and the
`ERR` test are dropped on assignment, and the new value isn't related to the old one. The
fix is a fresh name for each stage, but `let` can't shadow either, so every stage needs a
new invented name (`cl4`, then `hclen`).

**Relief.** Either keep the old facts by SSA-renaming at assignment (`hclen₁ = hclen₀ + 4`),
which the VC generator could do without any change to the language, or allow shadowing
by `let`. The first is the better fix: it makes ordinary code provable without changes.

## 10. Module globals share C's namespace (minor)

**What hurt.** `mem input`, `mem window`, `mem next`, `fn copy`, `fn put` become C globals
with exactly those names. The host links against them by name, which is convenient, but a
host that includes a header declaring `copy` or `index` would clash. Nothing clashed here.

**Relief.** An optional module prefix in the C output, or `export` marking the names the
host may use.

## 11. `while true` with returns (minor)

The block loop and the symbol loop end only by `return`. Zs-0 needs a statement after the
loop on every path, so both functions end with an unreachable `return ERR`.

# Tensions found while proving the generated Lean

The tensions above came from writing the Zensin code. These came from proving that the
generated Lean (`build/lean/Gen/ZlibInflate.lean`) matches the specification, in
`proofs/ZlibInflate*.lean`. Proofs are written by AIs too, so their length counts as well.

## 12. The order of a loop's captured variables isn't documented

**What hurt.** Each `while` becomes `let rec __loop_k` whose first arguments are the locals
the loop reads but doesn't assign. Their order has to be found with `#check`: `build`'s
loop over the lengths takes `base n row`, `copy`'s loop takes `dist stop`, and `stored`'s
takes `len src p`. A guessed order fails with an error far from its cause.

**Relief.** Document the order (or generate named arguments), and emit an equation lemma
for each loop step with the step's body already unfolded.

## 13. Conditions become Prop-valued `if`s over `= true`

**What hurt.** `if x < y` is generated as `if (x < y) = true then`, where `x < y` is a
`Prop` coerced with `decide`. `rw` can't rewrite the condition (the `Decidable` instance
depends on it), so every proof step that settles a test uses `simp only [fact,
ite_True_eq_True, ite_False_eq_True, decide_true, Bool.false_eq_true, ...]`. Those lists
are a large share of every proof's tokens.

**Relief.** Generate `if decide (x < y) then` (or `bif`), or ship simp lemmas for the
generated shapes with the generated file.

## 14. Every cell is a `Word → Word` function

**What hurt.** `mem out_len[1]` is a whole function, and a read is `m.out_len 0#64`. Each
write is `{ m with out_len := fun i => if i == 0#64 then v else m.out_len i }`, so `simp`
turns states into large nested record literals that won't match lemmas stated about the
compact form. Several proofs restate a hypothesis with `replace h : ... := h` just to get
a form that matches the goal again.

**Relief.** One-cell `mem`s could become plain `Word` fields of the state. More generally,
generate `@[simp]` lemmas `(m.set_x i v).x j = if j = i then v else m.x j` and keep
`set_x` itself opaque.

## 15. Nested calls get the caller's remaining fuel

**What hurt.** The Lean model gives each loop a fuel budget, and a call inside a loop gets
whatever is left. The final theorem has to pick a fuel large enough for the longest chain
of nested loops (blocks, then symbols, then a copy). Every lemma carries a fuel hypothesis
like `r.bits.length + 300 < fuel`, and the bound is threaded by hand through each call.

**Relief.** A `decreasing` or `bound` annotation on `while`, giving the loop a measure,
would let the generated Lean be structurally recursive and drop fuel from every theorem.

## 16. Every layer re-proves what it leaves alone

**What hurt.** Nothing in the generated Lean says which cells a function writes. `blocks`
never touches `out_start`, but to use that at the top, `Keeps`, `Keeps'`, `KeepsIO`,
`SameIO` and `CodesAt` each grew an `out_start` field, and every lemma from `put` up to
`blocks` had to carry it. Adding one fact about one cell touched six files. Each layer has
its own frame record, because each layer leaves a slightly different set alone.

**Relief.** The compiler knows which `mem`s a function writes, and could say so: a
`writes` clause, checked by the compiler, or a generated lemma
`f m ... = some (r, m') → m'.x = m.x` for every `mem` `x` that `f` and its callees never
assign. Then frame conditions would cost nothing to state and nothing to prove.

It happened again after the audit. Proving that `BAD` means "invalid" needed one more fact on
every too-big branch, that the `full` cell is set. That meant edits to `put_full`, `copy_full`,
two `close_err` lemmas, `codes_loop`, `codes_spec`, `stored_spec`, `Agr`, `agr_big`,
`blocks_spec`, the raw proof and the zlib proof: eleven places for one bit of state.

## 17. The tail of a function can't be named, so proofs of it are copied

**What hurt.** `zlib_decompress` has two ways into the same tail: with a preset dictionary
and without. The tail (decode the blocks, check the trailer, compare checksums) is about
100 lines of proof. It could not be proved once as a lemma, because stating the lemma means
writing out the generated `match` and the Prop-valued `if`s (tension 13), and what one writes
elaborates to different matchers and `Decidable` instances from the generated code. So the
proof was written once as a Python template and stamped out twice. `dynamic` and the codes
loop had the same problem earlier.

**Relief.** When a function has a long tail after a branch, the programmer would naturally
split it into a helper function, and that helper is the lemma's subject. Zensin could make
that cheap: a local `fn` or a labeled block that compiles to its own Lean definition.
Separately, generating `if c then` instead of `if (c = true) = True then` would make the
generated code restatable by hand.

## 18. Two jobs that build the same program write to the same files

**What hurt.** A differential fuzz run was using `build/zlib/zlib-inflate` while the unit
test rebuilt it in place (`zensin build` writes `build/c/`, `build/lean/` and the test links
into `build/zlib/`). The fuzz crashed partway. It was a collision between two of my jobs,
not a decoder bug, but it looked like one until the cause was found, and the run had to be
repeated (20,000 cases, no divergences).

**Relief.** Let `zensin build` take an output directory, or build into a fresh directory and
rename it into place, so a running binary is never overwritten. Tests could then build into
a temporary directory of their own.

## 19. The proofs and the verified C are about two different models

**What hurt.** One checked AST goes down two paths. `EmitLean.lean` prints
`Gen.ZlibInflate` as Lean text: fuel-bounded loops over a `MemState`. Every zlib proof is
about that model. Separately, `lowerToModuleIR` builds a `ModuleIR`, and `compileModule`
turns it into C. That step is verified: `compileStmt_simulation` and
`verified_c_compilation_sound` relate `ModuleIR` under `CoreSemantics` to a C11 semantics in
Lean.

Nothing connects the two. No theorem says that a `Gen` function computes what its
`ModuleIR` counterpart computes under `CoreSemantics`. The gate proves
`Gen.ZlibInflate.ProofSuite`, not `ModuleVerified (lowerToModuleIR …)`, so the C theorem is
never applied to this module. So the zlib theorems stop at the printed Lean model, and "the C
matches the model" is trusted. The independent audit (finding 4) checked shifts, byte masking,
bounds and fuel by hand and found no mismatch, but that is a review, not a proof.

Trusted either way: the C printer (`renderCStmt`), how faithfully the Lean C semantics models
real C11, and the C compiler.

**Relief.** A theorem for each function: with enough fuel, the `Gen` function returns what
executing the lowered `ModuleIR` function returns. Either prove `EmitLean` correct once, or
have the compiler emit and prove the theorem for each module (translation validation), and
have the gate check it like any obligation. Then the refinement proofs flow through the
verified lowering down to the C syntax tree.
