# Tensions found while porting Rattle's examples to Zensin

**Status:** Working notes, like `notes/zlib-tensions.md`. Nothing here changes the language.
Each entry names the Rattle construct, how the port expresses it, and what that costs.

## exprc (`rattle_port/zsrc/rattle_exprc.zs`)

About 860 lines of Rattle became about 750 lines of Zensin and 100 of C. It passed the proof
gate on its first build: 273 obligations, all discharged automatically.

1. **No sum types (wordy).** `Expr`, `UnOp`, `BinOp`, `Reg`, `Instr` and `Task` are enums.
   Each became integer constants, and each enum value with fields became parallel `mem`
   arrays (`node_kind`, `node_op`, `node_val`, `node_lhs`, `node_rhs`; five arrays for
   tasks). A `match` became a chain of `if tag == ...`. This is the biggest cost of the port.
2. **No heap (wordy, but it helped).** `Box<Expr>` and `Vec` became fixed pools with a
   length cell and a capacity. Rattle's `free` disappears. Because postfix parsing creates
   operands before the nodes that use them, the pool is in topological order, and the
   recursive `Expr::eval` became a plain loop over indices.
3. **No recursion.** Rattle's `eval` recurses (and says the compiler never calls it). The
   port didn't need recursion because of (2), but a tree whose order isn't given would.
4. **Out-of-memory becomes a sticky flag (pattern, sugar).** Rattle stops the program on
   `out_of_memory`. The port's `put` and `task` set `full[0]` instead and carry on, and the
   entry point checks the flag once. That avoids an `if r == ERR { return ERR }` after every
   one of about 80 byte writes (zlib tension 1), but it is a convention, not something the
   checker knows about.
5. **Building a byte vector and then measuring it.** Rattle builds a jump's body as its own
   `Vec`, then writes the jump with the body's length. With one output buffer, the port writes
   the jump with offset 0, writes the body, and patches the offset (`if_negative` / `end_if`).
   This is the same bytes, but a reader has to check that the patch and the jump agree.
6. **Array literals.** `assemble(&[MovImm(Rdx, 0), MovImm(Rcx, 10), ...])` became one call
   per instruction, and the ELF header's `fields(&mut out, 8, &[...])` became one
   `field_at` per field. It's a little more verbose, but just as readable. Constant arrays
   (zlib tension 4) would bring it closer.
7. **Old tensions again.** `exit` would have clashed with C's `exit` (zlib tension 10), so it
   is `emit_exit`. `put(mod_rm(...))` would lose `mod_rm`'s `< 256` contract (zlib tension 8),
   so every call is bound with `let` first. `first` is a Lean tactic name, so the parser's
   variable is `lead` (zlib tension 3).
8. **Contracts don't port.** Rattle's contracts name AnTT definitions (`twin.eval`,
   `Computes`, `Prints`). Under the port's policy those specifications aren't brought over,
   and Zensin has no x86 or ELF model to state them against. So the port keeps only the
   contracts that memory safety needs. A proof suite would have to write its own model of
   x86 and ELF loading, from the Intel manual and the ELF specification.

## chunks (`rattle_port/zsrc/rattle_chunks.zs`)

About 60 lines of Rattle, plus its 40-line test, became about 120 lines of Zensin and 50
of C. The example is made of three things Zensin doesn't have, so it is a good probe.

1. **No generics.** `each_chunk<T, F>` works on any `T`. The port works on words, in one
   module-wide `mem items`. A second element type would mean a second copy of the module.
2. **No closures (wordy, and a design question).** `work` is a closure, and `number_rows`
   and the test each pass one that captures variables (`size`, a counter). Zensin's function
   references (`(fn(u64, u64, u64) -> u64)#`) carry no environment. The slice becomes
   explicit arguments (`base`, `len`), and any other capture goes in a module cell
   (`test_size[0]`). That is a global variable standing in for a closure's environment, and it
   would be wrong if two calls with different sizes ran at once.
3. **No slices.** `items.split_at_mut(half * size)` became `base` and `base + split`. The
   disjointness of the two halves, which Rattle's type system gives, is only a comment here.
   Nothing in Zensin stops `work` from writing outside its chunk.
4. **No threads, so concurrency goes through the host (impossible inside Zensin).**
   `thread::join` became `ext fn join_halves`, which the C host implements with pthreads by
   calling back into `between`. So `between` → `join_halves` → `between` is recursion that the
   Zensin model can't see. In the generated Lean, `join_halves` is an opaque external
   function, and none of `each_chunk`'s meaning (every chunk gets one call) is stated or
   provable there. ThreadSanitizer, not the gate, is what shows the chunks don't race.
5. **Unit-returning function references aren't tried.** `work` returns a word that nobody
   uses, to stay with the function-reference form that the examples already exercise.
6. **Reassignment forgets, again (zlib tension 9).** `size = size + 1` in the test's loop
   lost `0 < size`, which `is_right` requires. The fix was to carry `1 <= size` in the loop
   invariant.
7. **An atomic counter has no equivalent.** The test's `AtomicUsize` became a count per chunk,
   written only by that chunk's own call. This is a stronger test (it catches a chunk called
   twice), but it works only because the chunks are disjoint.

**Relief.** Closures with explicit captures (`fn[size](number, base, len)`), slice
parameters, and a structured `par { a } and { b }` whose two arms the checker proves to touch
disjoint memory. That would put the meaning of `join` inside the model instead of behind
`ext fn`.
