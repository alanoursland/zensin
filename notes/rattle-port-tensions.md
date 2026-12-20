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
