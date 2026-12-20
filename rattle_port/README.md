# Rattle port

This folder holds Zensin translations of code from [Rattle](https://github.com/anthropics/rattle), and Lean proof suites for that code that are written independently of Rattle. Only Rattle's code is ported. Rattle's proofs are not.

Ported so far: exprc, Rattle's compiler from expressions to x86-64 Linux programs, and chunks, its parallel work on the chunks of a slice. See [the ported files table](#ported-files).

Not ported: Rattle's zlib, because Zensin has its own clean-room zlib in `examples/zlib_inflate.zs`, written and proved without reading Rattle's or any other implementation. Rattle's rounding and ray_tracer examples need floating point, which Zensin does not have yet.

## Layout and licenses

| Path | Contents | License |
|---|---|---|
| `zsrc/` | `.zs` code translated from Rattle, with any contracts and specification definitions that come with it | Apache 2.0: [`zsrc/LICENSE-APACHE`](zsrc/LICENSE-APACHE) and [`zsrc/NOTICE`](zsrc/NOTICE) |
| `proofs/` | Lean proof suites for the code in `zsrc/`, written without reference to Rattle's specifications or proofs | MIT: the repository's [`LICENSE`](../LICENSE) |

Generated files go to the repository's `build/` folder, like those of every other Zensin module.

## Provenance policy

### What is ported

- **Ported:** Rattle's executable code (`.rt` and `.rs` files), and the contracts written in it (`requires`, `ensures`, `ghost` fields and invariants). Contracts become `where` clauses and `must` statements.
- **Ported only as needed:** definitions in a Rattle crate's `specs/` folder that a ported contract uses. These are translated into `zsrc/` with the code, never into `proofs/`.
- **Never ported:** Rattle's `proofs/` and `lemmas/` folders, AnTT proof terms, and anything else whose purpose is to prove a property. AnTT itself is out of scope.

### Rules for `zsrc/`

Rattle is under the Apache License 2.0, and a translation is a derivative work of it. Each file in `zsrc/`:

1. Starts with this header, filled in for that file:

   ```zs
   // Translated from Rattle (https://github.com/anthropics/rattle)
   // Source: <path in the Rattle repository>, at commit <full commit hash>
   // Copyright 2026 Anthropic PBC
   // Licensed under the Apache License, Version 2.0. See LICENSE-APACHE in this folder.
   // Modified: translated from Rattle to Zensin<, and any other change worth naming>.
   ```

   A file translated from several Rattle files lists each source on its own `Source:` line.

2. Is listed in [the ported files table](#ported-files) below.

3. Carries the notices of any outside project that Rattle credits for its source. Check Rattle's NOTICE files for each source file before translating it, especially `rattle/NOTICE`, in both its "Ported or copied" and its "Followed" sections:
   - **Ported or copied:** for code under a `third_party` folder, follow that project's license. Copy its license text into `zsrc/` as `LICENSE-<PROJECT>`, keep its copyright header in the translated file, and add its entry to `zsrc/NOTICE`.
   - **Followed:** for code that Rattle says follows or resembles another project, such as Rust's standard library or lean-zip, copy that entry into `zsrc/NOTICE`.
   - If a project's license doesn't allow this, don't translate the file.

Use the same upstream commit for every file where possible. `zsrc/NOTICE` names the commit the port started from. A file translated from a later commit names that commit in its own header.

### Rules for `proofs/`

The proofs are not derived from Rattle, which is why they are under MIT and not Apache 2.0. To keep it that way:

- **Allowed sources:** the generated obligations (`build/lean/Gen/*.lean`), the `.zs` code and contracts in `zsrc/`, this repository's own Lean code and proofs, Lean's and Mathlib's libraries, and public specifications such as RFCs, ISA manuals and textbooks.
- **Not allowed:** Rattle's `specs/`, `proofs/` and `lemmas/` folders, AnTT proofs, and Rattle's documents about its proofs. This includes looking at them for ideas, not only copying from them.
- **Sessions:** a person or AI session that writes proofs here does not have the Rattle repository open or attached, and isn't given excerpts of it. A session that translates code into `zsrc/` doesn't write proofs in the same session.
- **Specifications:** a statement of what the code should compute, such as "inflate decodes the format", is written from a public source, not from Rattle's specifications.

Each proof suite starts with this header:

```lean
/- Proof suite for rattle_port/zsrc/<file>.zs.
   Copyright (c) <year> <author>. MIT License, see LICENSE at the repository root.
   Written independently of Rattle: no Rattle specifications, proofs, lemmas or
   AnTT files were consulted. Sources: <generated obligations, RFC numbers, ...>. -/
```

If a proof turns out to have drawn on any of the sources that aren't allowed, don't fix it in place. Either delete the proof and write it again under these rules, or move it into `zsrc/` under Apache 2.0 with a header like the one above.

### Ported files

| Zensin file | Rattle source | Upstream commit | Outside notices |
|---|---|---|---|
| `zsrc/rattle_exprc.zs` | `rattle/examples/exprc/src/{lib,expr,evaluate,assembler,link,elf}.rt`, `rattle/examples/exprc/cli/src/parse.rt` | `3237c1496bb7` | None |
| `zsrc/rattle_exprc_cli.c` | `rattle/examples/exprc/cli/src/main.rt` | `3237c1496bb7` | None |
| `zsrc/rattle_chunks.zs` | `rattle/examples/chunks/src/lib.rt`, `rattle/examples/chunks/tests/src/main.rt` | `3237c1496bb7` | None |
| `zsrc/rattle_chunks_host.c` | None: written for the port (its `thread::join` and `main`) | | None |

## Naming

Lean module names are global across the repository. Give every `.zs` file here a `rattle_` prefix, such as `rattle_adler32.zs`. Its generated modules are then `Gen.RattleAdler32` and `Gate.RattleAdler32Gate`, and its proof suite is `proofs/RattleAdler32.lean`, none of which can collide with the rest of Zensin. The build stops with an error if a proof suite here has the same module name as one in the root `proofs/` folder.

## Building

Pass this folder's proof suites to the compiler:

```sh
lake exe zensin build rattle_port/zsrc/rattle_example.zs --proofs-dir rattle_port/proofs
```

Without `--proofs-dir`, the compiler looks for proofs in the root `proofs/` folder, finds none, and reports `0 authored theorems`.

After adding or renaming a file in `proofs/`, also pass `--reconfigure` once. Lake reads the list of proof modules only when it loads `lakefile.lean`, and this is also when it checks for duplicate module names.

## Checklists

Porting a file:

1. Find the source file in Rattle at the commit named in `zsrc/NOTICE`, and check Rattle's NOTICE files for entries that cover it.
2. Translate it into `zsrc/rattle_<name>.zs`, with the header above.
3. Add any outside project's notice to `zsrc/NOTICE`, and its license text to `zsrc/`.
4. Add a row to [the ported files table](#ported-files).

Adding a proof suite:

1. In a session without the Rattle repository, build the module and read its generated obligations.
2. Write `proofs/Rattle<Name>.lean` with the header above, using only the allowed sources.
3. Build with `--proofs-dir rattle_port/proofs --reconfigure`.
