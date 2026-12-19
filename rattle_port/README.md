# Rattle port

This folder is for Zensin translations of code from [Rattle](https://github.com/anthropics/rattle), with Lean proof suites written for them independently. Nothing has been ported yet.

## Layout and licenses

| Path | Contents | License |
|---|---|---|
| `zsrc/` | `.zs` code translated from Rattle, including any contracts ported as `where` or `must` | Apache 2.0, see [`zsrc/LICENSE-APACHE`](zsrc/LICENSE-APACHE) and [`zsrc/NOTICE`](zsrc/NOTICE) |
| `proofs/` | Lean proof suites for the code in `zsrc/` | MIT, the repository's [`LICENSE`](../LICENSE) |

Generated files go to the repository's `build/` folder, as for every other module.

## Rules for `zsrc/`

Rattle is under the Apache License 2.0, and a translation is a derivative work. Each translated file starts with a header that names its source and says that it was changed:

```zs
// Translated from Rattle: rattle/<path to the .rt file> at commit <commit>
// Copyright 2026 Anthropic PBC
// Licensed under the Apache License, Version 2.0. See LICENSE-APACHE in this folder.
// Modified: translated from Rattle to Zensin.
```

- Record the upstream commit in each header. `zsrc/NOTICE` names the commit the port started from.
- Rattle's contracts (`requires`, `ensures`, `ghost` fields) may be ported as `where` and `must`. Definitions that they use from a crate's `specs/` folder are translated into `zsrc/` as well, never into `proofs/`.
- Code that Rattle's NOTICE files attribute to another project, such as anything under a `third_party` folder, keeps that project's license. Add its notice to `zsrc/NOTICE` and its license text to `zsrc/` before translating it.

## Rules for `proofs/`

The proofs are written independently of Rattle, which is why they are MIT and not Apache 2.0.

- Do not translate or consult Rattle's `specs/`, `proofs/` or `lemmas/` folders, or AnTT proofs, while writing them. Work only from the generated obligations (`build/lean/Gen/*.lean`), the `.zs` code in `zsrc/`, and public specifications such as RFCs.
- A session, human or AI, that writes proofs here should not have the Rattle checkout open.
- Specifications that state what the code should compute are written from public sources, not from Rattle's specifications.

## Naming

Lean module names are global across the repository. Name every `.zs` file here with a `rattle_` prefix, such as `rattle_adler32.zs`, so that its generated modules (`Gen.RattleAdler32`, `Gate.RattleAdler32Gate`) and its proof suite (`proofs/RattleAdler32.lean`) cannot collide with the rest of Zensin. The build stops with an error if a proof suite here has the same name as one in the root `proofs/` folder.

## Building

Pass this folder's proof suites to the compiler:

```sh
lake exe zensin build rattle_port/zsrc/rattle_example.zs --proofs-dir rattle_port/proofs
```

Without `--proofs-dir`, the compiler looks for proofs in the root `proofs/` folder, finds none, and reports `0 authored theorems`.

After adding or renaming a file in `proofs/`, also pass `--reconfigure` once. Lake reads the list of proof modules only when it loads `lakefile.lean`, and this is also when it checks for duplicate module names.
