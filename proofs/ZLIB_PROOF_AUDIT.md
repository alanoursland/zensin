# Audit of the zlib_inflate proof suite

Audited commit: `ddb7cc3` (branch `claude/intelligent-mendel-efqcgg`). Subject: the five headline
theorems in `proofs/ZlibInflate.lean`. They state that the Lean model generated from
`examples/zlib_inflate.zs` refines the specification in `specs/Deflate`. This audit was done
independently. I did not read `notes/zlib-tensions.md`, any earlier proof audit, or any
DEFLATE/zlib implementation source. Python's `zlib` was used only as a black box.

## Method

1. Built the toolchain (Lean v4.36.0, from `lean-toolchain`). Regenerated the model and ran the
   proof gate:
   `lake exe zensin build examples/zlib_inflate.zs` →
   `[VERIFIED] zlib_inflate.zs -> Gate.ZlibInflateGate (173 obligations, 5 authored theorems, Lean 4 kernel verified)`.
2. Read each headline statement, then the definitions it depends on (`OutIs`, `WinIs`,
   `InputIs`, `Reading`, `DictIs`, `WinAt`, `NonOK`, `ZAgr`, `fresh`). Compared them with the
   generated `build/lean/Gen/ZlibInflate.lean`, the source `examples/zlib_inflate.zs`, the
   emitted `build/c/zlib_inflate.c`, and the host `examples/zlib_host/stdio.c`.
3. Wrote `proofs/audit/ZlibAudit.lean` (run it with `lake env lean proofs/audit/ZlibAudit.lean`). It does three
   things:
   - It prints `#print axioms` for each headline theorem.
   - It builds a concrete `MemState` and proves that the hypotheses hold for any input of at
     most 1 MiB, with or without a dictionary. Every cell outside the input and the dictionary is
     set to all ones, and so are the high 56 bits of every input cell.
   - It applies `zlib_accepts_what_spec_accepts` to `zlib.compress(b"hi")`, with the
     specification's result computed by `decide +kernel`. It also proves the extra fact that
     finding 1 needs.
4. Hygiene: grepped `proofs/ZlibInflate*.lean` and the generated file for `sorry`, `admit`,
   `axiom`, `native_decide`, `implemented_by`, `@[extern]`, `unsafe` and `opaque`. Ran
   `lake env leanchecker --fresh ZlibInflate`, which replays the module and its dependencies
   through the kernel.
5. Differential tests:
   - `tests/test_zlib_inflate.py` (3 passed).
   - `proofs/audit/zlib_differential.py`, against Python `zlib`: the 1 MiB and 8 MiB cap boundaries,
     dictionaries, trailing bytes, and 300 mutated random streams.

## Headline theorems

All five depend only on `[propext, Classical.choice, Quot.sound]` (output of `#print axioms` in
`proofs/audit/ZlibAudit.lean`).

The hypotheses common to all of them:
- `hsmall`: the input is at most 2^20 bytes.
- `hbyte`: the low byte of `input[i]` is `inp[i]` for `i < inp.length`.
- A fuel bound: `8·len + 70000`, plus `2^24` for zlib.
- For zlib, `DictIs`.

The hypotheses are satisfiable and not contradictory. `Audit.mkMem_hbyte`, `Audit.mkMem_dict` and
`Audit.mkMem_nodict` prove them for a junk-filled state, and the example in `proofs/audit/ZlibAudit.lean`
obtains a concrete `zlib_decompress … = some (OK, m')` with output `[104, 105]` ("hi") from
`zlib_accepts_what_spec_accepts`.

The initial `MemState` is universally quantified apart from the input cells and the dictionary.
So stale `bitpos`, `full`, `lens`, `hcount`, `hsym`, `next` or window contents from an earlier
call cannot affect the result. The fuel is a parameter of the model only.

| Theorem | In plain words | Verdict |
|---|---|---|
| `inflate_raw_correct` | (a) If the specification decodes the input with at most 8 MiB of output, `inflate_raw` returns OK, `window[0 .. out_len)` is that output, and `consumed` matches. (b) If the output is over 8 MiB, the result isn't OK. (c) If the specification rejects, the result isn't OK. | Holds as stated. It doesn't state `out_start = 0`, which the host relies on (finding 1). |
| `inflate_raw_ok_is_right` | An OK result implies that the specification accepts, the window holds its output, and `consumed` matches. | Holds. Same omission (finding 1). |
| `zlib_ok_is_right` | An OK result implies that the specification accepts with the given dictionary, `window[out_start .. out_len)` is exactly the specification's output, and `consumed` matches. | Holds, and it pins down the bytes the host prints. `hl` and `o` are existential, but `out_start = hl`, `out_len = o.size` and `WinIs` fix them, so nothing is lost. |
| `zlib_accepts_what_spec_accepts` | If the specification accepts and dictionary length + output length ≤ 8 MiB, the result is OK with that output. | Holds. Narrower than the code when a dictionary is given for a stream without FDICT (finding 3). |
| `zlib_rejects_what_spec_rejects` | If the specification rejects, the result isn't OK. | Holds. It says nothing about BAD versus FULL (finding 2). |

The specification is total, so the accept and reject theorems together show that the model
returns `some` on every input within the stated fuel. That is a termination result for the
fuel-free C loops, provided the C matches the model (finding 4).

## Findings

### 1. Raw mode: the headline theorems don't say where the output starts. Severity: weaker than claimed

The host prints `window + out_start[0]` for `out_len[0] - out_start[0]` bytes
(`examples/zlib_host/stdio.c:63`). The zlib theorems fix `out_start`; the raw ones do not.
`OutIs` (`proofs/ZlibInflateOutput.lean:40`) covers only `out_len`, the cap and `window[0 ..]`.
The fact is available: `blocks_spec` carries `m'.out_start = m.out_start`
(`proofs/ZlibInflateBlocks.lean:310`), but `inflate_raw_spec` drops it at
`proofs/ZlibInflateRaw.lean:56` (`obtain ⟨m', hm', hR', hO', -⟩`). So as stated, the raw theorems
don't cover the bytes the program hands back.

The property does hold. `Audit.inflate_raw_ok_out_start` in `proofs/audit/ZlibAudit.lean` proves
`inflate_raw … = some (OK, m') → m'.out_start 0#64 = 0#64` from the suite's own lemmas.

Fix: add `m'.out_start 0#64 = 0#64` to the conclusions of `inflate_raw_correct` (a) and
`inflate_raw_ok_is_right`.

### 2. BAD and FULL aren't distinguished by any theorem. Severity: gap between model and program

The source header (`examples/zlib_inflate.zs:9-11`) says that BAD means "the specification
rejects the stream" and FULL means "a buffer is too small". The host maps 1 to `error` (exit 1)
and anything else to `error capacity` (exit 3). The tests assert that every rejection exits with
1 (`tests/test_zlib_inflate.py:76`). The theorems only ever say `c ≠ OK`. No theorem says
`c = BAD → spec rejects`, or that a valid stream with too much output gives FULL.

The two codes do mix in practice. A raw stream that first writes more than 8 MiB and is then
corrupted is rejected by Python `zlib`, but the program reports capacity (exit 3).
`proofs/audit/zlib_differential.py` prints:

```
info invalid-after-overflow stream: rc=3 (python: reject)
```

The header allows this ("says nothing about the stream"). But the assertion
`impl[1] == 1, "rejected for capacity, not as invalid"` in the test is false in general; the test
inputs just don't reach the case. A caller who treats exit 1 as "definitely invalid" and exit 3
as "valid but too big" has no proof for either reading.

Fix: prove `zlib_decompress … = some (BAD, m') → ∃ e, decompress dict? inp = .error e`, the same
for `inflate_raw`, and, if wanted, that an oversized valid stream gives FULL. Otherwise, state in
the header that only `OK` versus not-`OK` is verified. Weaken or document the test assertion
either way.

### 3. zlib completeness counts a dictionary the stream doesn't use. Severity: weaker than claimed

`zlib_accepts_what_spec_accepts` requires
`hfit : (dict?.getD []).length + d.output.length ≤ 2 ^ 23`. When FDICT is clear, the specification
ignores the dictionary (`specs/Deflate/Zlib.lean:72`, a documented `DECISION`) and so does the
code (`out_len` stays 0). But the hypothesis still counts it. The host passes `have_dict = 1`
whenever `--dictionary` is given, so `DictIs` forces `dict? = some d`. As a result, a 5 MiB
dictionary passed with a no-FDICT stream of 4 MiB output is outside the theorem, though the code
handles it. The differential run shows the code handles the extreme case of this:
`ok zlib no FDICT, 8 MiB dictionary given (ignored), small output: rc=0`.

The root cause is that `ZAgr` (`proofs/ZlibInflateZlib.lean:166`) quantifies `∃ hl, hl ≤ dict
length ∧ …`. With `hl` existential, no caller can do better than the worst case.

Fix: make `hl` explicit in `ZAgr`, as `hl = if FDICT then dict.length else 0` (FDICT is bit 5 of
`inp[1]`), and state `hfit` with it.

### 4. The C program is trusted to match the Lean model. Severity: gap between model and program

Every theorem is about `Gen.ZlibInflate.*`. The C in `build/c/zlib_inflate.c` is emitted by the
same compiler from the same source, and no proof relates the two. I checked the points where
64-bit C and the `BitVec 64` model could differ, and found them consistent:

- Shifts go through `zs_shl64`/`zs_shr64`, which return 0 for shift amounts of 64 or more
  (`build/c/zlib_inflate.c:20-26`). That matches `BitVec`, and there are 50 `UB_SHIFT`
  obligations besides.
- `u8` cells are `uint8_t` in C and `Word` in the model. Reads are masked with `& 0xff` in both
  (`Gen` lines 127, 957, 998, 1397). Stores have `BYTE_RANGE` obligations, so the model never
  stores a value that C would truncate.
- All 138 array accesses have `UB_BOUNDS` obligations. The model's arrays are total functions
  over `Word`, so it is these obligations, not the model, that keep the C in bounds.
- Fuel: on exhaustion the model returns `none`, never a different `some`. Every loop has
  `| 0 => none` (checked by grep over the generated file). A `some` result within fuel is
  therefore the fuel-free result.

Fix, beyond this suite: the compiler's C/Lean correspondence. Until then, this remains part of
the trusted computing base.

### 5. Entry-point preconditions are the caller's job and are not checked at run time. Severity: gap between model and program

`inflate_raw` and `zlib_decompress` neither test `n ≤ IN_CAP` nor `dict_n ≤ OUT_CAP`
(`Gen` lines 929 and 990; C lines 890 and 972). The theorems assume them (`hsmall`, and
`d.length ≤ 2^23` inside `DictIs`). The host establishes them (`stdio.c:50-60`), with
`dict_n = 0` when there is no dictionary, and `have_dict` set to 0 or 1. Any other host must do
the same.

There is a small inconsistency. `DictIs … none` puts no bound on `dict_n`, but the `.zs`
precondition `dict_n <= OUT_CAP` applies even when `have_dict ≠ 1`. This is harmless, because
`dict_n` is used only when `have_dict = 1`.

Fix: none needed for this host. Optionally add `dict_n ≤ 2^23` to `DictIs none`, or drop that
precondition when there is no dictionary.

### 6. `zlib_ok_is_right` doesn't say what `hl` is. Severity: cosmetic

`ZAgr` has `hl ≤ dictionary length`, but the headline drops it, and neither says
`hl = dictionary length` when FDICT is set, or `0` otherwise. The output bytes are still pinned
by `out_start = hl`, so the host's output is fully covered. Only the description of the history
prefix is loose.

Fix: same as finding 3.

### 7. Global, externally linked state with generic names. Severity: gap between model and program (minor)

The module's memory and functions have external linkage: `input`, `window`, `next`, `full`,
`lens`, `copy`, `put`, `build`, `decode` (`build/c/zlib_inflate.c:53-98`). The theorems assume
that nothing else writes these cells during a call. Calls aren't reentrant or thread-safe, and
the names can collide when the module is linked into a larger program. This doesn't matter for
the single-threaded host.

Fix: document this, or have the compiler give internal functions `static` linkage and prefix the
names of the exported ones.

### 8. What the proofs rely on from the specification. Severity: informational

The code reproduces these specification choices, and the theorems hold only relative to them:

- A dictionary is ignored when FDICT is clear.
- CINFO's window size is not enforced.
- Incomplete codes are accepted only in zlib 1.3's two cases (`Huffman.lean:71`).
- HLIT above 286 and HDIST above 30 are rejected.
- Repeat code 16 with no previous length is rejected.
- Bytes after the stream are allowed, and `consumed` reports where the stream ends.
- A distance may reach into the dictionary.

None of these is a quirk the proofs exploit. Each is a documented `DECISION`, and Python `zlib`
agreed with the program on every differential case.

## Hygiene and evidence

- The grep for `sorry|admit|axiom|native_decide|implemented_by|@[extern|unsafe|opaque` over
  `proofs/ZlibInflate*.lean` and `build/lean/Gen/ZlibInflate.lean` matches nothing except the
  gate's doc comment "without `sorry`". The only `set_option`s are `maxRecDepth` (Codes, Fixed)
  and `maxHeartbeats` (Gate).
- `lake env leanchecker --fresh ZlibInflate` exits 0 (about 77 s).
- Proof gate: `[VERIFIED] … 173 obligations, 5 authored theorems`. The gate file ends with
  `AxiomAudit.verifyModuleAxioms` for each proof module and `cliAuditGate` for `ZlibInflate`.
- `python3 -m pytest tests/test_zlib_inflate.py` passes (3 tests).
- `python3 proofs/audit/zlib_differential.py` reports 0 failures. Cases covered:
  - Raw and zlib output of exactly 8 MiB: OK.
  - 8 MiB + 1: capacity.
  - Dictionary + output = 8 MiB: OK; one byte more: capacity.
  - Input of exactly 1 MiB: OK; 1 MiB + 1: capacity.
  - A stored stream of about 1 MiB.
  - An unused 8 MiB dictionary.
  - 300 mutated random streams: acceptance, output and `consumed` all agree with Python `zlib`.
- The model itself, run in `proofs/audit/ZlibAudit.lean`, gives:
  - `"hi"` → `OK [104, 105]`.
  - A dictionary stream → `OK "hellohello"`.
  - The same stream with the wrong dictionary → `BAD`.

## Response

The suite's author (the Claude session that wrote the code and the proofs) made these changes
after reading the findings above. The report above is unchanged, apart from the paths of its two
scripts, which moved from `audit/` to `proofs/audit/`. `proofs/audit/ZlibAudit.lean` was updated
to the new statements, and still instantiates them.

| Finding | Response |
|---|---|
| 1. Raw output start | **Fixed.** `inflate_raw_correct` and `inflate_raw_ok_is_right` now state `m'.out_start 0#64 = 0#64`. `Audit.inflate_raw_ok_out_start` now just reads it off the headline. |
| 2. BAD vs FULL | **Fixed in one direction.** A `Full m` predicate (`full ≠ 0`) is carried on every too-big branch, from `put`/`copy` through codes, stored and blocks. So a valid stream with too much output is proved to give `FULL`, and two new headline theorems, `inflate_raw_bad_is_invalid` and `zlib_bad_is_invalid`, prove that `BAD` means the specification rejects. The converse is false, as the differential run shows: an invalid stream whose output overflows before its error gets `FULL`. The file header says so, and the test's assertion now explains why it holds for its inputs. |
| 3. Unused dictionary counted | **Fixed.** `ZAgr` takes the history length `historyLength dict? inp`: the dictionary's length when FDICT is set, otherwise 0. `zlib_accepts_what_spec_accepts` asks only that this plus the output fit. |
| 4. C trusted to match the model | **Open.** This belongs to the compiler, not to this suite. It is recorded as part of the trusted base. |
| 5. Entry preconditions | **No change.** The host establishes them. `DictIs none` still allows any `dict_n`, which is harmless, as the report says. |
| 6. `hl` unstated | **Fixed** with finding 3. `zlib_ok_is_right` now says the output starts at `historyLength dict? inp`. |
| 7. Global names | **No change** here. It is a compiler question (`static` linkage, prefixes). |
| 8. Specification choices | Informational; nothing to change. |

After the changes:
- The gate reports 173 obligations and 7 authored theorems, Lean 4 kernel verified.
- All seven headline theorems depend only on propext, Classical.choice and Quot.sound.
- The zlib and specification tests pass.
- `proofs/audit/zlib_differential.py` reports 0 failures.
