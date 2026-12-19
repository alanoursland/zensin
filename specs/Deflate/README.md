# DEFLATE specification

A specification of the DEFLATE compressed data format, [RFC 1951](https://www.rfc-editor.org/rfc/rfc1951), in Lean. `Deflate.inflate` says what a stream decodes to, or that it is rejected, and how many bytes of the input the stream takes up.

```lean
def inflate (input : List UInt8) : Except Error Decoded
```

It accepts exactly the streams that zlib 1.3 accepts, and decodes them the same way. Where that differs from the RFC's text, the specification follows zlib, and says so. It is written to be read and checked against the RFC, not to be fast. A decoder written in Zensin is meant to be proved to agree with it.

## Files

| File | RFC 1951 | Contents |
|---|---|---|
| [`Bits.lean`](Bits.lean) | §3.1.1 | Errors, the bit order, and reading data elements |
| [`Huffman.lean`](Huffman.lean) | §3.2.2 | Codes from code lengths, which code lengths are allowed, and reading a symbol |
| [`Tables.lean`](Tables.lean) | §3.2.5–3.2.7 | Length and distance ranges, the fixed codes, the order of code-length lengths |
| [`Progress.lean`](Progress.lean) | | Decoding steps never add input, and some always read a bit: why the loops end |
| [`Inflate.lean`](Inflate.lean) | §3.2.3–3.2.7 | Blocks, and `inflate` |
| [`Proofs/PrefixCode.lean`](Proofs/PrefixCode.lean) | §3.2.2 | Theorems: the Kraft check, prefix codes, and decoding a symbol |
| [`Proofs/Lengths.lean`](Proofs/Lengths.lean) | §3.2.6–3.2.7 | Theorems: every code the decoder uses meets the prefix-code theorems' assumptions |
| [`Cli.lean`](Cli.lean) | | The `deflate-spec` executable that the tests run |

## Provenance

This specification is written from RFC 1951, [its errata](https://www.rfc-editor.org/errata/rfc1951), and black-box tests of zlib 1.3. No other implementation or specification of DEFLATE was consulted while writing it, and no source code was read, including Rattle's, lean-zip's, zlib's and libdeflate's.

Three decisions below follow zlib's behavior instead of the RFC's text. That behavior was found only by running zlib, through Python's `zlib` module, on streams built for the purpose, as [the tests](../../tests/test_deflate_spec.py) do. Behavior isn't covered by copyright, so following it carries no license obligation, and zlib's own license is permissive in any case.

It depends only on Lean's core library.

## License

The Lean files are under the MIT License in the repository's [`LICENSE`](../../LICENSE). They are also a translation of parts of RFC 1951, so each one carries the RFC's notice, which allows translations if it is kept and if substantive changes are marked:

> Copyright (c) 1996 L. Peter Deutsch
>
> Permission is granted to copy and distribute this document for any purpose and without charge, including translations into other languages and incorporation into compilations, provided that the copyright notice and this notice are preserved, and that any substantive changes or deletions from the original are clearly marked.

Each choice below is marked `DECISION` where the code makes it, and each that follows zlib instead of the RFC is marked `DECISION (zlib)`.

## Decisions

The RFC leaves these cases open, or contradicts itself. Each row is tested in [`tests/test_deflate_spec.py`](../../tests/test_deflate_spec.py), which checks that zlib 1.3 accepts or rejects each test stream as the specification does.

The rule behind them: match zlib, the decoder that most software uses, so that a verified decoder and zlib never disagree about whether a stream is valid or what it decodes to. A disagreement between two decoders is a known source of security bugs. In three rows, marked **(zlib)**, matching zlib means departing from the RFC's text, and the "RFC-strict reading" column shows what following the text would mean instead.

| Case | RFC 1951 | RFC-strict reading | This specification, matching zlib 1.3 |
|---|---|---|---|
| Bit order of extra bits | §3.1.1: least-significant bit first; §3.2.5: most-significant bit first | Least-significant bit first, as erratum 7764 proposes | The same |
| Padding bits before a stored block | "ignored" (§3.2.4) | Ignored, whatever their values | The same |
| Lengths that don't form a prefix code | Not covered | Rejected | The same |
| **(zlib)** Incomplete codes, with unused bit patterns | Mentioned only for one distance code of length 1 (§3.2.7) | Accepted, since they still form prefix codes; an unused pattern in the data is rejected | Rejected, except a literal/length or distance code that is a single code of length 1, and a distance code with no codes. A code-length code must be complete |
| No distance codes | "One distance code of zero bits" (§3.2.7), clarified by erratum 8429 | Accepted; the block can only have literals | The same |
| Code-length symbol 16 first | Not covered | Rejected | The same |
| A repeat across the literal/length and distance lengths | Allowed (§3.2.7) | Allowed | The same |
| A repeat past the last length | Not covered | Rejected | The same |
| HLIT + 257 above 286 | Range 257–286 (§3.2.7) | Rejected | The same |
| **(zlib)** HDIST + 1 of 31 or 32 | Range 1–32 (§3.2.7); §3.3 requires accepting "the full range of possible values" | Accepted; distance symbols 30 and 31 are rejected only if they occur | Rejected, whatever the lengths. **This departs from RFC compliance** (§3.3) |
| Literal/length symbols 286, 287; distance symbols 30, 31 | "will never actually occur" (§3.2.6) | Rejected when they occur | The same; distance symbols 30 and 31 can only occur in fixed blocks |
| **(zlib)** Length symbol 284 with extra bits 31 | 284's range is 227–257 (§3.2.5) | Rejected; 258 has its own symbol, 285 | Accepted, as length 258 |
| A distance before the start of the output | "cannot refer past the beginning" (§3.2.3) | Rejected | The same |
| Input after the final block | Not covered | Not part of the stream | The same; `consumed` says where the stream ends, as zlib's `unused_data` does |
| Input that ends before the final block | Not covered | Rejected | The same |

In short, the specification rejects two kinds of stream that the RFC-strict reading accepts (most incomplete codes, and 31 or 32 distance codes), and accepts one that it rejects (length 258 as symbol 284). Streams from zlib's compressor never fall into any of them in the tests, so the departures only affect streams from other encoders and damaged data.

zlib's behavior can change between versions, and forks such as zlib-ng may differ. These rows describe zlib 1.3. The tests refuse to run against any zlib whose version isn't 1.3.x, and say why, so a different zlib can't produce misleading failures. To move to another version, check each **(zlib)** row against it, then update `ORACLE_VERSION` in the tests.

## What is proved, and what isn't yet

Proved now, in the files above. The proofs use no axioms beyond Lean's standard three (`propext`, `Classical.choice`, `Quot.sound`).

- §3.2.2's two worked examples give the codes that the RFC shows.
- The fixed literal/length code gives the codes in §3.2.6's table, and both fixed codes are complete.
- The length and distance tables have 29 and 30 rows, cover 3–258 and 1–32768 without gaps (284's and 285's ranges both contain 258), and their extra bits exactly cover their ranges.

In [`Proofs/PrefixCode.lean`](Proofs/PrefixCode.lean), for any code lengths of at most 15 bits:

- **The Kraft check is exact.** `kraftSum lens ≤ 2^15` holds exactly when every code that §3.2.2 assigns fits in its length (`kraftSum_le_iff_codes_fit`). When it fails, some symbol's code doesn't fit (`exists_code_not_fit`), so rejecting oversubscribed lengths rejects exactly the lengths that §3.2.2's construction can't handle.
- **The codes form a prefix code.** If the lengths aren't oversubscribed, no symbol's code is a prefix of another's (`prefixFree`).
- **Decoding reads the right symbol.** If the bits begin with symbol `s`'s code, `decodeFrom` returns `s` and consumes exactly that code's length (`decodeFrom_ofLens`), and so does `decodeSymbol` as a decoding step (`decodeSymbol_ofLens`). Whatever `decodeFrom` returns is a symbol whose code begins the bits, with no assumption about the lengths (`decodeFrom_sound`). Together with `prefixFree`, that symbol is the only one whose code begins the bits.

These are the facts every decoder proof builds on.

**Every code the decoder uses meets their assumptions.** In [`Proofs/Lengths.lean`](Proofs/Lengths.lean), a code is `WellFormed` when it is built from lengths of at most 15 whose Kraft sum is at most 2^15, and `WellFormed.decodeSymbol` gives `decodeSymbol_ofLens` for it with no further assumptions. Both fixed codes are well formed (`fixedLiteral_wellFormed`, `fixedDistance_wellFormed`). In a dynamic block, the code-length code is well formed, because its lengths are 3-bit values (`codeLengthCode_wellFormed`), and so are the literal/length and distance codes, because every length that `codeLengths` gives is a code-length symbol below 16, a repeat of one, or a zero (`codeLengths_le`, `dynamicCodes_wellFormed`).

**Decoding always ends.** `inflate` is a total function with no loop bound. The block loop and the compressed-data loop recur on the bits that remain, and Lean accepts them because every symbol and every block header reads at least one bit, and no step adds bits ([`Progress.lean`](Progress.lean): `decodeSymbol_readsSome`, `block_readsSome`, `compressedData_reads`). The other loops count down.

To do:

1. **A relational form.** A statement `Decodes input output consumed` of what a valid stream is, written as rules over blocks and symbols, and a proof that `inflate` returns exactly the streams that it describes. The executable form is what the tests check; the relational form would be what people audit.
2. **Determinism of `consumed`.** A stream followed by other bytes decodes the same way, with the same `consumed`.

## Running it

```sh
lake build Specs deflate-spec
build/lean/.lake/bin/deflate-spec < stream.deflate > output.bin
python3 -m unittest discover -s tests -p test_deflate_spec.py -v
```

The executable reads a raw DEFLATE stream with no zlib or gzip wrapper. It writes the decoded data to standard output and `consumed N` to standard error, or `error NAME` to standard error with exit status 1. It reads the input as a list of bits, so it is meant for test inputs of up to a few hundred kilobytes.
