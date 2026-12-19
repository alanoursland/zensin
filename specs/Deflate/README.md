# DEFLATE specification

A specification of the DEFLATE compressed data format, [RFC 1951](https://www.rfc-editor.org/rfc/rfc1951), in Lean. `Deflate.inflate` says what a stream decodes to, or that it is rejected, and how many bytes of the input the stream takes up.

```lean
def inflate (input : List UInt8) : Except Error Decoded
```

It is written to be read and checked against the RFC, not to be fast. A decoder written in Zensin is meant to be proved to agree with it.

## Files

| File | RFC 1951 | Contents |
|---|---|---|
| [`Bits.lean`](Bits.lean) | §3.1.1 | Errors, the bit order, and reading data elements |
| [`Huffman.lean`](Huffman.lean) | §3.2.2 | Codes from code lengths, the prefix-code check, and reading a symbol |
| [`Tables.lean`](Tables.lean) | §3.2.5–3.2.7 | Length and distance ranges, the fixed codes, the order of code-length lengths |
| [`Inflate.lean`](Inflate.lean) | §3.2.3–3.2.7 | Blocks, and `inflate` |
| [`Cli.lean`](Cli.lean) | | The `deflate-spec` executable that the tests run |

## Provenance

This specification is written from RFC 1951 and [its errata](https://www.rfc-editor.org/errata/rfc1951) only. No other implementation or specification of DEFLATE was consulted while writing it, including Rattle's, lean-zip's, zlib's and libdeflate's. Python's `zlib` module is used in [the tests](../../tests/test_deflate_spec.py) as a black box, to produce streams and to compare results, and the decisions below are not taken from it.

It depends only on Lean's core library.

## License

The Lean files are under the MIT License in the repository's [`LICENSE`](../../LICENSE). They are also a translation of parts of RFC 1951, so each one carries the RFC's notice, which allows translations if it is kept and if substantive changes are marked:

> Copyright (c) 1996 L. Peter Deutsch
>
> Permission is granted to copy and distribute this document for any purpose and without charge, including translations into other languages and incorporation into compilations, provided that the copyright notice and this notice are preserved, and that any substantive changes or deletions from the original are clearly marked.

Each choice below is marked `DECISION` where the code makes it.

## Decisions

The RFC leaves these cases open, or contradicts itself. Each row is tested in [`tests/test_deflate_spec.py`](../../tests/test_deflate_spec.py), which also checks what zlib does.

| Case | RFC 1951 | Decision | zlib |
|---|---|---|---|
| Bit order of extra bits | §3.1.1 says least-significant bit first; §3.2.5 says most-significant bit first | Least-significant bit first, as erratum 7764 proposes | Same |
| Padding bits before a stored block | "ignored" (§3.2.4) | Ignored, whatever their values | Same |
| Lengths that don't form a prefix code | Not covered | Rejected | Same |
| Incomplete codes, with unused bit patterns | Required for one distance code of length 1 (§3.2.7); otherwise not covered | Accepted; an unused pattern in the data is rejected | **Rejects them**, except for a single code of length 1 |
| No distance codes | "One distance code of zero bits" (§3.2.7), clarified by erratum 8429 | Accepted; the block can only have literals | Same |
| Code-length symbol 16 first | Not covered | Rejected | Same |
| A repeat across the literal/length and distance lengths | Allowed (§3.2.7) | Allowed | Same |
| A repeat past the last length | Not covered | Rejected | Same |
| HLIT + 257 above 286 | Range 257–286 (§3.2.7) | Rejected | Same |
| HDIST + 1 of 31 or 32 | Range 1–32 (§3.2.7), and §3.3 requires accepting the full range | Accepted; distance symbols 30 and 31 are rejected if they occur | **Rejects it** |
| Literal/length symbols 286, 287; distance symbols 30, 31 | "will never actually occur" (§3.2.6) | Rejected when they occur | Same |
| Length symbol 284 with extra bits 31 | Its range is 227–257 (§3.2.5) | Rejected; 258 has its own symbol, 285 | **Accepts it** as 258 |
| A distance before the start of the output | "cannot refer past the beginning" (§3.2.3) | Rejected | Same |
| Input after the final block | Not covered | Not part of the stream; `consumed` says where it ends | Same (`unused_data`) |
| Input that ends before the final block | Not covered | Rejected | Same |

The rule behind these: follow the RFC's text, and where it says nothing, accept a stream only if what it means is fully determined. That is why the specification is stricter than zlib about length 258 and more lenient about incomplete codes and 32 distance codes. In the tests, every stream from zlib's compressor decodes the same way with both, so the differences only show up in streams that other encoders or damaged data produce.

## What is proved, and what isn't yet

Proved now, in the files above:

- §3.2.2's two worked examples give the codes that the RFC shows.
- The fixed literal/length code gives the codes in §3.2.6's table, and both fixed codes pass the prefix-code check.
- The length and distance tables have 29 and 30 rows, cover 3–258 and 1–32768 without gaps, and their extra bits match their ranges, apart from symbol 284.

To do:

1. **The prefix-code check is right.** `codesFit lens` holds exactly when no code that §3.2.2 assigns is a prefix of another. With it, `decodeSymbol` returns the unique symbol whose code begins the remaining bits.
2. **The loop bounds never run out.** `Error.outOfFuel` is never the result, because every pass of each loop reads at least one bit.
3. **A relational form.** A statement `Decodes input output consumed` of what a valid stream is, written as rules over blocks and symbols, and a proof that `inflate` returns exactly the streams that it describes. The executable form is what the tests check; the relational form would be what people audit.
4. **Determinism of `consumed`.** A stream followed by other bytes decodes the same way, with the same `consumed`.

## Running it

```sh
lake build Specs deflate-spec
build/lean/.lake/bin/deflate-spec < stream.deflate > output.bin
python3 -m unittest discover -s tests -p test_deflate_spec.py -v
```

The executable reads a raw DEFLATE stream with no zlib or gzip wrapper. It writes the decoded data to standard output and `consumed N` to standard error, or `error NAME` to standard error with exit status 1. It reads the input as a list of bits, so it is meant for test inputs of up to a few hundred kilobytes.
