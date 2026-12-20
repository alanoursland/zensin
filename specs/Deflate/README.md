# DEFLATE and zlib specification

A specification of the DEFLATE compressed data format, [RFC 1951](https://www.rfc-editor.org/rfc/rfc1951), and of the zlib format that wraps it, [RFC 1950](https://www.rfc-editor.org/rfc/rfc1950), in Lean. `Deflate.inflate` says what a DEFLATE stream decodes to, or that it is rejected, and how many bytes of the input the stream takes up. `Deflate.Zlib.decompress` says the same of a zlib stream, given the preset dictionary the caller knows, if any.

```lean
def inflate (input : List UInt8) : Except Error Decoded
def Zlib.decompress (dictionary : Option (List UInt8)) (input : List UInt8) : Except Zlib.Error Zlib.Decompressed
```

It accepts exactly the streams that zlib 1.3 accepts, and decodes them the same way, when zlib is used as most software uses it: with `windowBits` 15 for zlib streams and −15 for raw DEFLATE streams, as the tests do. Where that differs from the RFC's text, the specification follows zlib, and says so. It is written to be read and checked against the RFC, not to be fast. A decoder written in Zensin is meant to be proved to agree with it.

## Files

| File | RFC 1951 | Contents |
|---|---|---|
| [`Bits.lean`](Bits.lean) | §3.1.1 | Errors, the bit order, and reading data elements |
| [`Huffman.lean`](Huffman.lean) | §3.2.2 | Codes from code lengths, which code lengths are allowed, and reading a symbol |
| [`Tables.lean`](Tables.lean) | §3.2.5–3.2.7 | Length and distance ranges, the fixed codes, the order of code-length lengths |
| [`Progress.lean`](Progress.lean) | | Decoding steps never add input, and some always read a bit: why the loops end |
| [`Inflate.lean`](Inflate.lean) | §3.2.3–3.2.7 | Blocks, and `inflate` |
| [`Relation.lean`](Relation.lean) | §3.2.2–3.2.7 | The same format as rules over bits, with no loops or state: `Relation.Decodes` |
| [`Proofs/PrefixCode.lean`](Proofs/PrefixCode.lean) | §3.2.2 | Theorems: the Kraft check, prefix codes, and decoding a symbol |
| [`Proofs/Lengths.lean`](Proofs/Lengths.lean) | §3.2.6–3.2.7 | Theorems: every code the decoder uses meets the prefix-code theorems' assumptions |
| [`Proofs/WellFormedCodes.lean`](Proofs/WellFormedCodes.lean) | §3.2.2 | Theorem: the decoder reads every symbol with a well-formed code |
| [`Proofs/Examples.lean`](Proofs/Examples.lean) | §3.2.7 | Theorem: the RFC's example of repeat code 16 |
| [`Proofs/Soundness.lean`](Proofs/Soundness.lean) | §3.2.3–3.2.7 | Theorem: whatever `inflate` decodes, the rules in `Relation.lean` derive |
| [`Proofs/Completeness.lean`](Proofs/Completeness.lean) | §3.2.3–3.2.7 | Theorems: whatever the rules derive, `inflate` decodes; so the two agree exactly |
| [`Checksum.lean`](Checksum.lean) | RFC 1950 §2.1–2.2 | Adler-32 and big-endian numbers, shared by the zlib decoder and its rules |
| [`Zlib.lean`](Zlib.lean) | RFC 1950 §2 | The zlib decoder: the header, preset dictionaries, and the checksum |
| [`ZlibRelation.lean`](ZlibRelation.lean) | RFC 1950 §2.2 | The same format as rules over bytes: `Zlib.Relation.Decodes` |
| [`Proofs/ZlibAgreement.lean`](Proofs/ZlibAgreement.lean) | RFC 1950 §2.2 | Theorem: `decompress` accepts exactly what the zlib rules derive (`decompress_iff`) |
| [`Proofs/Adler.lean`](Proofs/Adler.lean) | RFC 1950 §2.2 | Theorem: the Adler-32 that `decompress` computes is the RFC's definition |
| [`AUDIT.md`](AUDIT.md) | | An audit of the specification against both RFCs |
| [`audit/`](audit) | | The audit's scripts: quotations and tables checked against the RFCs' text |
| [`Cli.lean`](Cli.lean) | | The `deflate-spec` executable that the tests run, for DEFLATE or zlib streams |

## Provenance

This specification is written from RFC 1951, [its errata](https://www.rfc-editor.org/errata/rfc1951) 7764 and 8429, §2 of RFC 1950 (which has [no errata](https://www.rfc-editor.org/errata/rfc1950)), and black-box tests of zlib 1.3. No other implementation or specification of DEFLATE or zlib was consulted while writing it, and no source code was read, including Rattle's, lean-zip's, zlib's and libdeflate's, and RFC 1950's own sample code in its §9.

Both errata are only "Reported": the RFC Editor hasn't verified them. The specification follows them because each is the only reading consistent with the rest of the RFC, and zlib agrees with both. The notes of erratum 7764 link to the source code of a DEFLATE tool; those links weren't followed.

Four decisions below follow zlib's behavior instead of the RFC's text. That behavior was found only by running zlib, through Python's `zlib` module, on streams built for the purpose, as the tests ([DEFLATE](../../tests/test_deflate_spec.py), [zlib](../../tests/test_zlib_spec.py)) do. Behavior isn't covered by copyright, so following it carries no license obligation, and zlib's own license is permissive in any case.

It depends only on Lean's core library.

## License

The Lean files are under the MIT License in the repository's [`LICENSE`](../../LICENSE). They are also a translation of parts of RFC 1951, or of RFC 1950 in `Checksum.lean`, `Zlib.lean` and `ZlibRelation.lean`, so each one carries the notice of the RFC it translates. Both notices allow translations if they are kept and if substantive changes are marked:

> Copyright (c) 1996 L. Peter Deutsch
>
> Permission is granted to copy and distribute this document for any purpose and without charge, including translations into other languages and incorporation into compilations, provided that the copyright notice and this notice are preserved, and that any substantive changes or deletions from the original are clearly marked.

RFC 1950's notice is the same, with "Copyright (c) 1996 L. Peter Deutsch and Jean-Loup Gailly".

Each choice below is marked `DECISION` where the code makes it, and each that follows zlib instead of the RFC is marked `DECISION (zlib)`.

## Decisions

The RFC leaves these cases open, or contradicts itself. Each row is tested in [`tests/test_deflate_spec.py`](../../tests/test_deflate_spec.py), which checks that zlib 1.3 accepts or rejects each test stream as the specification does.

The rule behind them: match zlib, the decoder that most software uses, so that a verified decoder and zlib never disagree about whether a stream is valid or what it decodes to. A disagreement between two decoders is a known source of security bugs. In three rows of the DEFLATE table, and one of the zlib table, marked **(zlib)**, matching zlib means departing from the RFC's text, and the "RFC-strict reading" column shows what following the text would mean instead.

| Case | RFC 1951 | RFC-strict reading | This specification, matching zlib 1.3 |
|---|---|---|---|
| Bit order of extra bits | §3.1.1: least-significant bit first; §3.2.5: most-significant bit first | Least-significant bit first, as erratum 7764 proposes | The same |
| Padding bits before a stored block | "ignored" (§3.2.4) | Ignored, whatever their values | The same |
| Lengths that don't form a prefix code | Not covered | Rejected | The same |
| **(zlib)** Incomplete codes, with unused bit patterns | Mentioned only for one distance code of length 1, "with one unused code" (§3.2.7) | Two readings. (a) Accepted, since they still form prefix codes; an unused pattern in the data is rejected. (b) Rejected, since §3.2.2 calls them Huffman codes, which are complete, and §3.2.7 names one exception, which suggests there are no others | Rejected, except a literal/length or distance code that is a single code of length 1, and a distance code with no codes. A code-length code must be complete |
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

In short, the specification rejects 31 or 32 distance codes, which the RFC-strict reading accepts, and accepts length 258 as symbol 284, which it rejects. For incomplete codes it depends on the reading: under (a) the specification rejects most incomplete codes that the RFC allows; under (b) it agrees with the RFC except that it also accepts a single literal/length code of length 1, which the RFC doesn't mention.

Only rejecting a stream the RFC allows breaks compliance: §3.3 requires a decompressor to accept "the full range of possible values", and says nothing against accepting more. So the HDIST row departs from compliance under any reading, the incomplete-codes row only under reading (a), and accepting 284 with extra bits 31 never does. Streams from zlib's compressor never fall into any of them in the tests, so the departures only affect streams from other encoders and damaged data.

### The zlib wrapper (RFC 1950)

Each row is tested in [`tests/test_zlib_spec.py`](../../tests/test_zlib_spec.py), the same way.

| Case | RFC 1950 | RFC-strict reading | This specification, matching zlib 1.3 |
|---|---|---|---|
| CM other than 8 | Must be rejected (§2.3) | Rejected | The same |
| CINFO above 7 | "not allowed" (§2.2) | Rejected | The same |
| FCHECK | CMF * 256 + FLG must be a multiple of 31 (§2.2) | Rejected otherwise | The same. FCHECK is checked first, since it covers both bytes, then CM, then CINFO |
| FLEVEL | "may ignore" (§2.3) | Ignored | The same |
| **(zlib)** A distance farther back than CINFO's window | CINFO is "the base-2 logarithm of the LZ77 window size, minus eight" (§2.2); incorrect CMF values must be rejected (§2.3) | Rejected, since CINFO is then incorrect | Accepted, if DEFLATE allows the distance |
| FDICT set, no dictionary known | Must be rejected (§2.3) | Rejected | The same; the caller passes `none` |
| FDICT set, DICTID not the dictionary's Adler-32 | Must be rejected (§2.3) | Rejected | The same |
| A dictionary given, FDICT clear | Not covered | Ignored | The same |
| Copies into the dictionary | Allowed (RFC 1951 §3.2.3) | Allowed | The same, as far back as 32768 bytes, which can go past the start of the output into the dictionary |
| ADLER32 | Over the data, "excluding any dictionary data" (§2.2); must be checked (§2.3) | Rejected if wrong | The same |
| Input after ADLER32 | "not part of the zlib stream" (§2.2) | Not part of the stream | The same; `consumed` ends at ADLER32 |
| Input that ends before ADLER32 | Not covered | Rejected | The same |

The one **(zlib)** row accepts streams that the strict reading rejects. zlib's compressor never writes such a stream, since it declares a window at least as large as the distances it uses.

zlib's behavior can change between versions, and forks such as zlib-ng may differ. These rows, in both tables, describe zlib 1.3, used with `windowBits` 15, or −15 for raw streams: Python's defaults. With `windowBits` 0, which takes the window size from the zlib header, zlib does enforce CINFO, but whether it rejects a stream then depends on how the caller buffers the output: a stream with CINFO 0 and a copy from 300 bytes back is accepted if decompressed in one call, and rejected as "too far back" if read 64 output bytes at a time. That isn't a property of the stream, so no specification can match it. The tests refuse to run against any zlib whose version isn't 1.3.x, and say why, so a different zlib can't produce misleading failures. To move to another version, check each **(zlib)** row against it, then update `ORACLE_VERSION` in the tests.

## What is proved, and what is trusted

Proved now, in the files above. The proofs use no axioms beyond Lean's standard three (`propext`, `Classical.choice`, `Quot.sound`).

- §3.2.2's two worked examples give the codes that the RFC shows, and §3.2.7's example of repeat code 16 expands to the 12 code lengths that it shows (`codeLengths_example`).
- The fixed literal/length code gives the codes in §3.2.6's table, and both fixed codes are complete.
- The length and distance tables have 29 and 30 rows, cover 3–258 and 1–32768 without gaps (284's and 285's ranges both contain 258), and their extra bits exactly cover their ranges.

In [`Proofs/PrefixCode.lean`](Proofs/PrefixCode.lean), for any code lengths of at most 15 bits:

- **The Kraft check is exact.** `kraftSum lens ≤ 2^15` holds exactly when every code that §3.2.2 assigns fits in its length (`kraftSum_le_iff_codes_fit`). When it fails, some symbol's code doesn't fit (`exists_code_not_fit`), so rejecting oversubscribed lengths rejects exactly the lengths that §3.2.2's construction can't handle.
- **The codes form a prefix code.** If the lengths aren't oversubscribed, no symbol's code is a prefix of another's (`prefixFree`).
- **Decoding reads the right symbol.** If the bits begin with symbol `s`'s code, `decodeFrom` returns `s` and consumes exactly that code's length (`decodeFrom_ofLens`), and so does `decodeSymbol` as a decoding step (`decodeSymbol_ofLens`). Whatever `decodeFrom` returns is a symbol whose code begins the bits, with no assumption about the lengths (`decodeFrom_sound`). Together with `prefixFree`, that symbol is the only one whose code begins the bits.

These are the facts every decoder proof builds on.

**Every code the decoder uses meets their assumptions.** In [`Proofs/Lengths.lean`](Proofs/Lengths.lean), a code is `WellFormed` when it is built from lengths of at most 15 whose Kraft sum is at most 2^15, and `WellFormed.decodeSymbol` gives `decodeSymbol_ofLens` for it with no further assumptions. Both fixed codes are well formed (`fixedLiteral_wellFormed`, `fixedDistance_wellFormed`). In a dynamic block, the code-length code that `dynamicCodes` reads with `codeLengthCode` is well formed, because its lengths are 3-bit values (`codeLengthCode_wellFormed`), and so are the literal/length and distance codes, because every length that `codeLengths` gives is a code-length symbol below 16, a repeat of one, or a zero (`codeLengths_le`, `dynamicCodes_wellFormed`).

**Every symbol is read with a well-formed code.** The decoder takes the way it reads a symbol as a parameter, a `SymbolReader`, and `inflate` uses `huffman`, which is `decodeSymbol`. In [`Proofs/WellFormedCodes.lean`](Proofs/WellFormedCodes.lean), `blocks_wellFormed` and `inflateAfter_wellFormed` prove that any reader that agrees with `decodeSymbol` on well-formed codes gives the decoder the same result, on every input. So what `decodeSymbol` would do with any other code never affects `inflate` or `Zlib.decompress`. The theorem is about the decoder's own definitions, not a copy of them: if an edit made the decoder read with a code not known to be well formed, the proof would fail. Giving the fixed block an oversubscribed literal/length code, for example, breaks it.

**What `inflate` decodes, the rules allow.** [`Relation.lean`](Relation.lean) states what a valid stream is as rules over blocks and symbols, with no loops or state, meant to be read beside the RFC: `Relation.Decodes history input output consumed`. In [`Proofs/Soundness.lean`](Proofs/Soundness.lean), `inflateAfter_sound` proves that whenever `inflateAfter history input` succeeds, the rules derive the same output and the same `consumed` (`inflate_sound` for no history). The proof follows the decoder step by step: each step's bits are shown to be the ones its rule names, from the block header bits to each symbol's code word and extra bits. Changing the stored-block padding rule to count from the block's start rather than after its 3 header bits breaks it.

**What the rules allow, `inflate` decodes.** In [`Proofs/Completeness.lean`](Proofs/Completeness.lean), `inflateAfter_complete` proves the converse: if `Relation.Decodes history input output consumed`, then `inflateAfter history input` returns exactly that output and `consumed`. Together, `inflateAfter_iff` and `inflate_iff` say that the decoder and the rules define the same thing: a stream is accepted exactly when the rules derive it, with the same result. Where the rules name a symbol's code word, the decoder reads that symbol because the code is a prefix code (`decodeSymbol_ofLens`). Every code the rules use is one it covers: the fixed codes, and in a dynamic block the codes that `allowedLengths` allows, whose Kraft sum is at most 2^15 (`allowedLengths_kraftSum`), with lengths of at most 15 (`LengthSeq.le_15`). Weakening the copy rule to let a distance reach one byte before the start of the output breaks the proof, though soundness still holds.

Two corollaries make the "exactly" precise. The rules derive at most one output and one `consumed` for a stream (`decodes_unique`), and when `inflateAfter` rejects a stream, the rules derive nothing for it (`not_decodes_of_error`).

**What the agreement can't check.** The rules don't use the decoder, but they share some definitions with it: `bitsOf`, `codeOf`, `allowedLengths`, the length and distance tables, the fixed code lengths and `codeLengthOrder`. A mistake in one of them would be the same mistake on both sides, so `inflateAfter_iff` would still hold. The independent audit showed this: swapping 8 and 7 in `codeLengthOrder` built every proof. These definitions are trusted, and checked in other ways:
- the theorems in `Tables.lean` and `Huffman.lean`. Some state the RFC's columns and order a second time (`lengthRanges_columns`, `distanceRanges_columns`, `codeLengthOrder_eq`), so that a change to one copy alone fails the build. Others check §3.2.2's worked examples and §3.2.6's fixed codes.
- [`audit/tables.py`](audit/tables.py), which compares every table with the RFC's text and fails if any row differs, other than the documented row for 284.
- the tests against zlib.

**Bytes after the stream don't matter.** `inflateAfter_append`: if `inflateAfter history input` succeeds, then `inflateAfter history (input ++ extra)` gives the same output and the same `consumed`, whatever `extra` is. It follows from the two directions, since the rules never look past the stream's last bit.

**The zlib wrapper has rules too.** [`ZlibRelation.lean`](ZlibRelation.lean) states what a valid zlib stream is, field by field as RFC 1950 §2.2 lays it out: the header bytes, DICTID when FDICT is set, a DEFLATE stream that the rules in `Relation.lean` derive with the dictionary as history, and ADLER32 after it. In [`Proofs/ZlibAgreement.lean`](Proofs/ZlibAgreement.lean), `decompress_iff` proves that `Zlib.decompress` accepts exactly the streams the rules derive, with the same output and the same `consumed`. The rules share only `adler32` and `bigEndian` with the decoder, in [`Checksum.lean`](Checksum.lean). Each of four wrong changes to the rules breaks the proof: allowing CINFO 8, accepting a DICTID below the dictionary's checksum, looking for ADLER32 one byte later, or counting `consumed` one byte short.

**Adler-32 is the RFC's.** `Zlib.adler32` computes the checksum a byte at a time, reducing modulo 65521 as it goes. In [`Proofs/Adler.lean`](Proofs/Adler.lean), `adler32_eq_sums` proves it equal to §2.2's definition taken word for word: s1 is 1 plus the sum of all bytes, s2 is the sum of all s1 values, and each is reduced modulo 65521 only at the end.

**Decoding always ends.** `inflate` is a total function with no loop bound. The block loop and the compressed-data loop recur on the bits that remain, and Lean accepts them because every symbol and every block header reads at least one bit, and no step adds bits ([`Progress.lean`](Progress.lean): `decodeSymbol_readsSome`, `block_readsSome`, `compressedData_reads`). The other loops count down.

Two streams are also proved to satisfy the rules directly, as worked examples: a stored block and §3.2.3's overlapping copy (`decodes_stored_example`, `decodes_overlap_example`).

## Running it

```sh
lake build Specs deflate-spec
build/lean/.lake/bin/deflate-spec < stream.deflate > output.bin
build/lean/.lake/bin/deflate-spec --zlib < stream.zlib > output.bin
build/lean/.lake/bin/deflate-spec --zlib --dictionary dictionary.bin < stream.zlib > output.bin
python3 -m unittest discover -s tests -p "test_*_spec.py" -v
```

With no options, the executable reads a raw DEFLATE stream with no wrapper; with `--zlib`, a zlib stream, with the preset dictionary in a file if one is given. It writes the decoded data to standard output and `consumed N` to standard error, or `error NAME` to standard error with exit status 1. It reads the input as a list of bits, so it is meant for test inputs of up to a few hundred kilobytes.
