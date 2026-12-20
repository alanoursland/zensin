# Audit of the DEFLATE and zlib specification

An audit of the specification in this directory against RFC 1951, RFC 1950 and their errata, made on 2026-12-19 at the commit after `2764019`.

There were two passes. **The first is not independent**: the same author, Claude working in one session, wrote the specification and audited it. **The second is**: a separate Claude session, given only the repository, the RFCs and zlib as a black box, audited the specification without seeing the first pass until it had its own findings. Its findings, and what was done about each, are [below](#second-audit). Neither pass is by a person, and a person should still review both.

## Method

1. **Quotes.** [`audit/quotes.py`](audit/quotes.py) collects every phrase in double quotes from the Lean files and the Markdown files, and searches both RFCs' texts for each one, ignoring whitespace, line breaks and page breaks. It found two misquotations, listed under findings. Everything else it reports isn't a quotation, such as a command-line option or a term in scare quotes.
2. **Tables.** [`audit/tables.py`](audit/tables.py) parses §3.2.5's length and distance tables, §3.2.6's fixed code lengths and §3.2.7's order of code-length lengths out of the RFC's text, and compares them with `Tables.lean`. They agree in every row but one: length symbol 284, whose range ends at 258 instead of 257. That row is the deliberate **(zlib)** decision documented in `Tables.lean` and the README.
3. **Prose.** Each normative statement of RFC 1951 §3.1–3.3 and RFC 1950 §2 was read beside the code that implements it. The table below lists them.
4. **Claims.** Each statement in the README's "What is proved" section was compared with the theorem it names.
5. **Errata.** Both errata that the specification relies on were read in full on the RFC Editor's site.
6. **Tests.** New tests were added where the audit found a rule that no test covered. Each one checks the specification against zlib 1.3.

## RFC 1951

| Section | Statement | Where | Verdict |
|---|---|---|---|
| §3.1.1 | Data elements are packed least-significant bit first | `readBits` | Agrees |
| §3.1.1 | Huffman codes are packed most-significant bit first | `decodeFrom` | Agrees |
| §3.2.2 | Canonical codes from code lengths, in three steps | `blCount`, `nextCode`, `codeOf` | Agrees. Both worked examples are theorems |
| §3.2.3 | Three header bits, BFINAL then BTYPE; 11 is an error | `block`, `blockData` | Agrees |
| §3.2.3 | Blocks repeat until the one with BFINAL | `blocks` | Agrees |
| §3.2.3 | The loop of literals, <length, distance> pairs and end of block | `compressedData`, `lengthDistance` | Agrees |
| §3.2.3 | Copies may cross block boundaries and overlap, but not reach before the output | `copyMatch` | Agrees. The overlap example is a test |
| §3.2.3 | A preset dictionary's bytes may be reached by copies | `inflateAfter` | Agrees |
| §3.2.4 | Skip to a byte boundary, then LEN, NLEN, and LEN bytes | `storedBlock` | Agrees |
| §3.2.5 | Length and distance tables | `lengthRanges`, `distanceRanges` | Agrees, except the **(zlib)** row for symbol 284 |
| §3.2.5 | Extra bits are most-significant bit first | `readBits` | Follows erratum 7764 (least-significant bit first), a documented `DECISION` |
| §3.2.6 | Fixed code lengths; 286, 287, 30 and 31 never occur | `fixedLiteralLengths`, `fixedDistanceLengths`, `lengthDistance` | Agrees. They are rejected when they occur |
| §3.2.7 | Code-length alphabet: 0–15, and repeats 16, 17 and 18 with their extra bits | `codeLengths`, `repeatOf` | Agrees. The RFC's example is now a theorem, and 16 after a run of zeros now has a test |
| §3.2.7 | HLIT, HDIST and HCLEN, and the order of code-length lengths | `dynamicCodes`, `codeLengthOrder` | Agrees, except the **(zlib)** limit of 30 on HDIST + 1 |
| §3.2.7 | One distance code is encoded with one bit; "One distance code of zero bits" means no distance codes | `allowedLengths` | Agrees, with erratum 8429's reading. Any number of zero distance lengths means the same, and now has a test. Whether other incomplete codes are allowed depends on how the RFC is read; see the second audit's F2 |
| §3.2.7 | Repeats may cross from the literal/length lengths to the distance lengths | `codeLengths` | Agrees |
| §3.2.7 | Each block ends with symbol 256 | `compressedData` | Agrees. A block with no code for 256 can't end, so it is always rejected: usually because the input runs out, but sometimes first for another reason, such as a bad distance. That now has a test |
| §3.3 | A decompressor must accept the full range of values, and blocks of any size | whole specification | Agrees, except HDIST + 1 of 31 and 32: the documented departure from compliance |

## RFC 1950

| Section | Statement | Where | Verdict |
|---|---|---|---|
| §2.1 | Multi-byte numbers are most-significant byte first | `bigEndian` | Agrees |
| §2.2 | CMF: CM in bits 0–3, CINFO in bits 4–7; CINFO above 7 not allowed | `decompress` | Agrees |
| §2.2 | FLG: FCHECK in bits 0–4, FDICT in bit 5, FLEVEL in bits 6–7; CMF * 256 + FLG is a multiple of 31 | `decompress` | Agrees |
| §2.2 | DICTID follows FLG if FDICT is set, and is the dictionary's Adler-32 | `presetDictionary` | Agrees |
| §2.2 | ADLER32 follows the compressed data, over the data without the dictionary | `decompress` | Agrees |
| §2.2 | Adler-32's definition | `adler32` | Agrees; proved equal to the RFC's wording (`adler32_eq_sums`) |
| §2.2 | Data after ADLER32 isn't part of the stream | `Decompressed.consumed` | Agrees |
| §2.2 | CINFO gives the window size | `decompress` | Not enforced: the **(zlib)** decision |
| §2.3 | Check CMF, FLG and ADLER32; reject CM other than 8; reject an unknown dictionary; FLEVEL may be ignored | `decompress`, `presetDictionary` | Agrees |

## Findings

No rule was found where the specification disagrees with the RFCs other than the four documented **(zlib)** decisions and the `DECISION`s, which each state the RFC-strict reading. The findings were about documentation and test coverage. Each is fixed in the same commit as this file.

1. **Errata status.** Errata 7764 and 8429 are only "Reported", not verified by the RFC Editor. The README now says so, and why the specification follows them anyway.
2. **A loose attribution.** `dynamicCodes`'s comment attributed the phrase "One distance code of zero bits" to erratum 8429. The phrase is §3.2.7's, and the erratum reinterprets it. The comment now quotes §3.2.7 and gives the erratum's reading separately.
3. **An untested example.** §3.2.7's example of repeat code 16 wasn't checked. It is now the theorem `codeLengths_example` in [`Proofs/Examples.lean`](Proofs/Examples.lean).
4. **Untested rules.** Four tests were added to [`tests/test_deflate_spec.py`](../../tests/test_deflate_spec.py): 16 after a run of zeros repeats 0; a block with no code for symbol 256 is rejected; several zero distance lengths mean no distance codes; and a length symbol with no distance codes is rejected. zlib agrees with each.
5. **Two misquotations.** `codeLengths` quoted §3.2.7 as "All code lengths form …", where the RFC has "In other words, all code lengths form …". `Proofs/Adler.lean` joined two sentences of RFC 1950 §2.2 that aren't adjacent, leaving out "s1 is initialized to 1, s2 to zero." between them without an ellipsis. Both quotes are corrected, and `audit/quotes.py` finds no more.
6. **Provenance.** The notes of erratum 7764 link to the source code of a DEFLATE tool. The links were not followed. The README now says so.

## What a second audit should check

Both scripts take the directory that holds the RFCs' text files, which aren't in the repository:

```sh
python3 specs/Deflate/audit/quotes.py RFC_DIR
python3 specs/Deflate/audit/tables.py RFC_DIR
```

- The **(zlib)** decisions. Each rests on black-box tests of zlib 1.3 that the tests repeat. A second auditor could look for streams where zlib and the specification still differ. The mutation tests and a 20,000-stream fuzz found none, but they start from streams that zlib wrote.
- `allowedLengths`. It decides which incomplete codes are accepted. That is the rule most specific to zlib, and the one a hand-built stream is most likely to probe.
- The error that the specification reports. Only acceptance, output and `consumed` must match zlib, not the reason for a rejection. A second auditor should confirm that no caller depends on the reason.
- Anything this audit took for granted because its author wrote it.

## Second audit

By a separate Claude session on 2026-12-19, at commit `a64d137`, under the same clean-room rule: it read no implementation's source. It found no stream on which the specification and zlib 1.3 disagree about acceptance, output or `consumed`, across about 6,000 streams built by hand, mutated from zlib's output, or generated from random dynamic headers, and every zlib header that passes FCHECK (2,114, each with and without a dictionary). Its findings, each checked again before acting on it:

| | Finding | Verdict | Done |
|---|---|---|---|
| F1 | Matching zlib holds with `windowBits` 15 (−15 for raw streams), not with `windowBits` 0, where zlib enforces CINFO and its answer depends on how the caller buffers output | Confirmed: a stream with CINFO 0 and a copy from 300 bytes back is accepted in one call and rejected when read 64 output bytes at a time | The README and `Zlib.decompress` say which `windowBits` the claim is about, and why `windowBits` 0 can't be matched |
| F2 | The RFC-strict reading of incomplete codes can be argued the other way: §3.2.2 calls them Huffman codes, which are complete, and §3.2.7 names a single exception | Agreed: both readings are fair | The README's table and `allowedLengths` give both readings, and the summary says what departs from the RFC under each |
| F3 | `codeLengthCode_wellFormed` was stated about a copy of two lines of `dynamicCodes`, so nothing proved that the code-length code `dynamicCodes` uses is well formed | Confirmed | `dynamicCodes` now calls a named `codeLengthCode`, and the theorem is about it. Since then, `inflateAfter_wellFormed` proves that `inflate` reads every symbol with a well-formed code |
| F4 | zlib doesn't reject an empty code-length code at once, though `allowedLengths`'s comment implied the rule covers every case | Confirmed; zlib rejects it later, so acceptance is unchanged | The comment covers that case, and a test checks that both reject it |
| F5 | Under reading (b) of F2, row 284 should be marked as departing from the RFC, like HDIST | Disagreed: §3.3 requires accepting every valid stream, so accepting more can't break compliance; only rejecting can | The README says which rows break compliance under which reading, and why 284 doesn't |
| F6 | `truncated` is also the error when the input ends inside bits that start no code, which its description didn't say | Confirmed; the reason needn't match zlib's | `Error.truncated`'s description says so |

It also confirmed that every quotation then in the specification was accurate, that the tables match the RFC, that the theorems in `PrefixCode.lean` and `Adler.lean` say what the README says, and that the proofs use only Lean's standard axioms.

It could not check other zlib versions or forks, raw DEFLATE with a preset dictionary (the executable doesn't offer it), `windowBits` 9–14, or streams far above 100 KB.

## Third audit: the relational form

By a separate Claude session on 2026-12-20, at commit `9bb2f4c`, under the same clean-room rule. It audited `Relation.lean` against RFC 1951 §3.1.1 and §3.2.2–3.2.7, and the proofs that the rules and the decoder agree (`Soundness.lean`, `Completeness.lean`). It found no rule that departs from the RFC or the documented decisions.

Its evidence:
- **Mutations.** It made 36 wrong changes to the rules and 10 to the decoder, and each one broke a proof. Many of them change a rule's arguments, so they would break a proof whatever they meant. But the proofs use each premise on substance: the copy case needs the distance bound, for example, and the end-of-block case needs `257 ≤ s`.
- **Hand derivations.** It derived a dynamic block from the rules by hand, with a repeat code 16 that crosses into the distance lengths. It also proved that a block of type 11 has no derivation.
- **zlib.** It compared 24 hand-built streams with zlib: on acceptance, output and `consumed`, they all agree.

Its findings, each checked again before acting on it:

| | Finding | Verdict | Done |
|---|---|---|---|
| F1 | `RangeValue` cites §3.2.5 but reads extra bits least-significant bit first, which §3.2.5 contradicts, with no `DECISION` mark. The file's header listed the files that mark decisions, but not `Bits.lean`, where this one is made | Confirmed | `RangeValue` marks the decision and cites erratum 7764. The header lists `Bits.lean`, and says each decision is marked both where the decoder makes it and at the rule |
| F2 | The agreement theorems can't find a mistake in a definition the rules share with the decoder. Swapping 8 and 7 in `codeLengthOrder`, or changing three length rows so they still fit together, built every proof. The comment in `Tables.lean` that a typing mistake fails the build was wrong | Confirmed | The README and `Relation.lean` say which definitions are trusted, and how each is checked. `Tables.lean` states the tables' columns and `codeLengthOrder` a second time, typed from the RFC's text (`lengthRanges_columns`, `distanceRanges_columns`, `codeLengthOrder_eq`), and its comment says what those checks can and can't catch. `audit/tables.py` now checks `codeLengthOrder` and the fixed lengths too, and exits with status 1 if any row differs. Both of the auditor's edits now fail |
| F3 | Other decisions are only implied by the rules: 284 with extra bits 31 means 258; which incomplete codes are allowed; a repeat past the last length; every block needs symbol 256 | Confirmed | Each premise that makes one of these choices now carries a `DECISION` comment or a note in its doc comment |
| F4 | One quotation of §3.2.3's pseudocode joined lines with a comma that isn't in the RFC. `audit/quotes.py` flagged it, but hadn't been run since `Relation.lean` was added | Confirmed | The fragments are quoted separately, and `quotes.py` finds no misquotation |
| F5 | `hlit` and `hdist` meant HLIT + 257 and HDIST + 1, beside quotations where HLIT is the 5-bit field | Agreed | Renamed `nlit` and `ndist`, and the rule's doc comment explains them |
| F6 | `Relation.lean` imported the decoder, which it doesn't need | Agreed | It imports only `Tables.lean`, so the rules can't use the decoder by accident |
| F7 | Two corollaries the README relied on weren't stated: the rules derive at most one result, and a rejected stream has no derivation | Agreed | `decodes_unique` and `not_decodes_of_error` |

It could not check other zlib versions, window sizes other than 15, or raw DEFLATE with history through the executable. It relied on the build, the axioms and the mutations, not a line-by-line reading of every internal lemma.
