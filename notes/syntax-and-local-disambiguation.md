# Syntax & Local Disambiguation

> **Status:** Working notes distilled from `origin.pdf`. Ideas and directions under active exploration—nothing is written in stone.

## Core Goal: Strict Local Disambiguation (Context-Free / 1-Token Predictability)

Zensin borrows ergonomics from Python, Rust, and C (explicitly avoiding Lisp S-expressions), governed by one overriding structural constraint: **local disambiguation**.

A human reader, a tiny `LL(1)` parser, an AI diff/patch tool, or even a simple regex/grep script should be able to inspect a tiny local token window anywhere in a `.zs` file and know unambiguously what grammatical construct it is—**with zero symbol-table lookup**.

### Classic Traps Zensin Avoids

- **C / C++ `typedef` ambiguity (`A * B;`):** In C, a parser cannot tell whether `A * B` multiplies `A` by `B` or declares a pointer `B` of type `A` without consulting a global symbol table (the infamous "lexer hack").
- **C++ / Rust `< ... >` bracket collisions:** Overloading `<` and `>` as both comparison/shift operators and generic type brackets creates severe lookahead ambiguities (e.g., Rust's `::<T>` turbofish vs. `<` comparisons).
- **Rust's struct-literal vs. block ambiguity:** `if x == Foo { ... }` collides because `{ ... }` is used for both code blocks and struct literals.
- **Python's significant whitespace:** Invisible indentation breaks easily during naive copy-paste, template codegen, or automated LLM slice edits.
- **ML / Haskell space-application (`f x`):** Juxtaposition calls create subtle precedence traps in imperative languages without semicolons (e.g., `bar - x` vs. `bar(-x)`).

---

## Structural Rules for Local Disambiguation

1. **Keyword-Anchored Declarations:**
   Never start a declaration with an identifier or type name (`uint64_t x`). Every declaration begins with a short, dedicated keyword:
   - `fn` — function definition
   - `let` — variable or composite binding
   - `must` — proof / type / invariant obligation
   - *(Open option)* `type` (or `let`) — named tuple/shape definition
   - Optional type/shape constraints always appear *after* a colon (`x: u64`), never before.

2. **Explicit Braces, Zero Semicolon Noise, Zero Significant Whitespace:**
   - `{ ... }` exclusively delimits executable code blocks, surviving copy-paste, codegen, and regex transforms cleanly.
   - Statements are newline-terminated (optional `;` only if placing multiple statements on a single line).

3. **Single-Purpose Delimiters & Operators:**
   Every bracket pair and punctuation sigil has a clean, non-overlapping role so operators don't fight double or triple meanings.

---

## Candidate Punctuation & Bracket Allocation

By the end of the `origin.pdf` design exploration, punctuation settled around the following clean division of labor:

| Token | Role in Minimal Zs | Notes |
| :--- | :--- | :--- |
| `( ... )` | Parameter frames (`foo(a, b)`), Tuple Definitions/Instances, and value grouping `(1 + 2)` | Context before `(` determines Definition vs. Instance |
| `[ ... ]` | Contiguous memory & array literals / indexing (`ptr[0]`, `page_table[idx]`) | Eliminates prefix `*ptr` dereference |
| `{ ... }` | Executable statement blocks (`fn`, `if`, `while`) | Never used for struct/data literals |
| `<` `>` | Strictly comparison and bit-shift operators (`<`, `>`, `<=`, `>=`, `<<`, `>>`) | **Never** used as angle brackets |
| `*` | Strictly multiplication (`a * b`) | Freed from pointer dereference and tuple splatting |
| `#` | Hash / reference operator & reference type suffix (`#x`, `#foo`, `#Foo`, `x: Foo#`) | Replaces C's `&` and `Foo*` without colliding with bitwise `&` or `*` (see [hash-and-at.md](hash-and-at.md)) |
| `@` | "At" / dereference (`@p`, `@fn_ref(x)`) — *(earlier tuple-unwrap role `@t` now open/punted)* | Complements `#` (`@#x == x`); tuple interaction punted (see [hash-and-at.md](hash-and-at.md)) |
| `:` | Predicate / shape / field-label relation (`x: Bar`, `must(x: ValidCap)`, `base: 0x1000`) | Unifies types, predicates, and named fields |
| `&` | Bitwise AND (`a & b`) | Freed from address-of if `#x` handles references |

### Reserved Compound Delimiters for Future Growth

If Zensin later needs metadata, hardware layout directives, bit-packed literals, or ghost hints without sacrificing ASCII or local disambiguation, multi-character compound delimiters remain available:
- `/* ... */` — Block comments (potentially nestable)
- `#[ ... ]` — Attributes / hardware alignment / compiler directives (e.g., `#[align(4096)]`; *note: watch potential lexical neighbor with prefix `#` on `[...]` arrays*)
- `{| ... |}` or `[: ... :]` — Candidate compound brackets if explicit meta/spec delimiters are ever wanted
- `<< ... >>` — Candidate Erlang-style bitfield/packet literals (requires care around bit-shift `<<` / `>>`)

---

## Evolution Note: `[ ... ]` vs. `( ... )` for Tuples

The conversation explored two distinct designs before arriving at the table above:
- **Early Exploration (`[ ... ]` as Universal Tuple/Struct):** Inspired by mathematical notation (`let M = [alphabet, states, deltas, accept]`), using `[ ... ]` for tuples/records gave 1-character prefix separation from `( ... )` grouping/calls, with prefix `[` (literal) vs. postfix `arr[i]` (indexing) disambiguated by Pratt/`LL(1)` position.
- **Later Refinement (`( ... )` as Tuple/Struct, `[ ... ]` as Contiguous Array/Memory):** Moving fixed heterogeneous tuples/structs to `( ... )` aligned Zensin with standard math and Lean 4 product syntax `(a, b)`, unified named tuples `(base: u64, size: u64)` with C structs and keyword arguments, and freed `[ ... ]` to mean **100% homogeneous contiguous memory/arrays and pointer indexing** (`ptr[0]`).
