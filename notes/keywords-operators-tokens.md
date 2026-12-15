# Keywords, Operators & Reserved Tokens

> **Status:** Working lexical inventory distilled from `origin.pdf`. Nothing is written in stone—items are grouped by current consensus vs. open candidates and future reservations so the token budget stays tiny and 1-token locally disambiguated.

---

## 1. Core Keywords (Minimal Seed)

Minimal Zs keeps its keyword table deliberately tiny. Every top-level or statement-level declaration begins with a keyword so a parser, human, or regex can classify lines on token 1 without a symbol table.

| Keyword | Category | Role & Example | Status |
| :--- | :--- | :--- | :--- |
| `import` | Module | Explicit top-level module composition (`import frame_allocator`) | Core |
| `let` | Binding | Introduces variables and tuple bindings (`let x`, `let x = 0`, `let (q, r) = ...`) | Core |
| `fn` | Declaration | Defines a function (`fn div_mod(a, b) -> (q, r) { ... }`) | Core |
| `must` | Proof Gate | Compile-time proof obligation (`must(b != 0)`, `must(x: ValidCap)`, `must(false)`) | Core |
| `where` | Contract Sugar | Header precondition/postcondition clause (`fn f(x) -> (r) where (x > 0, r > x)`) | Core shorthand |
| `if` | Control Flow | Conditional branch (`if cond { ... }`) | Core |
| `else` | Control Flow | Alternate conditional branch (`else { ... }`) | Core |
| `while` | Control Flow | Structured loop (`while cond { ... }`) | Core |
| `return` | Control Flow | Exits function with value/tuple (`return res`, `return (q, r)`) | Core |
| `ext` | Hardware / FFI | Privileged hardware / external boundary hook (CSRs, MMIO, trap stubs, inline asm) | Core |
| `true` / `false` | Literal | Boolean truth literals (e.g., `must(false)` for dead-branch proofs) | Core |

### Candidate & Open Keywords

| Keyword | Potential Role | Tradeoff / Open Question |
| :--- | :--- | :--- |
| `type` | Named tuple/shape definition (`type Cap = (base: u64, ...)`) | Gives token-1 distinction from value bindings, vs. unifying shapes under `let Cap = ...` |
| `var` | Mutable variable binding (`var x = 0`) | Mentioned early on; undecided whether `let` allows reassignment (`let x; x = foo()`) or `let` vs. `var` splits mutability |
| `break` / `continue` | Loop control inside `while` | Useful ergonomics vs. slightly complicating structured loop verification in Lean 4 |
| `and` / `or` / `not` | Logical boolean operators | Could cleanly separate logical connectives from bitwise `&`, `|`, `~` ( vs. `&&`, `||`, `!`) |
| `addr` | Builtin address-of (`addr(x)`) | Candidate alternative to `&x` or `x.&` so `&` stays 100% bitwise AND |

### Considered & Set Aside (Context Notes)

- `struct` — Superseded once named tuple definitions `(base: u64, size: u64, perms: u64)` unified tuples and records.
- `assert` — Set aside due to dual baggage (runtime debug panic deleted by `-DNDEBUG` in C/Rust vs. unproven axiom in SMT solvers).
- `require` / `prove` / `ensure` / `verify` / `check` — Evaluated for contracts; folded into `must` + variable-ownership rules.

---

## 2. Brackets & Delimiters

Every bracket pair has a **single, non-overlapping structural job**:

| Pair | Exclusive Role | Examples |
| :--- | :--- | :--- |
| `( ... )` | Tuple Definitions (declarations), Tuple Instances (initializers), Call Parameter Frames, Value Grouping | `fn f(a: u64) -> (r: u64)`, `let t = (1, 2)`, `foo(a, b)`, `2 * (1 + 2)` |
| `[ ... ]` | Contiguous homogeneous arrays, memory regions, and pointer/element indexing | `mem[addr]`, `ptr[0]`, `[1, 2, 3]` |
| `{ ... }` | Executable statement blocks **only** (never struct or data literals) | `fn f() { ... }`, `if c { ... }` |

### Comments & Line Termination

| Token | Role | Notes |
| :--- | :--- | :--- |
| `// ...` | Single-line comment | Standard C/Rust style |
| `/* ... */` | Block comment | Candidate (potentially nestable like Rust/Swift) |
| `\n` (Newline) | Default statement terminator | Eliminates semicolon clutter; statements cannot accidentally run together via ML space-application |
| `;` | Optional inline statement separator | Used only when placing two statements on a single line |

---

## 3. Structural Punctuation & Special Sigils

| Token | Role | Examples & Disambiguation Notes |
| :--- | :--- | :--- |
| `=` | Binding / assignment | `let x = 5`, `ptr[0].perms = 1` |
| `:` | Predicate / shape assertion & named field label | `x: u64`, `must(c: ValidCap)`, `(base: 0x1000, size: 4096)` — always *postfix* after the identifier |
| `,` | Element / clause separator | Separates tuple slots, call arguments, array elements, and `where (...)` predicates |
| `.` | Field projection | `cap.base`, `ptr[0].base` (and potentially positional `t.0` / `t.1`) |
| `->` | Function return signature | `fn alloc(align: u64) -> (addr: u64)` — **never** used for C pointer member access |
| `#` | "Hash" — reference-of (prefix) & reference-type (postfix) | `#x` (instance ref), `#foo` (function ref), `#Foo` (type ref), `p: Foo#` (ref type) — see [hash-and-at.md](hash-and-at.md) |
| `@` | "At" — dereference / value-at-hash | `@p` (value/place at `p`), `@fn_ref(a, b)` (indirect call). *Note: earlier `@t` tuple-unwrap role collides here and is punted—see [hash-and-at.md](hash-and-at.md)* |

---

## 4. Arithmetic, Bitwise & Comparison Operators

All binary math and comparison operators keep deterministic fixed-width machine semantics (zero Undefined Behavior).

### Arithmetic

| Operator | Operation | Notes |
| :--- | :--- | :--- |
| `+` | Addition | Fixed-width word addition (wrapping vs. `must`-checked bounds to lock down) |
| `-` | Subtraction / Unary negation | Binary `a - b` and prefix `-x` |
| `*` | Multiplication **only** | **100% multiplication everywhere**—never pointer dereference, never tuple splat |
| `/` | Division | Typically guarded by `must(b != 0)` |
| `%` | Remainder / Modulo | Typically guarded by `must(b != 0)` |

### Bitwise & Shifts

| Operator | Operation | Notes |
| :--- | :--- | :--- |
| `&` | Bitwise AND | `cap.perms & 7` *(Note: see open question on `&x` address-of and boolean `&&`)* |
| `\|` | Bitwise OR | `flags \| 1` |
| `^` | Bitwise XOR | `a ^ b` |
| `~` | Bitwise NOT (unary) | `child.perms & ~parent.perms` |
| `<<` | Bitwise left shift | `1 << shift` |
| `>>` | Bitwise right shift | Logical vs. arithmetic shift depends on unsigned/signed word domain |

### Comparisons & Logical Connectives

| Operator | Operation | Notes |
| :--- | :--- | :--- |
| `==` | Equality | `a == q * b + r` |
| `!=` | Inequality | `slot_ptr != 0` |
| `<` | Less than | **Strictly comparison**—never opens a generic `<T>` bracket |
| `>` | Greater than | **Strictly comparison**—never closes a generic `<T>` bracket |
| `<=` | Less than or equal | `base + size <= max` |
| `>=` | Greater than or equal | `base >= parent_base` |
| `&&` / `\|\|` / `!` *(Open)* | Logical AND / OR / NOT | `origin.pdf` examples used `&` in `if (a != 0) & (b == 0)`; decide whether to add short-circuit `&&`/`\|\|`/`!` or `and`/`or`/`not` |

---

## 5. Open Operator & Primitive Choices

| Feature | Candidates Under Consideration | Notes |
| :--- | :--- | :--- |
| **References / Pointers** | `#` & `@` ("hash-at") vs. `ptr[0]` / `&x` / `x.&` / `addr(x)` | `#x` / `Foo#` / `@p` cleanly avoids `&` and `*` collisions; tuple interactions (`@p.field`, tuple splat vs. deref) punted in [hash-and-at.md](hash-and-at.md) |
| **Tuple Unwrap / Splat** | `..t` / `...t` vs. `@t` *(punted)* | `@t` was proposed in `origin.pdf`, but collides if `@p` means dereference `#`; punted until tuple + `#`/`@` design is revisited |
| **Slices / Ranges** | `..` (`buf[0..16]`) | Mentioned for contiguous array slicing; watch overlap if `..t` is considered for tuple splatting |
| **Base Machine Shapes** | `Word`, `u64` (plus `u8`, `u16`, `u32`, `i64`, `bool`) | Whether these are built-in reserved identifiers or standard prelude predicates for `must(x: u64)` |

---

## 6. Reserved Tokens (Future Language Growth)

To preserve 1-token local disambiguation as Zensin grows, these multi-character and quote tokens are good candidates to **reserve now** (disallowing accidental collision) even if unused in Minimal Zs:

| Reserved Token / Pair | Reserved Future Purpose |
| :--- | :--- |
| `#[ ... ]` | Hardware layout attributes, section placement, alignment directives (`#[align(4096)]` — *check lexical interaction with prefix `#` + `[...]`) |
| `{| ... |}` or `[: ... :]` | Explicit compile-time / meta / ghost brackets if ever needed without touching `< >` |
| `"..."` | String / byte-array literals (not needed in minimal kernel seed, reserved for later) |
| `'...'` | Character / byte literals |
| `` `...` `` | Raw identifiers or compile-time template/syntax blocks |

---

## 7. Explicitly Avoided Syntax ("Anti-Tokens")

To keep parsing context-free without a symbol table, Zensin intentionally avoids:
- **Angle-bracket generics (`Foo<T>`, `foo::<T>()`)** — Collides with `<` / `>` comparisons and `>>` shifts; type/compile-time parameters can use standard `(...)` or `[...]` instead.
- **Prefix pointer dereference (`*ptr`)** — Collides visually and lexically with `*` multiplication and forces `(*ptr).field` / `ptr->field` warts.
- **Prefix type declarations (`Type var;`)** — Causes C's `A * B;` `typedef` ambiguity.
- **Brace struct literals (`Foo { a: 1 }`)** — Collides with `if x == Foo { ... }` code blocks.
- **Juxtaposition function calls (`foo x`)** — Collides with `foo - x` in a newline-terminated imperative grammar.
