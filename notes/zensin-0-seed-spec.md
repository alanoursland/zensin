# `Zs-0`: Scalar-First Minimal Seed Specification (Experimental)

## 1. Composite layout decision

[Option 3](tuple-hash-at-options.md) adds fixed record views over contiguous words. A layout name is valid as the element type of a top-level `mem` declaration. Field selectors require an indexed row. The language has no tuple splat or automatic dereference.

## 2. Value Universe in `Zs-0`

Every runtime value in `Zs-0` belongs to one of four explicit categories:

1. **Machine Word (`u64` / `Word`):**
   - Exact 64-bit unsigned integer ($0 \dots 2^{64}-1$).
   - Arithmetic (`+`, `-`, `*`) is deterministic modular 64-bit arithmetic (`BitVec 64` in Lean 4, `uint64_t` in C, `& 0xFFFF_FFFF_FFFF_FFFF` in Python).
   - Division (`/`) and remainder (`%`) require divisor $\neq 0$ (enforced via `must(b != 0)` for verified C, deterministic trap in Python).
   - Bit shifts (`<<`, `>>`) require shift count $< 64$ (enforced via `must(sh < 64)` to eliminate C shift Undefined Behavior!).
2. **Boolean (`bool`):**
   - `true` and `false`, produced by comparisons (`==`, `!=`, `<`, `<=`, `>`, `>=`) and logical connectives (`&&`, `||`, `!`).
   - Kept distinct from `u64` in conditions (`if`, `while`, `must`) so `BitVec 64` and `Prop`/`Bool` map cleanly into Lean 4 without C's implicit nonzero truthiness bugs.
3. **Fixed storage**
   - `mem slots[N]` holds words. `mem slots[N]: Row` holds `N` rows of a named `struct`. Source indices count rows. Fields occupy consecutive words. Refined fields check stores and expose word reads.
   - `mem packet[N]: u8` holds bytes. Loads return a zero-extended word and stores require a proof of `value < 256`. External parameters `bytes(n)` and `mut_bytes(n)` borrow read-only and writable windows with a separate word count.
4. **Hash / Reference (`T#`)**
   - `u64#` designates a mutable word local, array element or unrefined field (`#rows[i].hits`).
   - `(fn(u64, u64) -> u64)#` is a function reference, invoked as `(@fn_ref)(a, b)`.

---

## 3. Complete `LL(1)` Concrete Grammar of `Zs-0`

Every top-level item and every statement is disambiguated on **token 1** with zero symbol-table lookups:

```ebnf
Program     ::= ("import" IDENT NL)* TopDecl*

TopDecl     ::= PredDecl
              | ExtDecl
              | StructDecl
              | MemDecl
              | FnDecl
              | ConstDecl

ConstDecl   ::= "const" IDENT (":" Type)? "=" Expr NL
StructDecl  ::= "struct" IDENT "{" Field (("," NL* | NL) Field)* ("," NL* | NL)? "}"
Field       ::= IDENT (":" Type)?
MemDecl     ::= "mem" IDENT "[" INT "]" (":" Type)? NL
PredDecl    ::= "pred" IDENT "(" ParamList? ")" "{" Expr "}" NL
ExtDecl     ::= "ext" "fn" IDENT "(" ParamList? ")" ("->" RetSpec)? WhereClause? NL
FnDecl      ::= "fn" IDENT "(" ParamList? ")" ("->" RetSpec)? WhereClause? Block

ParamList   ::= Param ("," Param)*
Param       ::= IDENT (":" Type)?
RetSpec     ::= "(" IDENT (":" Type)? ")" | Type | "(" ")"
WhereClause ::= "where" "(" Expr ("," Expr)* ")"

Type        ::= BaseType "#"*
BaseType    ::= IDENT ("(" Expr ("," Expr)* ")")? | "fn" "(" TypeList? ")" ("->" Type)?

Block       ::= "{" NL* (Stmt NL*)* "}"

Stmt        ::= LetStmt
              | MustStmt
              | IfStmt
              | WhileStmt
              | ReturnStmt
              | AssignOrExprStmt

LetStmt     ::= "let" IDENT (":" Type)? ("=" Expr)?
MustStmt    ::= "must" "(" MustPayload ")"
MustPayload ::= IDENT ":" Type          // Predicate / shape assertion, e.g. must(addr: PageAligned)
              | Expr                    // Arbitrary boolean invariant, e.g. must(b != 0)
IfStmt      ::= "if" Expr Block ("else" (IfStmt | Block))?
WhileStmt   ::= "while" Expr ("invariant" "(" Expr ("," Expr)* ")")? Block
ReturnStmt  ::= "return" Expr?

AssignOrExprStmt ::= Place "=" Expr
                   | CallExpr

Place       ::= IDENT ("[" Expr "]" ("." IDENT)?)?
              | "@" PrimaryExpr
```

### Expression Precedence (Highest to Lowest)

| Level | Operators | Associativity | Notes |
| :---: | :--- | :---: | :--- |
| 1 | Literals, `IDENT`, `(Expr)` | — | Grouping `(a + b)` evaluates directly to inner scalar |
| 2 | `f(args)`, `arr[idx]`, `rows[i].field` | Left (postfix) | Direct static call or contiguous array indexing |
| 3 | `#place`, `@expr`, `-expr`, `~expr`, `!expr` | Right (prefix) | `#` only accepts addressable places/functions; `(@fn_ref)(args)` calls indirectly |
| 4 | `*`, `/`, `%` | Left | `*` is **100% multiplication** |
| 5 | `+`, `-` | Left | Modular 64-bit word addition/subtraction |
| 6 | `<<`, `>>` | Left | Requires shift amount `< 64` for UB-free C |
| 7 | `&` | Left | Bitwise AND |
| 8 | `^` | Left | Bitwise XOR |
| 9 | `\|` | Left | Bitwise OR |
| 10 | `==`, `!=`, `<`, `<=`, `>`, `>=` | Non-assoc | Produces `bool`; `<` and `>` never act as brackets |
| 11 | `&&` | Left | Logical short-circuit AND |
| 12 | `\|\|` | Left | Logical short-circuit OR |

Prefix operators bind after postfix expressions. `@handler(a, b)` means `@(handler(a, b))`. Use `(@handler)(a, b)` to call through a reference. `#rows[i].field` takes a lens on the selected field.

---

## 4. Static Semantics Enforced Before Codegen

1. **Definite Assignment:**
   Bare `let x` is legal; reading `x` on any control-flow path where `x` has not yet been assigned in all preceding branches is a compile-time error.
2. **No Silent Function Decay:**
   A function identifier `foo` is only legal in `foo(args)` (direct call) or `#foo` (taking a 1-word function reference). Passing bare `foo` is rejected.
3. **Addressable `#` Operands Only:**
   `#` may only target a mutable `let` variable (`#x`), a word slot (`#table[i]`), an unrefined field (`#rows[i].hits`), a function (`#foo`), or a predicate/type (`#PageAligned`). Taking `#(a + b)` or `#foo()` is rejected.
4. **Automatic Contract Ownership Classification:**
   - Entry parameter types (`x: PageAligned`), `where (...)` clauses mentioning only parameters, and leading `must(...)` statements mentioning only unmodified parameters become **Caller Preconditions**.
   - Clauses mentioning the named return variable (`-> (res: u64)`) or post-mutation locals become **Callee Obligations / Postconditions**.
   - Implicit hardware-safety obligations (array index bounds `idx < N`, division/modulo divisor `!= 0`, bit-shift amount `< 64`) are also extracted as explicit Lean 4 proof obligations (including short-circuit `&&` / `||` guards!) so verified C and `#![no_std]` Rust are guaranteed 100% free of Undefined Behavior.
5. **Strict Left-to-Right Operational Evaluation Order (CompCert-Style C11 Sequencing):**
   - `Zs-0` mandates **deterministic left-to-right evaluation** of binary operands, call targets/arguments, and assignment targets (`arr[idx_expr] = rhs_expr` evaluates `idx_expr` before `rhs_expr`).
   - Because C11 leaves subexpression evaluation order unspecified (`f() ^ (x * mem[8])` allowed `gcc -O2` to load `mem[8]` before calling `f()` during Csmith differential fuzzing!), `codegen_c.py` hoists expressions containing function calls into sequenced ANF temporaries (`__zs_t0`, `__zs_t1`), guaranteeing bit-exact agreement across Python, Lean 4, Freestanding C11, and `#![no_std]` Rust.
6. **Fixed views and byte I/O**
   - `UB_BOUNDS` uses the logical row count. `FIELD_PRED` checks a refined store. The checker rejects empty or duplicate fields, missing projections, unsupported field types, raw row references and capacity overflow.
   - Pass `#packet[off]` directly to an external `bytes(n)` or `mut_bytes(n)` parameter. The caller proves `off < N` and `n <= N - off`. A zero-length call still requires an in-bounds address. See the [ABI and host obligations](tuple-hash-at-options.md#external-byte-buffers).
