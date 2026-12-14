# `Zs-0`: Scalar-First Minimal Seed Specification (Experimental)

> **Status:** Experimental working specification built overnight to test Zensin's core ideas end-to-end while **punting on tuples**. Nothing here is set in stone—`Zs-0` is a concrete vertical slice designed to validate 1-token local disambiguation, `#`/`@` references, `must` contract ownership, Python fuzzing, Lean 4 obligation generation, and GCC-verified freestanding C codegen.

---

## 1. Why a Tuple-Free `Zs-0` Vertical Slice Works So Well Right Now

Because tuple interactions with `#` and `@` are intentionally punted (see [hash-and-at.md](hash-and-at.md) and [tuple-hash-at-options.md](tuple-hash-at-options.md)), `Zs-0` tests a classic systems hypothesis inspired by **BCPL, B, and Forth**:

> *How far can minimal Zensin go with 64-bit machine words, contiguous word arrays, `#`/`@` references, executable predicates, and `must`—before adding tuples at all?*

Surprisingly far:
- Physical page-frame bitmap allocators, page-table entry (PTE) bitfield encoders, capability tables stored over flat word slots, trap dispatch tables (`#handler` / `@fn_ref`), and checksummed fault-resilient handles all express cleanly without structs.
- Every `#` and `@` rule (`#x`, `#arr[i]`, `#fn_name`, `u64#`, `@p`, `@fn_ref(args)`) can be exercised and differential-tested across Python, Lean 4, and C with **zero** tuple-splatting or `.field` precedence ambiguity.

---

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
3. **Contiguous Word Array (`u64[N]`):**
   - Fixed-capacity contiguous sequence of `u64` machine words (`let bitmap: u64[8] = [0; 8]` or top-level `mem` declarations), indexed via `arr[idx]` with `must(idx < N)` bounds obligations.
4. **Hash / Reference (`T#`):**
   - `u64#` — reference to a mutable `u64` variable (`#x`) or array slot (`#arr[idx]`).
   - `fn(u64, u64) -> u64#` (or `Fn#`) — reference to a function (`#my_handler`), invoked indirectly via `@fn_ref(a, b)`.

---

## 3. Complete `LL(1)` Concrete Grammar of `Zs-0`

Every top-level item and every statement is disambiguated on **token 1** with zero symbol-table lookups:

```ebnf
Program     ::= TopDecl*

TopDecl     ::= PredDecl
              | ExtDecl
              | MemDecl
              | FnDecl
              | ConstDecl

ConstDecl   ::= "const" IDENT (":" Type)? "=" Expr NL
MemDecl     ::= "mem" IDENT "[" INT "]" NL
PredDecl    ::= "pred" IDENT "(" ParamList? ")" "{" Expr "}" NL
ExtDecl     ::= "ext" "fn" IDENT "(" ParamList? ")" ("->" RetSpec)? WhereClause? NL
FnDecl      ::= "fn" IDENT "(" ParamList? ")" ("->" RetSpec)? WhereClause? Block

ParamList   ::= Param ("," Param)*
Param       ::= IDENT (":" Type)?
RetSpec     ::= "(" IDENT (":" Type)? ")" | Type | "(" ")"
WhereClause ::= "where" "(" Expr ("," Expr)* ")"

Type        ::= BaseType "#"*
BaseType    ::= IDENT | "fn" "(" TypeList? ")" ("->" Type)?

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

Place       ::= IDENT ("[" Expr "]")?
              | "@" PrimaryExpr
```

### Expression Precedence (Highest to Lowest)

| Level | Operators | Associativity | Notes |
| :---: | :--- | :---: | :--- |
| 1 | Literals, `IDENT`, `(Expr)` | — | Grouping `(a + b)` evaluates directly to inner scalar |
| 2 | `f(args)`, `arr[idx]` | Left (postfix) | Direct static call or contiguous array indexing |
| 3 | `#place`, `@expr`, `-expr`, `~expr`, `!expr` | Right (prefix) | `#` only accepts addressable places/functions; `@fn_ref(args)` calls indirectly |
| 4 | `*`, `/`, `%` | Left | `*` is **100% multiplication** |
| 5 | `+`, `-` | Left | Modular 64-bit word addition/subtraction |
| 6 | `<<`, `>>` | Left | Requires shift amount `< 64` for UB-free C |
| 7 | `&` | Left | Bitwise AND |
| 8 | `^` | Left | Bitwise XOR |
| 9 | `\|` | Left | Bitwise OR |
| 10 | `==`, `!=`, `<`, `<=`, `>`, `>=` | Non-assoc | Produces `bool`; `<` and `>` never act as brackets |
| 11 | `&&` | Left | Logical short-circuit AND |
| 12 | `\|\|` | Left | Logical short-circuit OR |

> **Indirect Call Precedence Rule:** In `@handler(a, b)`, function-call `(a, b)` binds to the dereferenced callable `@handler` (or written `(@handler)(a, b)`), while `@arr[i]` dereferences the hash stored in `arr[i]`. To keep both unambiguous, `Zs-0` parses `@ident(args)` as an indirect call through `ident` (since `ident(args)` is a temporary return rvalue and `@` on a non-hash call can also be written `@(get_fn())(args)`).

---

## 4. Static Semantics Enforced Before Codegen

1. **Definite Assignment:**
   Bare `let x` is legal; reading `x` on any control-flow path where `x` has not yet been assigned in all preceding branches is a compile-time error.
2. **No Silent Function Decay:**
   A function identifier `foo` is only legal in `foo(args)` (direct call) or `#foo` (taking a 1-word function reference). Passing bare `foo` is rejected.
3. **Addressable `#` Operands Only:**
   `#` may only target a mutable `let` variable (`#x`), a `mem`/array slot (`#table[i]`), a function (`#foo`), or a predicate/type (`#PageAligned`). Taking `#(a + b)` or `#foo()` is rejected.
4. **Automatic Contract Ownership Classification:**
   - Entry parameter types (`x: PageAligned`), `where (...)` clauses mentioning only parameters, and leading `must(...)` statements mentioning only unmodified parameters become **Caller Preconditions**.
   - Clauses mentioning the named return variable (`-> (res: u64)`) or post-mutation locals become **Callee Obligations / Postconditions**.
   - Implicit hardware-safety obligations (array index bounds `idx < N`, division/modulo divisor `!= 0`, bit-shift amount `< 64`) are also extracted as explicit Lean 4 proof obligations (including short-circuit `&&` / `||` guards!) so verified C and `#![no_std]` Rust are guaranteed 100% free of Undefined Behavior.
5. **Strict Left-to-Right Operational Evaluation Order (CompCert-Style C11 Sequencing):**
   - `Zs-0` mandates **deterministic left-to-right evaluation** of binary operands, call targets/arguments, and assignment targets (`arr[idx_expr] = rhs_expr` evaluates `idx_expr` before `rhs_expr`).
   - Because C11 leaves subexpression evaluation order unspecified (`f() ^ (x * mem[8])` allowed `gcc -O2` to load `mem[8]` before calling `f()` during Csmith differential fuzzing!), `codegen_c.py` hoists expressions containing function calls into sequenced ANF temporaries (`__zs_t0`, `__zs_t1`), guaranteeing bit-exact agreement across Python, Lean 4, Freestanding C11, and `#![no_std]` Rust.
