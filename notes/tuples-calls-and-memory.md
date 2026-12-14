# Tuples, Function Calls, `@` Unwrapping & Memory

> **Status:** Working notes distilled from `origin.pdf`. Ideas and directions under active exploration—nothing is written in stone.
>
> **Important Update (Punted):** Since `origin.pdf`, **`#` ("hash") and `@` ("at")** emerged as a complementary reference/dereference pair (`#x`, `Foo#`, `#foo`, `@p`), which collides with using `@` for tuple unwrapping (`raw_grant(@my_cap)`) and raises field-projection precedence questions (`@p.perms`). Tuple handling and its interaction with `#` / `@` are **currently punted**—see **[hash-and-at.md](hash-and-at.md)** for the full `#` / `@` design and list of open tuple problems.

## Tuple Definitions vs. Tuple Instances

A core insight from the conversation separates two roles that both use `( ... )`, determined entirely by syntactic position before `(` ever appears:

1. **Tuple Definitions (Names & Optional Constraints):**
   Appear *only* in definition contexts—`fn` parameter headers, `->` return headers, destructuring on the left of `=`, or named shape definitions:
   ```zs
   type Cap = (base: u64, size: u64, perms: u64)   // or `let Cap = ...`
   fn div_mod(a: u64, b: u64) -> (q: u64, r: u64)
   let (quot, rem) = div_mod(17, 5)
   ```
   - Slots can be positional `(a, b)` or named `(base: u64, size: u64)`, unifying tuples and C `struct` layouts into one concept.

2. **Tuple Instances & Grouping (Values):**
   Appear in value/initializer positions (right of `=` in `let` definitions, `return` values) and arithmetic grouping `(2 + 3)`:
   ```zs
   let my_cap = (0x1000, 4096, 3)
   let named_cap = (base: 0x1000, size: 4096, perms: 3)
   let total = 5 * (2 + 3)
   ```

### Physical Scalar / 1-Tuple Isomorphism

In math and machine memory, a 1-value grouped expression `(2 + 3)` and the scalar `5` have the exact same physical representation (a single 64-bit register or stack slot):
- `()` = 0 slots (`void` in C, `Unit` in Lean 4)
- `(x)` = 1 slot (physically and algebraically identical to scalar `x`; `((5)) == (5) == 5`, avoiding Python's `(x,)` trailing-comma warts)
- `(a, b)` = 2 contiguous slots (flat unboxed C `struct`, `A × B` or `structure` in Lean 4)

### Keeping Multi-Element Tuple Literals Named ("Flat Codegen Rule")

One strong pragmatic rule discussed: **restricting multi-element tuple construction to `let` initializers (and `return`) rather than nesting anonymous structs deep inside arithmetic or calls** (e.g., preferring `let child = (b, s, p); foo(child)` over `foo((b, (s + 1, p)))`):
- Gives every composite state an explicit SSA-like variable name in `.zs`.
- Keeps failed Lean 4 proof goals readable (named variables instead of deeply nested `Prod.mk` terms).
- Makes freestanding C codegen completely flat without compiler-invented `__tmp_0` struct temporaries.

---

## Function Call Parameter Frames & The `@` Unwrap Operator

### Resolving the Tuple-Passing Ambiguity

If `my_cap` is a 3-tuple `(0x1000, 4096, 3)`, what happens when you pass it to a function?
- If `fn revoke(c: Cap)` expects **1 bundled tuple**, `revoke(my_cap)` should pass `my_cap` as that single parameter.
- If `fn raw_grant(base: u64, size: u64, perms: u64)` expects **3 distinct parameters**, how do you unpack `my_cap` into those 3 slots without accidental splatting?

**Solution:** Treat `foo(...)` as a distinct **parameter-list frame**, and introduce `@` as the dedicated **tuple unwrap / pack / splice** operator:

```zs
fn raw_grant(base: u64, size: u64, perms: u64) -> () { ... }
fn revoke(c: Cap) -> () { ... }

let my_cap = (0x1000, 4096, 3)

revoke(my_cap)       // Passes 1 parameter: `c` receives bundled `my_cap`
raw_grant(@my_cap)   // Unwraps `my_cap` in place into 3 parameters!

// Partial unwrapping works naturally:
let range = (0x1000, 4096)
raw_grant(@range, 3) // Passes (0x1000, 4096, 3)
```

### Why `@` Instead of Prefix `*`?

Prefix `*my_cap` was briefly considered (by analogy to C pointer dereferencing), but rejected because `2 * (1 + 2)` vs. `foo(*t)` forces human readers and local lexers to inspect context to the left of `*` to distinguish binary multiplication from prefix tuple unwrapping—repeating C's `*` overload mistake. Giving `@` exclusive ownership of tuple unwrap/pack keeps `*` **100% multiplication everywhere**.

### Bonus Uses of `@`

1. **Packing Variadic / Forwarded Parameters in Headers:**
   ```zs
   fn forward_call(@args) {
       return target(@args)
   }
   ```
2. **Tuple Splicing / Composition in `let` Definitions:**
   Cleanly extends flat tuples without struct inheritance or C `union` hacks:
   ```zs
   let base_cap = (0x1000, 4096)
   let full_cap = (@base_cap, 3)   // Flattens to (0x1000, 4096, 3)
   ```

### Clean Mapping to Hardware ABIs & Lean 4

- **Freestanding C / RISC-V / x86-64 ABI:** `fn raw_grant(a, b, c)` passes arguments directly in CPU registers (`a0, a1, a2` / `rdi, rsi, rdx`); `raw_grant(@my_cap)` loads the 3 fields directly into argument registers with zero wrapper allocation, while `revoke(my_cap)` passes `struct Cap` as a single parameter.
- **Lean 4:** `fn foo(a, b, c)` maps cleanly to curried `def foo (a b c : Word)` (ideal for Lean tactics and `simp` lemmas), while `foo(@t)` emits `foo t.1 t.2 t.3`.

---

## Contiguous Memory, Arrays & Pointers

With `( ... )` handling heterogeneous tuples/structs and parameter frames, `[ ... ]` is dedicated exclusively to **homogeneous contiguous memory, arrays, and indexing**.

### Eliminating Prefix `*ptr` via `ptr[0]`

In C, `*ptr` is defined as `*(ptr + 0)`, i.e. `ptr[0]`. By using `[ ... ]` for all memory and pointer loads/stores:
- Dereferencing a pointer is simply `ptr[0]` (or `ptr[i]` / `mem[addr]`).
- Chaining pointer dereference with tuple field access reads cleanly left-to-right without C's `->` operator:
  ```zs
  let b = ptr[0].base
  ptr[0].perms = 1
  ```
- `*` never collides with pointer syntax.

*(Alternative also noted in discussion: Zig/Pascal-style postfix `ptr.*.base`, though `ptr[0].base` requires zero extra operators beyond `[]`.)*

### Pass-by-Address & Non-Aliasing Proofs

In microkernel code, passing a 16-word thread context by value copies 128 bytes, whereas passing its address copies 1 machine word (8 bytes).
- Taking an address: three syntax candidates remain open:
  1. Prefix `&x` (familiar from C/Rust; minor character overlap with bitwise `a & b`, analogous to unary `-x` vs. binary `a - b`)
  2. Postfix `x.&` (reads left-to-right, 100% distinct from infix `&`)
  3. Builtin `addr(x)` (zero operator punctuation overlap)
- **Verification Synergy:** When a function takes a pointer `fn save_regs(ctx_ptr)` with `must(ctx_ptr: UniquePtr(ThreadCtx))` or `must(a_ptr != b_ptr)`, the Lean 4 proof suite proves non-aliasing at compile time—allowing the Lean model to reason functionally (`ThreadCtx -> ThreadCtx`) while the C backend emits zero-copy pointer mutation (`struct ThreadCtx *ctx_ptr`).
