# Hash (`#`) and At (`@`) — References & Indirection

> **Milestone D.** [Option 3](tuple-hash-at-options.md) resolves records through `mem` views. `#rows[i].field` selects a word lens, `@p` dereferences it and `(@fp)(args)` calls a function reference. The earlier tuple proposals below remain historical.

---

## 1. The Core Metaphor

`#` and `@` form a complementary pair analogous to C's `&` and `*`, without overloading arithmetic (`*`) or bitwise (`&`) operators:

- **`#` ("hash"):** Identifies an instance—producing a 1-word label, handle, or address for a real entity (`#x`).
- **`@` ("at"):** Accesses the data or entity *at* that hash (`@h`).
- **Inverse Identity:** `@(#x) == x` (mirrors C's `*&x == x` with zero operator collision).

Because Zensin uses `//` and `/* ... */` for comments (not `#`), both `#` and `@` are completely free single-character tokens with 1-token local disambiguation.

---

## 2. Prefix `#expr` vs. Postfix `Type#`

C famously tangled its pointer syntax by taking an address with `&x` while spelling the resulting pointer type with the dereference operator (`Foo*`).

With `#`, the symbol that constructs a reference also names the reference type—split cleanly by prefix vs. postfix position:

### Prefix `#expr` — "Take the hash/reference of this exact entity"
- `#x` → reference to variable/instance `x`
- `#Foo` → **type reference**: reference/handle to the type `Foo` itself (e.g., a type ID or compile-time/runtime shape handle, since shapes are first-class entities)
- `#foo` → **function reference**: reference/code-address of function `foo`

### Postfix `T#` — "The type/predicate of references to `T`"
- If `x: Foo`, then `#x` satisfies `Foo#` (`let p: Foo# = #x`).
- Nested references chain naturally: `##x` satisfies `Foo##`.
- `#Foo` satisfies `Type#` (a reference to a type).

### `@` ("At") Inverts All Three
- `@p` → accesses the `Foo` value/place at `p` (`@p = new_val`, `let v = @p`)
- `@type_ref` → refers to the type at `type_ref` (e.g., `must(x: @type_ref)`)
- `@fn_ref(args)` → performs an explicit indirect call to the function at `fn_ref`

### Local Disambiguation Check
Because `#` is **never** a binary infix operator and Zensin has no space-application (`a b`), two expressions can never sit adjacent without an operator, comma, or newline:
- `#` at the start of a term (`= #x`, `(#foo)`, `, #Foo`) is **100% prefix** (take reference).
- `#` trailing a type/shape identifier (`x: Foo#`, `-> (r: Cap##)`) is **100% postfix** (reference type).

---

## 3. Pass-by-Value vs. Pass-by-Reference & Function References (`foo` vs. `#foo`)

In Zensin, passing an argument **always passes by value** (copying its word(s) into registers/stack)—with **zero silent pointer decay**:

- **In C**, a function cannot actually be copied onto the stack, so C invented silent *function-to-pointer decay*: writing `curry(foo, x)` secretly meant `curry(&foo, x)` (making `foo`, `&foo`, and `***foo` interchangeable).
- **In Zensin:**
  1. **`foo` is the unsized function itself** (machine instructions in executable memory)—not a copyable stack value. Its only direct operation is a static call: `foo(a, b)`.
  2. **`#foo` is a 1-word reference to `foo`**—a first-class value that *can* be copied into a register, stored in a table, or passed as an argument: `curry(#foo, x)`.
  3. **Bare `foo` (without `(...)` or `#`) is malformed:** `curry(foo, x)` is rejected at compile time.

### Practical Benefits of Rejecting Silent Function Decay
1. **Eliminates "Forgot `()`" Bugs:** Accidentally writing `on_tick(get_time)` instead of `on_tick(get_time())` or leaving a bare `reset` statement fails immediately at compile time.
2. **Auditable Indirect Control Flow:** In a verified microkernel, direct static calls (`foo(x)`) and indirect register jumps (`@fn_ref(x)`) have completely different security/verification profiles. Making `#foo` and `@fn_ref(x)` explicit makes every dynamic dispatch / trap-table jump trivial to audit and grep.
3. **Consistent with Types (`Foo` vs. `#Foo`):** Just as `Foo` is a zero-byte type predicate used after `:` while `#Foo` is a 1-word value handle, `foo` is a callable function definition while `#foo` is a 1-word function handle.

---

## 4. Only Real Instances Have a Hash (No Anonymous Rvalue Hashes)

Hashes identify stored instances, not transient calculations:
- `#x`, `#foo`, `#Foo`, `#arr[i]` — valid (named/addressable entities).
- `#(1 + 2)` or `#bar()` — **malformed** (must bind `let tmp = ...` first, then take `#tmp`).

This prevents C's hidden compound-literal stack temporaries (which silently turn into dangling pointers if returned) and keeps every referenced lifetime explicit in `.zs` and Lean 4.

---

## 5. Multi-Target Meaning of `#` and `@`

Treating `#` metaphorically as an *instance hash/handle* (rather than forcing raw numeric RAM exposure everywhere) pays off across all three targets:

- **Freestanding C:** `#x` lowers directly to `&x` (1 machine address word) and `@p` lowers to `*p`—zero runtime overhead.
- **Python:** Python lacks `&local_var` on stack variables, so `#x` maps cleanly to a lightweight mutable cell/handle object without emulating a slow byte-addressed RAM array for normal code.
- **Lean 4:** Local variables don't all have to be dumped into a global byte-addressed heap; `#x` / `@p` can be modeled cleanly as typed references or functional lenses, with `must(...)` discharging non-aliasing where needed (leaving raw numeric address arithmetic isolated to explicit hardware `mem[addr]` / `ext` boundaries).

---

## 6. Punted / Open Problems: Tuple Interactions With `#` and `@`

> **Status: Punted for now.** When tuples interact with `#` and `@`, several intertwined issues show up that need deliberate resolution later:

### Problem A: Collision Between `@` as Dereference vs. `@` as Tuple Unwrap/Splat
Earlier notes (`origin.pdf` pp. 29–30) proposed `@my_cap` to unpack/splat a tuple's slots into function arguments (`raw_grant(@my_cap)`) or tuple initializers (`(@base_cap, 3)`). Once `@p` means *"dereference hash `p`"*, overloading `@` for both breaks:
- **Ambiguity in tuple literals:** If `p1, p2` are `Cap#` (or untyped variables `x`), does `let t = (@p1, @p2)` mean a **2-tuple of dereferenced `Cap`s** or a **flattened 6-tuple of `u64`s**? Neither a human nor a context-free parser can tell from `let t = (@x, 3)`.
- **Two distinct boundaries:** `#` wraps a value into a reference (inverted by `@`), whereas `( ... )` packs $N$ items into a tuple (which may want a separate unpack token like `..t` / `...t`, or a different calling model altogether).

### Problem B: Field Projection & Operator Precedence (`@p.field` vs. `@n.next`)
Suppose `p: Cap#` (hash of a tuple) and `n: Node` where `Node = (val: u64, next: Node#)` (tuple containing a hash):
- If `.` binds tighter than prefix `@` (C's `*p.field` trap), `@n.next` works (`@(n.next)`), **but** reading a field through `p: Cap#` requires awkward parens `(@p).perms` (which forced C to invent `p->perms`).
- If `@` binds tighter than `.`, chaining pointers like `Node#` (`@(@p).next`) still tangles parentheses.
- **Unresolved options to revisit later:**
  1. Postfix dereference `p@` (`p@.perms`, `n.next@`, `p@.next@.val` — strictly left-to-right, zero parens, explicit memory loads).
  2. Auto-dereferencing `.` on tuple hashes (`p.perms` automatically dereferences `Cap#` like Rust/Go, at the cost of hiding a pointer load behind `.`).
  3. Explicit `(@p).perms` parentheses (or reconsidering how tuples and references compose).

### Problem C: In-Place Field Mutation & Sub-Hashes Into Tuple Slots (`#c.perms`)
- Mutating one field through a large struct reference (e.g., a 16-word `ThreadCtx#`) via `(@ctx).pc = next_pc` must mutate that single field slot in place rather than copying all 16 words out and back.
- Taking a hash of a single field inside a tuple (`let f: u64# = #c.perms`) creates an interior pointer (`&c.perms` in C, `(record_box, slot_idx)` in Python, lens in Lean 4), which introduces partial-aliasing questions if both `#c` and `#c.perms` are active simultaneously.

### Problem D: Anonymous Tuple Rvalues & Layout Shapes
- Confirming how `#(a, b)` is banned (requiring `let t = (a, b); #t`) while keeping `(A, B)#` (1-word hash to a contiguous 2-tuple) cleanly distinct from `(A#, B#)` (2-word tuple of independent hashes).

### Problem E: Minor Lexical Neighbor With `#[ ... ]` Attributes
- If `#` is prefix "hash-of", `#[1, 2, 3]` looks like taking the hash of an array literal—meaning if compiler attributes/directives are added later, they may want a non-colliding delimiter instead of `#[align(4096)]` (unless array literals can never follow `#`).

### Problem F: Indirect Call Precedence With Prefix `@` (`@f(x)` vs. `(@f)(x)`)
- Discovered while implementing the zero-symbol-table `Zs-0` parser: looking purely at `@f(x)` without a symbol table, neither a human nor a parser can tell whether `f` is a function returning a reference (`@(f(x))`) or a variable holding a function reference (`(@f)(x)`).
- In `Zs-0`, postfix `(...)` binds tighter than prefix `@`, so indirect calls are written explicitly as `(@handler)(a, b)` (with a tailored compiler diagnostic if someone writes `@handler(a, b)` on a `Fn#` variable).
- Notably, **postfix `@`** (`handler@(a, b)` vs. `get_ptr(a, b)@`) resolves this in 1 token with zero parentheses—an additional datapoint when revisiting prefix `@p` vs. postfix `p@`.
