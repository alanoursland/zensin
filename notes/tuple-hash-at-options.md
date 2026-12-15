# Fixed records, references and byte I/O

**Milestone D selects Option 3.** Native `struct` declarations describe a fixed view over contiguous words. The parser recognizes the `struct` keyword and an optional `.field` immediately after `]` with one token of lookahead. Type lookup happens during checking. Prefix `#` takes a reference to the entire selected place and prefix `@` dereferences it. There is no implicit pointer chase, tuple splat, record literal or whole-row copy.

## Record layout

```zs
pred Access(x: u64) { x < 8 }

struct Cap {
    base: u64
    perms: Access
    hits: u64
}

mem caps[16]: Cap

fn record_hit(i: u64, rights: Access) -> u64 where (i < 16) {
    caps[i].perms = rights
    let p: u64# = #caps[i].hits
    @p = @p + 1
    return @p
}
```

- A layout has one or more distinct named fields, separated by commas or newlines. Each occupies one word in declaration order. An omitted type defaults to `u64`. A field accepts `u64`, `Word` or a unary predicate on a word. Each `mem` declaration allocates its own zero-initialized storage. Layouts and their regions can be imported.
- `caps` has 16 rows and 48 words. `caps[i].hits` selects slot `i * 3 + 2`. The checker rejects capacities that overflow a word. Each load, store and hash requires a proof of the **logical** bound `i < 16` before address arithmetic. Checking only the wrapped physical index would allow aliases.
- The same projection feeds Lean, C, Rust and the simulator. In [CoreSemantics.lean](../lean/Zensin/CoreSemantics.lean), `record_slot_exact` proves the physical index is in bounds without wraparound and `State.record_field_isolation` proves writes preserve other fields and rows.
- A refined store adds a `FIELD_PRED` obligation. A read yields a word because the initial zero may fail the predicate. Taking `#caps[i].perms` or accessing a backing word by raw index is rejected. Unrefined fields support the ordinary `MemRef` laws and `u64#` ABI.

The [Sv39 example](../examples/sv39_mmu_grown.zs) uses a native four-word ASID layout. Legacy `.zsg` tables delegate to these layouts. Bitfields can still be expanded separately.

## External byte buffers

```zs
mem packet[256]: u8
ext fn receive(dst: mut_bytes(n), n: u64) -> (got: u64) where (got <= n)
ext fn transmit(src: bytes(n), n: u64) -> (sent: u64) where (sent <= n)
```

The [echo example](../examples/byte_io.zs) calls `receive(#packet[off], count)` and transmits only the returned number of bytes. `u8` is a storage type. Loads zero-extend to `u64` and stores require `value < 256` (`BYTE_RANGE`).

| External parameter | C11 | Rust | Python hook |
| --- | --- | --- | --- |
| `src: bytes(n)` | `const uint8_t *` | `*const u8` | read-only `memoryview` |
| `dst: mut_bytes(n)` | `uint8_t *` | `*mut u8` | writable `memoryview` |
| `n: u64` | `uint64_t` | `u64` | integer byte count |

- The annotation names a word parameter in the same signature. Its position and the buffer direction are part of the imported contract. There are no hidden ABI arguments. Use scalar parameters and the result in `where` clauses.
- A byte address is valid only as a direct external argument. Bind side-effecting arguments to locals first. The caller proves `off < capacity` and `n <= capacity - off` (`SLICE_BOUNDS`). A zero-length transfer still needs a live base cell. `byte_slice_in_bounds` proves each accessed byte lies inside the region.
- The generated Lean model exposes bounded `ByteSlice.get` and `MutByteSlice.set`. The simulator releases its views on return. Capture a count loaded from writable memory in a local if a later proof needs its original value.
- **Host trust boundary.** External code must use the borrowed pointers only during the call, access only the specified windows, and honor result contracts. The core `evalExtPre` checks the windows. `ExtConforms` requires `ByteEffects`, which preserves active stack slots and limits changed cells to the union of writable windows with byte-sized results. The compiler does not verify the host implementation. Overlapping windows carry no disjointness guarantee.

## Original design comparison

---

## Recap of the Two Core Frictions

1. **Splat vs. Dereference Collision:**
   If `#c` wraps `c` into a reference and `@p` dereferences `p`, then `@` cannot *also* unpack tuple slots (`let pair = (@p1, @p2)` would be ambiguous between a 2-tuple of dereferenced structs and a flattened 6-tuple of scalars).
2. **Field Projection Precedence (`@p.perms` vs. `@n.next`):**
   With prefix `@` and `.`, either `@p.perms` parses wrong as `@(p.perms)` (forcing `(@p).perms` everywhere, C's `*p.perms` headache), or chaining linked pointers (`Node#`) tangles parentheses.

---

## Option 1: Postfix Dereference `p@` + Explicit Splat `..t`

Keep `#` as prefix reference-of (`#x`, `#c.perms`, `#foo`, `#Foo`) and postfix reference-type (`Cap#`), while moving **`@` to postfix position** (`p@`) and giving tuple splatting **`..t`**:

```zs
type Cap = (base: u64, size: u64, perms: u64)

fn clear_perms(p: Cap#) {
    p@.perms = 0
}

fn walk_second(head: Node#) -> (val: u64) {
    return head@.next@.val      // Strictly left-to-right, zero parens!
}

let c = (0x1000, 4096, 3)
let p = #c                      // Cap#
let f = #c.perms                // u64#  (`.` binds tighter than prefix `#`)
let g = #p@.perms               // u64#  (deref `p`, project `.perms`, take hash!)

revoke(c)                       // 1 arg: Cap
revoke(p@)                      // 1 arg: Cap (dereferenced)
raw_grant(..c)                  // 3 args: 0x1000, 4096, 3
raw_grant(..p@)                 // Deref `p`, then splat into 3 args!
```

### Pros
- **Zero parentheses** on arbitrarily deep pointer/struct chains (`head@.next@.val`).
- **Every memory dereference is visually explicit** (`@` appears at the exact step the pointer load occurs—great for microkernel auditing).
- Indirect function calls read cleanly left-to-right too: `table[irq]@(arg0, arg1)`.
- Zero ambiguity between `(p1@, p2@)` (2-tuple of `Cap`s) and `(..p1@, ..p2@)` (flattened 6-tuple of `u64`s).

### Cons
- Slight visual asymmetry between prefix `#x` ("hash of `x`") and postfix `p@` ("at `p`"), though English reads `"p at .perms"` / `"value at p"` reasonably fast once learned.

---

## Option 2: Prefix `@p` + Auto-Dereferencing `.` + Explicit Splat `..t`

Keep `@p` as **prefix** dereference (for whole-value reads/writes `@p = new_cap` and scalar pointers `@count_ptr = @count_ptr + 1`), allow `.` on a tuple hash `p: Cap#` to **auto-dereference** (like Rust, Go, and Odin), and use `..t` for tuple splatting:

```zs
fn clear_perms(p: Cap#) {
    p.perms = 0                 // `p` is `Cap#`, which has no fields -> auto-derefs!
}

fn walk_second(head: Node#) -> (val: u64) {
    return head.next.val        // Cleanest to read, though hides 2 pointer loads
}

let c = (0x1000, 4096, 3)
let p = #c
revoke(@p)                      // Whole-tuple deref uses prefix `@p`
raw_grant(..@p)                 // Deref `p`, then splat into 3 args
```

### Pros
- Keeps prefix symmetry between `#x` and `@p` (`@#x == x`).
- Very familiar ergonomics for Rust/Go engineers (`p.perms`).

### Cons
- **Hides pointer loads behind `.`:** looking at `a.b.c` in kernel code, you cannot tell without checking types whether `a.b.c` reads 1 word from a contiguous 3-word struct or chases 3 separate memory pointers across page tables.
- Requires knowing `p`'s shape (`Cap#` vs. `Cap##`) during lowering (cannot lower `p.perms` purely syntactically before type/shape resolution).

---

## Option 3: "Grow Structs in Zs" — Strided Word Views / Lenses Over `[ ... ]`

What if Minimal Zs **doesn't build tuples into the seed grammar at all**, and instead grows structured records over contiguous word arrays (`u64[N]`) and field constants/macros—just like Forth and BCPL?

```zs
const CAP_BASE  = 0
const CAP_SIZE  = 1
const CAP_PERMS = 2

// A capability table is flat contiguous memory, or a 3-word local array `let c: u64[3]`
fn clear_perms(cap_slot: u64#) {
    // Or `cap_mem[slot_base + CAP_PERMS] = 0`
}
```

And later, a verified Zs syntax grower expands `struct Cap { base, size, perms }` into typed slot offsets + Lean `structure` projections!

### Pros
- Keeps the seed parser and C/Python/Lean lowering radically tiny.
- Forces zero premature commitment on tuple syntax while writing real microkernel prototypes.

### Cons
- More verbose for everyday multi-return functions (`div_mod` returning `(q, r)` either takes out-pointers `q_out: u64#, r_out: u64#` or waits for return-tuple sugar).

---

## Summary Matrix

| Criterion | Option 1: Postfix `p@` + `..t` | Option 2: Prefix `@p` + Auto-`. ` + `..t` | Option 3: Word Arrays First, Grow Later |
| :--- | :--- | :--- | :--- |
| **1-Token Local Disambiguation** | 100% syntactic (no type lookup needed!) | Needs type info to know if `.` derefs | 100% syntactic |
| **Pointer-Load Visibility in Kernel** | Explicit `@` on every load | Hidden inside `.` | Explicit `[idx]` / `@` |
| **Chaining Ergonomics (`Node#`)** | `head@.next@.val` | `head.next.val` | `nodes[curr + NEXT]` |
| **Whole-Value Symmetry** | `@` postfix (`#x` -> `p@`) | `#` & `@` both prefix (`@#x`) | `#` & `@` both prefix (`@#x`) |
