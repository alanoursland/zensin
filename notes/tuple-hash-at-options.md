# Reintroducing Tuples Alongside `#` and `@`: Three Candidate Designs

> **Status:** Exploratory design comparison for the punted tuple + `#`/`@` problem documented in [hash-and-at.md](hash-and-at.md). None of these is chosen yet—`Zs-0` currently runs tuple-free so these options can be evaluated cleanly without premature lock-in.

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
