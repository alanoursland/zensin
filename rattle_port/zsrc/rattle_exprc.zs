// Translated from Rattle (https://github.com/anthropics/rattle)
// Source: rattle/examples/exprc/src/lib.rt, at commit 3237c1496bb7566637d2bacf51c67d8c984d4e56
// Source: rattle/examples/exprc/src/expr.rt, at commit 3237c1496bb7566637d2bacf51c67d8c984d4e56
// Source: rattle/examples/exprc/src/evaluate.rt, at commit 3237c1496bb7566637d2bacf51c67d8c984d4e56
// Source: rattle/examples/exprc/src/assembler.rt, at commit 3237c1496bb7566637d2bacf51c67d8c984d4e56
// Source: rattle/examples/exprc/src/link.rt, at commit 3237c1496bb7566637d2bacf51c67d8c984d4e56
// Source: rattle/examples/exprc/src/elf.rt, at commit 3237c1496bb7566637d2bacf51c67d8c984d4e56
// Source: rattle/examples/exprc/cli/src/parse.rt, at commit 3237c1496bb7566637d2bacf51c67d8c984d4e56
// Copyright 2026 Anthropic PBC
// Licensed under the Apache License, Version 2.0. See LICENSE-APACHE in this folder.
// Modified: translated from Rattle to Zensin. Zensin has no enums, boxes or vectors, so the
// expression tree is a pool of nodes in `mem` arrays, each vector is a buffer with a length,
// and instructions are a tag and three words. Buffers are bounded: running out of room sets
// `full`, where Rattle would stop with out_of_memory. The executable is written into one buffer,
// code first at its final offset and the ELF header last, and the bytes of a conditional
// jump's body are patched in after the body is written. These give the same bytes as Rattle's.
// Rattle's contracts refer to its AnTT specifications, which are not ported, so they are
// dropped; the contracts here are the ones Zensin needs for memory safety.

// A compiler from postfix expressions over 64-bit words to Linux programs for x86-64. The
// program computes the expression's value and prints it, as a signed decimal, and a newline.
//
// The host puts the text in `text` and calls `exprc_parse`, then `exprc_compile` with the root
// it returns. The executable is `out[0 .. out_len[0]]`. `exprc_interpret` writes what the
// executable should print to `printed[0 .. printed_len[0]]`.

const OK = 0
const BAD = 1
const FULL = 2
const ERR = 0xFFFFFFFFFFFFFFFF

const IN_CAP = 1048576
// A text of n bytes has at most (n + 1) / 2 words.
const NODE_CAP = 524288
// Visiting a node leaves at most four tasks more than it took (evaluate.rt's `turns`).
const TASK_CAP = 2097160
const OUT_CAP = 8388608

mem text[1048576]: u8
mem out[8388608]: u8
mem out_len[1]
mem full[1]
mem printed[32]: u8
mem printed_len[1]

// ---- The language (expr.rt) -------------------------------------------------------------

// Node kinds
const CONST = 0
const UN = 1
const BIN = 2
// UnOp
const NEG = 0
const NOT = 1
// BinOp
const ADD = 0
const SUB = 1
const MUL = 2
const AND = 3
const OR = 4
const XOR = 5

// Node i is CONST with value node_val[i], UN with operator node_op[i] and operand
// node_lhs[i], or BIN with operator node_op[i] and operands node_lhs[i] and node_rhs[i].
// Operands always have smaller indices than the nodes that use them.
mem node_kind[524288]
mem node_op[524288]
mem node_val[524288]
mem node_lhs[524288]
mem node_rhs[524288]
mem node_n[1]
// Each node's value, for `exprc_interpret`.
mem value[524288]

fn un_eval(op: u64, x: u64) -> u64 {
    if op == NEG { return 0 - x }
    return ~x
}

fn bin_eval(op: u64, x: u64, y: u64) -> u64 {
    if op == ADD { return x + y }
    if op == SUB { return x - y }
    if op == MUL { return x * y }
    if op == AND { return x & y }
    if op == OR { return x | y }
    return x ^ y
}

// Rattle's `Expr::eval` recurses. Since operands come before the nodes that use them, the
// nodes up to `root` can be evaluated in order instead.
fn eval(root: u64) -> u64 where (root < NODE_CAP) {
    let i = 0
    while i <= root invariant (root < NODE_CAP) {
        let kind = node_kind[i]
        if kind == CONST {
            value[i] = node_val[i]
        } else {
            let a = node_lhs[i]
            let b = node_rhs[i]
            if (a < NODE_CAP) && (b < NODE_CAP) {
                if kind == UN {
                    value[i] = un_eval(node_op[i], value[a])
                } else {
                    value[i] = bin_eval(node_op[i], value[a], value[b])
                }
            }
        }
        i = i + 1
    }
    return value[root]
}

// ---- What a compiled program should print (lib.rt) --------------------------------------

// The value as a signed decimal, and a newline: what Rattle's `interpret` builds with
// `cast_signed().to_string()` and `push('\n')`.
fn exprc_interpret(root: u64) -> u64 where (root < NODE_CAP) {
    let v = eval(root)
    let negative = (v >> 63) == 1
    let m = v
    if negative { m = 0 - v }
    // The number of digits, 1 to 20.
    let digits = 1
    let t = m / 10
    while (t != 0) && (digits < 20) invariant (digits <= 20) {
        digits = digits + 1
        t = t / 10
    }
    let sign = 0
    if negative {
        sign = 1
        printed[0] = 45
    }
    // The digits, last first, from the end back.
    let k = 0
    while k < digits invariant (k <= digits, digits <= 20) {
        let place = (sign + digits) - (k + 1)
        if place < 32 { printed[place] = 48 + (m % 10) }
        m = m / 10
        k = k + 1
    }
    let n = sign + digits
    if n < 32 { printed[n] = 10 }
    printed_len[0] = n + 1
    return n + 1
}

// ---- Reading postfix notation (cli/src/parse.rt) ----------------------------------------

mem stack[524288]
mem stack_n[1]

fn is_space(b: u64) -> bool {
    return (b == 32) || (b == 9) || (b == 10) || (b == 13)
}

// The word text[s .. s + n], packed big-endian, or ERR if it is longer than three bytes.
fn pack(s: u64, n: u64) -> u64 where (s <= IN_CAP, n <= (IN_CAP - s)) {
    if n > 3 { return ERR }
    let p = 0
    let i = 0
    while i < n invariant (i <= n, s <= IN_CAP, n <= (IN_CAP - s), n <= 3) {
        p = (p << 8) | text[s + i]
        i = i + 1
    }
    return p
}

// Packed operator names
const W_NEG = 0x6E6567
const W_NOT = 0x6E6F74
const W_ADD = 0x616464
const W_SUB = 0x737562
const W_MUL = 0x6D756C
const W_AND = 0x616E64
const W_OR = 0x6F72
const W_XOR = 0x786F72

fn unary_op(w: u64) -> u64 {
    if w == W_NEG { return NEG }
    if w == W_NOT { return NOT }
    return ERR
}

fn binary_op(w: u64) -> u64 {
    if w == W_ADD { return ADD }
    if w == W_SUB { return SUB }
    if w == W_MUL { return MUL }
    if w == W_AND { return AND }
    if w == W_OR { return OR }
    if w == W_XOR { return XOR }
    return ERR
}

// The word as an i64 in two's complement, or ERR in `ok` = 0. As Rust's `i64::from_str`: an
// optional sign, then one or more decimal digits, and no overflow.
mem number_ok[1]

fn number(s: u64, n: u64) -> u64 where (s <= IN_CAP, n <= (IN_CAP - s)) {
    number_ok[0] = 0
    if n == 0 { return 0 }
    let i = 0
    let negative = false
    let lead = text[s]
    if (lead == 43) || (lead == 45) {
        negative = lead == 45
        i = 1
    }
    if i >= n { return 0 }
    // The largest magnitude: 2^63 - 1, or 2^63 for a negative number.
    let limit = 0x7FFFFFFFFFFFFFFF
    if negative { limit = 0x8000000000000000 }
    let m = 0
    while i < n invariant (i <= n, s <= IN_CAP, n <= (IN_CAP - s)) {
        let c = text[s + i]
        if (c < 48) || (c > 57) { return 0 }
        let d = c - 48
        if m > ((limit - d) / 10) { return 0 }
        m = (m * 10) + d
        i = i + 1
    }
    number_ok[0] = 1
    if negative { return 0 - m }
    return m
}

fn new_node(kind: u64, op: u64, val: u64, a: u64, b: u64) -> u64 {
    let k = node_n[0]
    if k >= NODE_CAP {
        full[0] = 1
        return ERR
    }
    node_kind[k] = kind
    node_op[k] = op
    node_val[k] = val
    node_lhs[k] = a
    node_rhs[k] = b
    node_n[0] = k + 1
    return k
}

fn push_node(k: u64) -> u64 {
    let n = stack_n[0]
    if n >= NODE_CAP {
        full[0] = 1
        return ERR
    }
    stack[n] = k
    stack_n[0] = n + 1
    return OK
}

// Reads the word text[s .. s + n]; returns ERR if it is unknown, lacks operands, or there is
// no room.
fn read_word(s: u64, n: u64) -> u64 where (s <= IN_CAP, n <= (IN_CAP - s)) {
    let w = pack(s, n)
    let uop = unary_op(w)
    let bop = binary_op(w)
    let depth = stack_n[0]
    if depth > NODE_CAP { return ERR }
    if uop != ERR {
        if depth < 1 { return ERR }
        let operand = stack[depth - 1]
        stack_n[0] = depth - 1
        let k = new_node(UN, uop, 0, operand, 0)
        if k == ERR { return ERR }
        return push_node(k)
    }
    if bop != ERR {
        if depth < 2 { return ERR }
        let rhs = stack[depth - 1]
        let lhs = stack[depth - 2]
        stack_n[0] = depth - 2
        let k = new_node(BIN, bop, 0, lhs, rhs)
        if k == ERR { return ERR }
        return push_node(k)
    }
    let v = number(s, n)
    if number_ok[0] != 1 { return ERR }
    let k = new_node(CONST, 0, v, 0, 0)
    if k == ERR { return ERR }
    return push_node(k)
}

// Parses text[0 .. n]: the root node, or ERR if the text isn't one expression (or doesn't fit,
// in which case `full` is set).
fn exprc_parse(n: u64) -> u64 where (n <= IN_CAP) {
    full[0] = 0
    node_n[0] = 0
    stack_n[0] = 0
    let i = 0
    let start = 0
    let in_word = false
    while i < n invariant (i <= n, n <= IN_CAP, start <= i) {
        let space = is_space(text[i])
        if !space && !in_word {
            start = i
            in_word = true
        }
        let last = (i + 1) == n
        if in_word && space {
            if read_word(start, i - start) == ERR { return ERR }
            in_word = false
        }
        if in_word && last {
            if read_word(start, (i + 1) - start) == ERR { return ERR }
            in_word = false
        }
        i = i + 1
    }
    if stack_n[0] != 1 { return ERR }
    return stack[0]
}

// ---- The executable's bytes --------------------------------------------------------------

fn put(b: u64) where (b < 256) {
    let n = out_len[0]
    if n < OUT_CAP {
        out[n] = b
        out_len[0] = n + 1
    } else {
        full[0] = 1
    }
}

fn put_at(p: u64, b: u64) where (b < 256) {
    if p < OUT_CAP { out[p] = b }
}

// ---- The instructions (assembler.rt) -----------------------------------------------------

// Registers, by their numbers in the encoding
const RAX = 0
const RCX = 1
const RDX = 2
const RBX = 3
const RSP = 4
const RSI = 6
const RDI = 7

// AluOp
const ALU_ADD = 0
const ALU_SUB = 1
const ALU_AND = 2
const ALU_OR = 3
const ALU_XOR = 4

// Cond
const NOT_EQUAL = 0
const NON_NEGATIVE = 1

// Instr: the destination comes first.
const I_MOV = 0
const I_MOV_IMM = 1
const I_NEG = 2
const I_NOT = 3
const I_ALU = 4
const I_IMUL = 5
const I_DIV = 6
const I_TEST = 7
const I_PUSH = 8
const I_POP = 9
const I_JUMP_IF = 10
const I_SYSCALL = 11

// The prefix for 64-bit operands.
const REX_W = 0x48
const JUMP_SIZE = 2

// The byte that names a register, and either another register or more of the opcode.
fn mod_rm(reg: u64, rm: u64) -> (b: u64) where (reg < 8, rm < 8, b < 256) {
    return 0xC0 + (8 * reg) + rm
}

fn little_endian(width: u64, v: u64) {
    let w = width
    let x = v
    while w > 0 invariant (w <= width) {
        put(x % 256)
        x = x / 256
        w = w - 1
    }
}

fn enc_mov(dst: u64, src: u64) where (dst < 8, src < 8) {
    put(REX_W)
    put(0x89)
    let m = mod_rm(src, dst)
    put(m)
}

// Uses the four-byte form if the number fits in an i32.
fn enc_mov_imm(dst: u64, bits: u64) where (dst < 8) {
    if (bits < 0x80000000) || (0xFFFFFFFF80000000 <= bits) {
        put(REX_W)
        put(0xC7)
        let m = mod_rm(0, dst)
        put(m)
        little_endian(4, bits)
    } else {
        put(REX_W)
        put(0xB8 + dst)
        little_endian(8, bits)
    }
}

fn enc_neg(r: u64) where (r < 8) {
    put(REX_W)
    put(0xF7)
    let m = mod_rm(3, r)
    put(m)
}

fn enc_not(r: u64) where (r < 8) {
    put(REX_W)
    put(0xF7)
    let m = mod_rm(2, r)
    put(m)
}

fn alu_opcode(op: u64) -> (c: u64) where (c < 256) {
    if op == ALU_ADD { return 0x01 }
    if op == ALU_SUB { return 0x29 }
    if op == ALU_AND { return 0x21 }
    if op == ALU_OR { return 0x09 }
    return 0x31
}

fn enc_alu(op: u64, dst: u64, src: u64) where (dst < 8, src < 8) {
    put(REX_W)
    let c = alu_opcode(op)
    put(c)
    let m = mod_rm(src, dst)
    put(m)
}

fn enc_imul(dst: u64, src: u64) where (dst < 8, src < 8) {
    put(REX_W)
    put(0x0F)
    put(0xAF)
    let m = mod_rm(dst, src)
    put(m)
}

fn enc_div(r: u64) where (r < 8) {
    put(REX_W)
    put(0xF7)
    let m = mod_rm(6, r)
    put(m)
}

fn enc_test(r: u64) where (r < 8) {
    put(REX_W)
    put(0x85)
    let m = mod_rm(r, r)
    put(m)
}

fn enc_push(r: u64) where (r < 8) {
    put(0x50 + r)
}

fn enc_pop(r: u64) where (r < 8) {
    put(0x58 + r)
}

// The offset counts from the end of the jump, and is the low byte of an i8.
fn enc_jump_if(cond: u64, offset: u64) {
    if cond == NOT_EQUAL {
        put(0x75)
    } else {
        put(0x79)
    }
    put(offset & 255)
}

fn enc_syscall() {
    put(0x0F)
    put(0x05)
}

// An instruction given as a tag and three words: registers and AluOp or Cond in a, b, c, and
// an immediate in imm.
fn encode(tag: u64, a: u64, b: u64, imm: u64) {
    let ra = a & 7
    let rb = b & 7
    if tag == I_MOV { enc_mov(ra, rb) }
    if tag == I_MOV_IMM { enc_mov_imm(ra, imm) }
    if tag == I_NEG { enc_neg(ra) }
    if tag == I_NOT { enc_not(ra) }
    if tag == I_ALU { enc_alu(imm, ra, rb) }
    if tag == I_IMUL { enc_imul(ra, rb) }
    if tag == I_DIV { enc_div(ra) }
    if tag == I_TEST { enc_test(ra) }
    if tag == I_PUSH { enc_push(ra) }
    if tag == I_POP { enc_pop(ra) }
    if tag == I_JUMP_IF { enc_jump_if(a, imm) }
    if tag == I_SYSCALL { enc_syscall() }
}

// ---- Code that leaves an expression's value in rax (evaluate.rt) --------------------------

// Task t visits node task_a[t] if task_kind[t] is VISIT, and otherwise emits the instruction
// task_tag[t], task_a[t], task_b[t], task_imm[t]. The last task runs first.
const VISIT = 0
const EMIT = 1
mem task_kind[2097160]
mem task_tag[2097160]
mem task_a[2097160]
mem task_b[2097160]
mem task_imm[2097160]
mem task_n[1]

fn task(kind: u64, tag: u64, a: u64, b: u64, imm: u64) {
    let n = task_n[0]
    if n < TASK_CAP {
        task_kind[n] = kind
        task_tag[n] = tag
        task_a[n] = a
        task_b[n] = b
        task_imm[n] = imm
        task_n[0] = n + 1
    } else {
        full[0] = 1
    }
}

fn unary_instr(op: u64) -> u64 {
    if op == NEG { return I_NEG }
    return I_NOT
}

// A right operand waits on the stack while the left one is computed.
fn visit(k: u64) where (k < NODE_CAP) {
    let kind = node_kind[k]
    if kind == CONST {
        task(EMIT, I_MOV_IMM, RAX, 0, node_val[k])
    } else {
        if kind == UN {
            task(EMIT, unary_instr(node_op[k]), RAX, 0, 0)
            task(VISIT, 0, node_lhs[k], 0, 0)
        } else {
            let op = node_op[k]
            if op == MUL {
                task(EMIT, I_IMUL, RAX, RCX, 0)
            } else {
                let alu = ALU_XOR
                if op == ADD { alu = ALU_ADD }
                if op == SUB { alu = ALU_SUB }
                if op == AND { alu = ALU_AND }
                if op == OR { alu = ALU_OR }
                task(EMIT, I_ALU, RAX, RCX, alu)
            }
            task(EMIT, I_POP, RCX, 0, 0)
            task(VISIT, 0, node_lhs[k], 0, 0)
            task(EMIT, I_PUSH, RAX, 0, 0)
            task(VISIT, 0, node_rhs[k], 0, 0)
        }
    }
}

fn evaluate(root: u64) {
    task_n[0] = 0
    task(VISIT, 0, root, 0, 0)
    while (task_n[0] > 0) && (full[0] == 0) {
        let t = task_n[0] - 1
        task_n[0] = t
        if t < TASK_CAP {
            if task_kind[t] == VISIT {
                let k = task_a[t]
                if k < NODE_CAP { visit(k) }
            } else {
                encode(task_tag[t], task_a[t], task_b[t], task_imm[t])
            }
        }
    }
}

// ---- A Linux program that prints the number (link.rt) -----------------------------------

const WRITE = 1
const EXIT_GROUP = 231
const OUTPUT = 1

// Jumps, whose offsets take one byte. `if_negative` writes the test and the jump, and returns
// the place of the offset, which `end_if` fills in after the body.
fn if_negative(r: u64) -> u64 where (r < 8) {
    enc_test(r)
    enc_jump_if(NON_NEGATIVE, 0)
    return out_len[0] - 1
}

fn end_if(p: u64) {
    put_at(p, (out_len[0] - (p + 1)) & 255)
}

// `repeat_until_zero` notes where the body starts; `until_zero` writes the test and the jump back.
fn until_zero(r: u64, start: u64) where (r < 8) {
    enc_test(r)
    let distance = (out_len[0] - start) + JUMP_SIZE
    enc_jump_if(NOT_EQUAL, 0 - distance)
}

fn emit_exit(status: u64) {
    enc_mov_imm(RAX, EXIT_GROUP)
    enc_mov_imm(RDI, status)
    enc_syscall()
}

fn push_char(c: u64) {
    enc_mov_imm(RDX, c)
    enc_push(RDX)
}

fn push_digit() {
    enc_mov_imm(RDX, 0)
    enc_mov_imm(RCX, 10)
    enc_div(RCX)
    enc_mov_imm(RCX, 48)
    enc_alu(ALU_ADD, RDX, RCX)
    enc_push(RDX)
}

fn push_number() {
    enc_mov(RBX, RAX)
    let p = if_negative(RBX)
    enc_neg(RAX)
    end_if(p)
    let start = out_len[0]
    push_digit()
    until_zero(RAX, start)
    let q = if_negative(RBX)
    push_char(45)
    end_if(q)
}

// It exits with 1 if the write returns less than its count, which is still in rdx.
fn print_and_pop() {
    enc_mov_imm(RAX, WRITE)
    enc_mov_imm(RDI, OUTPUT)
    enc_mov(RSI, RSP)
    enc_mov_imm(RDX, 1)
    enc_syscall()
    enc_alu(ALU_SUB, RAX, RDX)
    let p = if_negative(RAX)
    emit_exit(1)
    end_if(p)
    enc_pop(RCX)
    enc_mov_imm(RAX, STACK_TOP)
    enc_alu(ALU_SUB, RAX, RSP)
}

fn print_stack() {
    let start = out_len[0]
    print_and_pop()
    until_zero(RAX, start)
}

fn print() {
    push_char(10)
    push_number()
    print_stack()
}

// ---- The executable file (elf.rt) ------------------------------------------------------

// The file has its own stack. It ends where Linux starts to place movable programs.
const STACK_TOP = 0x555555554000
const BASE = 0x400000
const PAGE = 4096
const FILE_HEADER = 64
const SEGMENT_HEADER = 56
const HEADERS = 176
const ET_EXEC = 2
const EM_X86_64 = 62
const PT_LOAD = 1
const READ_EXECUTE = 5
const READ_WRITE = 6

// Writes `width` bytes of v at p, and returns the place after them.
fn field_at(p: u64, width: u64, v: u64) -> u64 where (width <= 8) {
    let i = 0
    let x = v
    while i < width invariant (width <= 8) {
        put_at(p + i, x % 256)
        x = x / 256
        i = i + 1
    }
    return p + width
}

// The headers for a file of `size` bytes with a stack of `stack` bytes.
fn header(size: u64, stack_size: u64) {
    // 64-bit, little-endian, version 1
    put_at(0, 0x7F)
    put_at(1, 69)
    put_at(2, 76)
    put_at(3, 70)
    put_at(4, 2)
    put_at(5, 1)
    put_at(6, 1)
    let p = field_at(7, 1, 0)
    p = field_at(8, 8, 0)
    p = field_at(p, 2, ET_EXEC)
    p = field_at(p, 2, EM_X86_64)
    // The version again
    p = field_at(p, 4, 1)
    // The entry point, where the segments are listed, no sections and no flags
    p = field_at(p, 8, BASE + HEADERS)
    p = field_at(p, 8, FILE_HEADER)
    p = field_at(p, 8, 0)
    p = field_at(p, 4, 0)
    // The headers' sizes, two segments and no sections
    p = field_at(p, 2, FILE_HEADER)
    p = field_at(p, 2, SEGMENT_HEADER)
    p = field_at(p, 2, 2)
    p = field_at(p, 2, 0)
    p = field_at(p, 2, 0)
    p = field_at(p, 2, 0)
    // Each segment's offset, two addresses, sizes in the file and in memory, and alignment
    p = field_at(p, 4, PT_LOAD)
    p = field_at(p, 4, READ_EXECUTE)
    p = field_at(p, 8, 0)
    p = field_at(p, 8, BASE)
    p = field_at(p, 8, BASE)
    p = field_at(p, 8, size)
    p = field_at(p, 8, size)
    p = field_at(p, 8, PAGE)
    p = field_at(p, 4, PT_LOAD)
    p = field_at(p, 4, READ_WRITE)
    p = field_at(p, 8, 0)
    p = field_at(p, 8, STACK_TOP - stack_size)
    p = field_at(p, 8, STACK_TOP - stack_size)
    p = field_at(p, 8, 0)
    p = field_at(p, 8, stack_size)
    p = field_at(p, 8, PAGE)
}

// ---- Compiling (lib.rt) ------------------------------------------------------------------

// The executable for the expression at `root`, in out[0 .. out_len[0]]: OK, or FULL if it
// doesn't fit (or, as in Rattle's elf.rt, if the file wouldn't end below its stack).
fn exprc_compile(root: u64) -> u64 where (root < NODE_CAP) {
    full[0] = 0
    out_len[0] = HEADERS
    // link: set the stack, compute the value, print it, and exit
    enc_mov_imm(RSP, STACK_TOP)
    evaluate(root)
    print()
    emit_exit(0)
    if full[0] != 0 { return FULL }
    let size = out_len[0]
    // Whole pages, with room for one push for each byte of the file
    let stack_size = (((8 * size) / PAGE) + 1) * PAGE
    if ((BASE + size) + stack_size) > STACK_TOP { return FULL }
    header(size, stack_size)
    return OK
}
