"""Csmith-style random well-typed Zs-0 AST generator for:
1. Parser/pretty-printer invertibility fuzzing: `parse(print_program(ast)) == ast`
2. Three-way backend semantic equivalence fuzzing:
   `Python == Freestanding C11 (GCC -O2) == Bare-Metal #![no_std] Rust (rustc -O)`
"""

from __future__ import annotations
import random
from typing import List, Sequence, Tuple
from .ast_nodes import (
    AssignStmt,
    BinaryExpr,
    BoolLit,
    CallExpr,
    ConstDecl,
    Expr,
    FnDecl,
    FnType,
    Ident,
    IfStmt,
    IndexExpr,
    IntLit,
    LetStmt,
    MemDecl,
    MustStmt,
    NamedType,
    Param,
    PredDecl,
    Program,
    RefType,
    ReturnSpec,
    ReturnStmt,
    Stmt,
    TopDecl,
    UnaryExpr,
    WhileStmt,
)


ARITH_OPS = ("+", "-", "*", "&", "|", "^")
CMP_OPS = ("==", "!=", "<", "<=", ">", ">=")
LOG_OPS = ("&&", "||")
SAMPLE_CONSTS = (
    0,
    1,
    2,
    3,
    7,
    15,
    31,
    63,
    64,
    255,
    0x1000,
    0xDEAD_BEEF,
    0x7FFF_FFFF_FFFF_FFFF,
    0x8000_0000_0000_0000,
    0xFFFF_FFFF_FFFF_FFFF,
)


class RandomZsGenerator:
    def __init__(self, seed: int = 2026):
        self.rng = random.Random(seed)

    def gen_u64_expr(
        self,
        u64_vars: Sequence[str],
        bool_vars: Sequence[str],
        ptr_vars: Sequence[str],
        mem_name: str,
        mem_size: int,
        helper_fns: Sequence[str],
        fn_ptr_vars: Sequence[str],
        depth: int,
        ub_safe: bool = True,
    ) -> Expr:
        if depth <= 0:
            choice = self.rng.randint(0, 4)
            if choice <= 1 and u64_vars:
                return Ident(self.rng.choice(u64_vars))
            if choice == 2 and ptr_vars:
                return UnaryExpr("@", Ident(self.rng.choice(ptr_vars)))
            if choice == 3 and mem_name:
                idx = IntLit(self.rng.randint(0, mem_size - 1))
                return IndexExpr(Ident(mem_name), idx)
            val = self.rng.choice(SAMPLE_CONSTS)
            raw = hex(val) if (val >= 16 and self.rng.random() < 0.5) else str(val)
            return IntLit(val, raw=raw)

        kind = self.rng.randint(0, 7)
        if kind == 0:
            op = self.rng.choice(("-", "~"))
            return UnaryExpr(
                op,
                self.gen_u64_expr(
                    u64_vars, bool_vars, ptr_vars, mem_name, mem_size, helper_fns, fn_ptr_vars, depth - 1, ub_safe
                ),
            )
        if kind in (1, 2, 3):
            op = self.rng.choice(ARITH_OPS)
            l = self.gen_u64_expr(
                u64_vars, bool_vars, ptr_vars, mem_name, mem_size, helper_fns, fn_ptr_vars, depth - 1, ub_safe
            )
            r = self.gen_u64_expr(
                u64_vars, bool_vars, ptr_vars, mem_name, mem_size, helper_fns, fn_ptr_vars, depth - 1, ub_safe
            )
            return BinaryExpr(op, l, r)
        if kind == 4:
            # Safe division / modulo: guarantee non-zero divisor `(r | 1)` when `ub_safe`!
            op = self.rng.choice(("/", "%"))
            l = self.gen_u64_expr(
                u64_vars, bool_vars, ptr_vars, mem_name, mem_size, helper_fns, fn_ptr_vars, depth - 1, ub_safe
            )
            r = self.gen_u64_expr(
                u64_vars, bool_vars, ptr_vars, mem_name, mem_size, helper_fns, fn_ptr_vars, depth - 1, ub_safe
            )
            if ub_safe:
                r = BinaryExpr("|", r, IntLit(1))
            return BinaryExpr(op, l, r)
        if kind == 5:
            # Safe bit shift: mask shift count `& 63` when `ub_safe`!
            op = self.rng.choice(("<<", ">>"))
            l = self.gen_u64_expr(
                u64_vars, bool_vars, ptr_vars, mem_name, mem_size, helper_fns, fn_ptr_vars, depth - 1, ub_safe
            )
            r = self.gen_u64_expr(
                u64_vars, bool_vars, ptr_vars, mem_name, mem_size, helper_fns, fn_ptr_vars, depth - 1, ub_safe
            )
            if ub_safe:
                r = BinaryExpr("&", r, IntLit(63))
            return BinaryExpr(op, l, r)
        if kind == 6 and mem_name:
            raw_idx = self.gen_u64_expr(
                u64_vars, bool_vars, ptr_vars, mem_name, mem_size, helper_fns, fn_ptr_vars, depth - 1, ub_safe
            )
            safe_idx = BinaryExpr("&", raw_idx, IntLit(mem_size - 1)) if ub_safe else raw_idx
            return IndexExpr(Ident(mem_name), safe_idx)
        if kind == 7 and (helper_fns or fn_ptr_vars):
            a0 = self.gen_u64_expr(
                u64_vars, bool_vars, ptr_vars, mem_name, mem_size, helper_fns, fn_ptr_vars, depth - 1, ub_safe
            )
            a1 = self.gen_u64_expr(
                u64_vars, bool_vars, ptr_vars, mem_name, mem_size, helper_fns, fn_ptr_vars, depth - 1, ub_safe
            )
            if fn_ptr_vars and self.rng.random() < 0.5:
                fp = self.rng.choice(fn_ptr_vars)
                return CallExpr(UnaryExpr("@", Ident(fp)), (a0, a1))
            if helper_fns:
                fn_name = self.rng.choice(helper_fns)
                return CallExpr(Ident(fn_name), (a0, a1))

        return self.gen_u64_expr(
            u64_vars, bool_vars, ptr_vars, mem_name, mem_size, helper_fns, fn_ptr_vars, 0, ub_safe
        )

    def gen_bool_expr(
        self,
        u64_vars: Sequence[str],
        bool_vars: Sequence[str],
        ptr_vars: Sequence[str],
        mem_name: str,
        mem_size: int,
        helper_fns: Sequence[str],
        fn_ptr_vars: Sequence[str],
        depth: int,
        ub_safe: bool = True,
    ) -> Expr:
        if depth <= 0:
            if bool_vars and self.rng.random() < 0.6:
                return Ident(self.rng.choice(bool_vars))
            l = self.gen_u64_expr(
                u64_vars, bool_vars, ptr_vars, mem_name, mem_size, helper_fns, fn_ptr_vars, 0, ub_safe
            )
            r = self.gen_u64_expr(
                u64_vars, bool_vars, ptr_vars, mem_name, mem_size, helper_fns, fn_ptr_vars, 0, ub_safe
            )
            return BinaryExpr(self.rng.choice(CMP_OPS), l, r)

        kind = self.rng.randint(0, 3)
        if kind == 0:
            return UnaryExpr(
                "!",
                self.gen_bool_expr(
                    u64_vars, bool_vars, ptr_vars, mem_name, mem_size, helper_fns, fn_ptr_vars, depth - 1, ub_safe
                ),
            )
        if kind in (1, 2):
            op = self.rng.choice(LOG_OPS)
            l = self.gen_bool_expr(
                u64_vars, bool_vars, ptr_vars, mem_name, mem_size, helper_fns, fn_ptr_vars, depth - 1, ub_safe
            )
            r = self.gen_bool_expr(
                u64_vars, bool_vars, ptr_vars, mem_name, mem_size, helper_fns, fn_ptr_vars, depth - 1, ub_safe
            )
            return BinaryExpr(op, l, r)
        op = self.rng.choice(CMP_OPS)
        l = self.gen_u64_expr(
            u64_vars, bool_vars, ptr_vars, mem_name, mem_size, helper_fns, fn_ptr_vars, depth - 1, ub_safe
        )
        r = self.gen_u64_expr(
            u64_vars, bool_vars, ptr_vars, mem_name, mem_size, helper_fns, fn_ptr_vars, depth - 1, ub_safe
        )
        return BinaryExpr(op, l, r)

    def gen_random_function(self, fn_name: str, helper_fns: Sequence[str], mem_name: str, mem_size: int) -> FnDecl:
        u64_vars = ["x", "y"]
        bool_vars: List[str] = []
        ptr_vars: List[str] = []
        fn_ptr_vars: List[str] = []
        stmts: List[Stmt] = []

        # Local mutable accumulator + `#acc` reference + `#helper` function reference
        stmts.append(
            LetStmt(
                "acc",
                NamedType("u64"),
                self.gen_u64_expr(u64_vars, bool_vars, ptr_vars, mem_name, mem_size, helper_fns, fn_ptr_vars, 2),
            )
        )
        u64_vars.append("acc")

        stmts.append(LetStmt("p_acc", RefType(NamedType("u64")), UnaryExpr("#", Ident("acc"))))
        ptr_vars.append("p_acc")

        if helper_fns:
            chosen_h = self.rng.choice(helper_fns)
            fn_t = RefType(FnType((NamedType("u64"), NamedType("u64")), NamedType("u64")))
            stmts.append(LetStmt("fp", fn_t, UnaryExpr("#", Ident(chosen_h))))
            fn_ptr_vars.append("fp")

        stmts.append(
            LetStmt(
                "flag",
                NamedType("bool"),
                self.gen_bool_expr(u64_vars, bool_vars, ptr_vars, mem_name, mem_size, helper_fns, fn_ptr_vars, 2),
            )
        )
        bool_vars.append("flag")

        # Random mutations: variable, `@p_acc`, and `mem[idx & mask]`
        for step in range(3):
            choice = self.rng.randint(0, 3)
            rhs = self.gen_u64_expr(
                u64_vars, bool_vars, ptr_vars, mem_name, mem_size, helper_fns, fn_ptr_vars, 2
            )
            if choice == 0:
                stmts.append(AssignStmt(Ident("acc"), rhs))
            elif choice == 1:
                stmts.append(AssignStmt(UnaryExpr("@", Ident("p_acc")), rhs))
            elif choice == 2:
                idx_e = BinaryExpr(
                    "&",
                    self.gen_u64_expr(u64_vars, bool_vars, ptr_vars, mem_name, mem_size, helper_fns, fn_ptr_vars, 1),
                    IntLit(mem_size - 1),
                )
                stmts.append(AssignStmt(IndexExpr(Ident(mem_name), idx_e), rhs))
            else:
                cond = self.gen_bool_expr(
                    u64_vars, bool_vars, ptr_vars, mem_name, mem_size, helper_fns, fn_ptr_vars, 2
                )
                t_rhs = self.gen_u64_expr(
                    u64_vars, bool_vars, ptr_vars, mem_name, mem_size, helper_fns, fn_ptr_vars, 2
                )
                e_rhs = self.gen_u64_expr(
                    u64_vars, bool_vars, ptr_vars, mem_name, mem_size, helper_fns, fn_ptr_vars, 2
                )
                stmts.append(
                    IfStmt(
                        cond=cond,
                        then_body=(AssignStmt(UnaryExpr("@", Ident("p_acc")), t_rhs),),
                        else_body=(AssignStmt(Ident("acc"), e_rhs),),
                    )
                )

        # Bounded deterministic `while` loop (4 iterations)
        loop_var = f"i_{fn_name}"
        stmts.append(LetStmt(loop_var, NamedType("u64"), IntLit(0)))
        u64_vars.append(loop_var)
        loop_rhs = self.gen_u64_expr(
            u64_vars, bool_vars, ptr_vars, mem_name, mem_size, helper_fns, fn_ptr_vars, 2
        )
        stmts.append(
            WhileStmt(
                cond=BinaryExpr("<", Ident(loop_var), IntLit(4)),
                invariants=(BinaryExpr("<=", Ident(loop_var), IntLit(4)),),
                body=(
                    AssignStmt(Ident("acc"), BinaryExpr("^", Ident("acc"), loop_rhs)),
                    AssignStmt(Ident(loop_var), BinaryExpr("+", Ident(loop_var), IntLit(1))),
                ),
            )
        )

        ret_e = self.gen_u64_expr(
            u64_vars, bool_vars, ptr_vars, mem_name, mem_size, helper_fns, fn_ptr_vars, 2
        )
        stmts.append(ReturnStmt(ret_e))

        return FnDecl(
            name=fn_name,
            params=(Param("x", NamedType("u64")), Param("y", NamedType("u64"))),
            ret=ReturnSpec("out", NamedType("u64")),
            where_clauses=(),
            body=tuple(stmts),
        )

    def gen_differential_program(self, num_fns: int = 25) -> Program:
        mem_size = 16  # Power of two so `& 15` masks cleanly
        decls: List[TopDecl] = [
            ConstDecl("K_SEED", NamedType("u64"), IntLit(0x9E37_79B9_7F4A_7C15, raw="0x9e3779b97f4a7c15")),
            MemDecl("scratch_mem", mem_size, NamedType("u64")),
            PredDecl(
                "LowByte",
                (Param("v", NamedType("u64")),),
                BinaryExpr("<=", Ident("v"), IntLit(255)),
            ),
            FnDecl(
                "mix_add",
                (Param("a", NamedType("u64")), Param("b", NamedType("u64"))),
                ReturnSpec("r", NamedType("u64")),
                (),
                (ReturnStmt(BinaryExpr("+", BinaryExpr("^", Ident("a"), Ident("K_SEED")), Ident("b"))),),
            ),
            FnDecl(
                "mix_rot",
                (Param("a", NamedType("u64")), Param("b", NamedType("u64"))),
                ReturnSpec("r", NamedType("u64")),
                (),
                (
                    ReturnStmt(
                        BinaryExpr(
                            "^",
                            BinaryExpr("<<", Ident("a"), BinaryExpr("&", Ident("b"), IntLit(63))),
                            BinaryExpr(">>", Ident("b"), IntLit(3)),
                        )
                    ),
                ),
            ),
        ]
        helpers = ["mix_add", "mix_rot"]
        for i in range(num_fns):
            fname = f"rand_fn_{i}"
            decls.append(self.gen_random_function(fname, helpers, "scratch_mem", mem_size))
            helpers.append(fname)
        return Program(tuple(decls))
