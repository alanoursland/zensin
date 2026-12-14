"""Tests for static semantics: definite assignment, no silent function decay,
addressable `#` rules, indirect call diagnostics, and contract ownership extraction.
"""

import unittest
from zsc.parser import parse
from zsc.sema import SemanticError, analyze


class TestSemanticsAndContracts(unittest.TestCase):
    def check_ok(self, src: str):
        return analyze(parse(src))

    def assertSemaError(self, src: str, expected_substr: str) -> None:
        with self.assertRaises(SemanticError) as ctx:
            analyze(parse(src))
        self.assertIn(expected_substr, str(ctx.exception))

    def test_definite_assignment_across_branches(self) -> None:
        # Initialized in both branches -> OK
        self.check_ok(
            """
            fn pick(c: bool) -> u64 {
                let x: u64
                if c {
                    x = 10
                } else {
                    x = 20
                }
                return x
            }
            """
        )
        # Missing `else` branch initialization -> Rejected!
        self.assertSemaError(
            """
            fn bad_pick(c: bool) -> u64 {
                let x: u64
                if c {
                    x = 10
                }
                return x
            }
            """,
            "before definite assignment",
        )

    def test_definite_assignment_with_must_false_dead_branch(self) -> None:
        checked = self.check_ok(
            """
            fn exact_two(v: u64) -> (r: u64)
            where (v < 2, r <= 10) {
                let out: u64
                if v == 0 {
                    out = 5
                } else if v == 1 {
                    out = 10
                } else {
                    must(false)
                }
                return out
            }
            """
        )
        obs = checked.fn_contracts["exact_two"].obligations
        kinds = [o.kind for o in obs]
        self.assertIn("UNREACHABLE", kinds)
        self.assertIn("RETURN_POSTCOND", kinds)

    def test_bare_function_value_rejected_no_silent_decay(self) -> None:
        self.assertSemaError(
            """
            fn target(x: u64) -> u64 { return x + 1 }
            fn apply(f: (fn(u64) -> u64)#, v: u64) -> u64 {
                return (@f)(v)
            }
            fn caller() -> u64 {
                return apply(target, 5)
            }
            """,
            "use '#target' to take a function reference",
        )

    def test_explicit_hash_function_reference_accepted(self) -> None:
        self.check_ok(
            """
            fn target(x: u64) -> u64 { return x + 1 }
            fn apply(f: (fn(u64) -> u64)#, v: u64) -> u64 {
                return (@f)(v)
            }
            fn caller() -> u64 {
                return apply(#target, 5)
            }
            """
        )

    def test_ambiguous_unparenthesized_at_call_gives_clear_hint(self) -> None:
        self.assertSemaError(
            """
            fn apply(f: (fn(u64) -> u64)#, v: u64) -> u64 {
                return @f(v)
            }
            """,
            "write '(@f)(...)'",
        )

    def test_hash_of_anonymous_rvalue_rejected(self) -> None:
        self.assertSemaError(
            """
            fn bad(a: u64, b: u64) -> u64 {
                let p = #(a + b)
                return @p
            }
            """,
            "temporary rvalue",
        )

    def test_hash_of_uninitialized_local_rejected(self) -> None:
        self.assertSemaError(
            """
            fn bad() -> u64 {
                let x: u64
                let p = #x
                return @p
            }
            """,
            "Initialize 'x'",
        )

    def test_automatic_precondition_vs_postcondition_ownership(self) -> None:
        checked = self.check_ok(
            """
            pred NonZero(x: u64) { x != 0 }

            fn safe_div(a: u64, b: NonZero) -> (q: u64)
            where (a >= b, q >= 1) {
                must(a <= 1000)
                let res = a / b
                return res
            }

            fn caller(x: u64) -> u64
            where (x >= 10, x <= 500) {
                return safe_div(x, 5)
            }
            """
        )
        div_c = checked.fn_contracts["safe_div"]
        # 3 caller preconditions: NonZero(b), a >= b, and leading entry `must(a <= 1000)`!
        self.assertEqual(len(div_c.preconditions), 3)
        # 1 postcondition: q >= 1
        self.assertEqual(len(div_c.postconditions), 1)

        caller_c = checked.fn_contracts["caller"]
        call_pre_obs = [o for o in caller_c.obligations if o.kind == "CALL_PRECOND"]
        self.assertEqual(len(call_pre_obs), 3)

    def test_stateful_call_on_assign_rhs_invalidates_mem_and_ref_assumptions(self) -> None:
        """Regression test for `sema.py` `AssignStmt`: a stateful call on the RHS of an
        existing variable assignment (`x = clobber(...)`) — including a forward call to a
        function declared later in the file — MUST invalidate prior path assumptions over
        global `mem` arrays, `#`-referenced locals, and `#` pointer dereferences.
        """
        checked = self.check_ok(
            """
            mem buf[4]

            fn victim() -> u64 {
                buf[0] = 42
                must(buf[0] == 42)

                let loc: u64 = 10
                let p: u64# = #loc
                @p = 77
                must(@p == 77)

                let res: u64 = 0
                // Stateful forward call on RHS of `AssignStmt` (`Ident` target)
                res = forward_clobber(p)

                // Post-call obligation MUST NOT retain stale `buf[0] == 42`, `loc`, or `@p == 77` assumptions!
                must((buf[0] == 42) && (loc == 77) && (@p == 77))
                return res
            }

            fn forward_clobber(slot: u64#) -> u64 {
                buf[0] = 999
                @slot = 888
                return 1
            }
            """
        )
        from zsc.sema import free_idents

        victim_obs = checked.fn_contracts["victim"].obligations
        final_must = [
            ob
            for ob in victim_obs
            if ob.kind == "INTERNAL_MUST" and "buf[0] == 42 && loc == 77" in ob.description
        ]
        self.assertEqual(len(final_must), 1)
        assumed_idents = set()
        for a in final_must[0].path_assumptions:
            assumed_idents |= free_idents(a)
        self.assertNotIn("buf", assumed_idents)
        self.assertNotIn("loc", assumed_idents)
        self.assertNotIn("p", assumed_idents)
        self.assertNotIn("res", assumed_idents)


if __name__ == "__main__":
    unittest.main()
