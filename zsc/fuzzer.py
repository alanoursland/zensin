"""High-speed counterexample fuzzer & hardware k-bit fault-injection simulator for Zs-0.

Uses the verified-equivalent Python backend to:
1. Fuzz functions with 64-bit boundary values, powers-of-two, wraparound pairs, and
   pseudo-random words—distinguishing valid precondition rejections from genuine
   internal `must(...)` / postcondition / UB-trap counterexamples.
2. Inject 1-bit and multi-bit hardware memory faults into `mem[...]` regions
   mid-execution to measure corruption-detection coverage.
"""

from __future__ import annotations
from dataclasses import dataclass, field
import random
from typing import Any, Callable, Dict, List, Optional, Sequence, Tuple
from .ast_nodes import NamedType, TypeExpr
from .codegen_py import load_python_module
from .sema import BOOL_TYPE, U64_TYPE, CheckedProgram, FnContract


MASK64 = 0xFFFF_FFFF_FFFF_FFFF

BOUNDARY_WORDS: Tuple[int, ...] = (
    0,
    1,
    2,
    3,
    7,
    8,
    15,
    16,
    31,
    32,
    63,
    64,
    65,
    255,
    256,
    0xFFF,
    0x1000,
    0x1001,
    0x1FFF,
    0x2000,
    0xFFFF,
    0x1_0000,
    0xFFFF_FFFF,
    0x1_0000_0000,
    0x7FFF_FFFF_FFFF_FFFF,
    0x8000_0000_0000_0000,
    0xFFFF_FFFF_FFFF_EFFF,
    0xFFFF_FFFF_FFFF_F000,
    0xFFFF_FFFF_FFFF_F001,
    0xFFFF_FFFF_FFFF_FFFE,
    0xFFFF_FFFF_FFFF_FFFF,
)


@dataclass(frozen=True)
class Counterexample:
    fn_name: str
    args: Tuple[Any, ...]
    failure_kind: str  # "MUST_OR_POSTCOND" | "UB_TRAP"
    message: str


@dataclass
class FnFuzzReport:
    fn_name: str
    skipped: bool = False
    skip_reason: str = ""
    total_trials: int = 0
    valid_inputs_tested: int = 0
    precondition_rejected: int = 0
    counterexamples: List[Counterexample] = field(default_factory=list)


@dataclass
class FaultSimReport:
    mem_name: str
    bits_flipped_per_trial: int
    total_faults_injected: int = 0
    detected_cleanly: int = 0
    caught_by_must_or_trap: int = 0
    silent_corruption_escapes: int = 0
    escape_examples: List[Tuple[int, int, Any]] = field(default_factory=list)  # (slot, bit_mask, result)


def _build_seed_universe(rng: random.Random) -> List[int]:
    pool: List[int] = list(range(0, 68)) + [127, 128, 255, 256, 511, 512, 1023, 1024]
    pool.extend(BOUNDARY_WORDS)
    for k in range(1, 64):
        pool.append((1 << k) & MASK64)
        pool.append(((1 << k) - 1) & MASK64)
    for page in range(1, 65):
        pool.append((page << 12) & MASK64)
        pool.append((0x80000000 + (page << 12)) & MASK64)
    for _ in range(128):
        pool.append(rng.getrandbits(64))
    # Deduplicate while preserving deterministic order
    seen = set()
    unique: List[int] = []
    for v in pool:
        if v not in seen:
            seen.add(v)
            unique.append(v)
    return unique


def _shrink_u64_candidates(val: int) -> List[int]:
    if val == 0:
        return []
    cands: List[int] = [0, 1]
    if val > 2:
        cands.extend([2, val >> 32, val >> 16, val >> 8, val >> 4, val >> 1, val - 1])
    for b in range(64):
        if val & (1 << b):
            cleared = val & ~(1 << b)
            if cleared < val:
                cands.append(cleared)
    out: List[int] = []
    seen = set()
    for c in cands:
        c &= MASK64
        if c < val and c not in seen:
            seen.add(c)
            out.append(c)
    out.sort(key=lambda x: (bin(x).count("1"), x))
    return out


def _shrink_counterexample(
    fn_name: str,
    py_fn: Callable[..., Any],
    reset_mem: Callable[[], None],
    param_types: Tuple[TypeExpr, ...],
    initial_args: Tuple[Any, ...],
    ZsMustError: type,
    ZsTrapError: type,
) -> Tuple[Tuple[Any, ...], str, str]:
    best = list(initial_args)
    best_kind = "MUST_OR_POSTCOND"
    best_msg = ""

    def fails_post_precond(candidate_args: Sequence[Any]) -> Optional[Tuple[str, str]]:
        reset_mem()
        try:
            py_fn(*candidate_args)
            return None
        except ZsMustError as exc:
            msg = str(exc)
            if msg.startswith(f"Precondition failed at '{fn_name}'"):
                return None
            return ("MUST_OR_POSTCOND", msg)
        except ZsTrapError as exc:
            return ("UB_TRAP", str(exc))

    init_check = fails_post_precond(best)
    if init_check is not None:
        best_kind, best_msg = init_check

    # Try canonical wraparound pairs on any two u64 arguments (e.g. `(2^63, 2^63)` or `(MAX, 1)`)
    u64_indices = [idx for idx, pt in enumerate(param_types) if pt == U64_TYPE]
    for a_i in range(len(u64_indices)):
        for b_i in range(a_i + 1, len(u64_indices)):
            i1, i2 = u64_indices[a_i], u64_indices[b_i]
            for p1, p2 in ((0x8000_0000_0000_0000, 0x8000_0000_0000_0000), (MASK64, 1)):
                if (bin(p1).count("1") + bin(p2).count("1")) < (
                    bin(best[i1]).count("1") + bin(best[i2]).count("1")
                ):
                    trial = list(best)
                    trial[i1], trial[i2] = p1, p2
                    chk = fails_post_precond(trial)
                    if chk is not None:
                        best = trial
                        best_kind, best_msg = chk
                        break

    for _round in range(5):
        improved = False
        for i, pt in enumerate(param_types):
            if pt == BOOL_TYPE and best[i] is True:
                trial = list(best)
                trial[i] = False
                chk = fails_post_precond(trial)
                if chk is not None:
                    best = trial
                    best_kind, best_msg = chk
                    improved = True
            elif pt == U64_TYPE and isinstance(best[i], int) and best[i] > 0:
                for cand in _shrink_u64_candidates(best[i]):
                    trial = list(best)
                    trial[i] = cand
                    chk = fails_post_precond(trial)
                    if chk is not None:
                        best = trial
                        best_kind, best_msg = chk
                        improved = True
                        break
        if not improved:
            break

    return tuple(best), best_kind, best_msg


def build_predicate_pools(checked: CheckedProgram, mod: Any, rng: random.Random) -> Dict[str, List[int]]:
    universe = _build_seed_universe(rng)
    pools: Dict[str, List[int]] = {}
    for pname, pdecl in checked.preds.items():
        if len(pdecl.params) == 1:
            py_pred = getattr(mod, pname)
            valid: List[int] = []
            for v in universe:
                try:
                    if py_pred(v):
                        valid.append(v)
                except Exception:
                    pass
            if valid:
                pools[pname] = valid
    return pools


def _gen_arg(
    t: TypeExpr,
    rng: random.Random,
    type_ann: Optional[TypeExpr] = None,
    pred_pools: Optional[Dict[str, List[int]]] = None,
) -> Any:
    if t == BOOL_TYPE:
        return rng.choice((False, True))
    if t == U64_TYPE:
        if (
            pred_pools is not None
            and isinstance(type_ann, NamedType)
            and type_ann.name in pred_pools
            and rng.random() < 0.88
        ):
            return rng.choice(pred_pools[type_ann.name])
        mode = rng.randint(0, 5)
        if mode <= 1:
            return rng.choice(BOUNDARY_WORDS)
        if mode == 2:
            return rng.randint(0, 31)
        if mode == 3:
            k = rng.randint(0, 63)
            delta = rng.choice((-1, 0, 1))
            return ((1 << k) + delta) & MASK64
        if mode == 4:
            return (rng.randint(1, 0xFFFFF) << 12) & MASK64
        return rng.getrandbits(64)
    raise ValueError(f"Cannot synthesize random value for non-scalar parameter '{t}'")


def fuzz_program(
    checked: CheckedProgram,
    trials_per_fn: int = 1000,
    seed: int = 0x5EED_2026,
    target_fn: Optional[str] = None,
) -> List[FnFuzzReport]:
    mod = load_python_module(checked, "zs_fuzz_mod")
    ZsMustError = mod.ZsMustError
    ZsTrapError = mod.ZsTrapError
    rng = random.Random(seed)
    pred_pools = build_predicate_pools(checked, mod, rng)
    reports: List[FnFuzzReport] = []

    for fname, contract in checked.fn_contracts.items():
        if target_fn is not None and fname != target_fn:
            continue
        if contract.is_ext:
            reports.append(FnFuzzReport(fname, skipped=True, skip_reason="ext declaration"))
            continue
        if any(pt not in (U64_TYPE, BOOL_TYPE) for pt in contract.param_phys_types):
            reports.append(
                FnFuzzReport(fname, skipped=True, skip_reason="takes reference/pointer parameter")
            )
            continue

        rep = FnFuzzReport(fn_name=fname)
        py_fn = getattr(mod, fname)

        # Build candidate argument vectors: deterministic boundary cross-product prefix + random
        candidates: List[Tuple[Any, ...]] = []
        arity = len(contract.param_phys_types)
        if arity == 0:
            candidates.append(())
        elif arity == 1 and contract.param_phys_types[0] == U64_TYPE:
            for w in BOUNDARY_WORDS:
                candidates.append((w,))
        elif arity == 2 and all(pt == U64_TYPE for pt in contract.param_phys_types):
            key_words = (
                0, 1, 2, 7, 8, 63, 64, 0xFFF, 0x1000, 0x2000,
                0xFFFF_FFFF_FFFF_F000, 0xFFFF_FFFF_FFFF_FFFF,
            )
            for a in key_words:
                for b in key_words:
                    candidates.append((a, b))

        while len(candidates) < trials_per_fn:
            candidates.append(
                tuple(
                    _gen_arg(pt, rng, p.type_ann, pred_pools)
                    for p, pt in zip(contract.params, contract.param_phys_types)
                )
            )

        for args in candidates[:trials_per_fn]:
            rep.total_trials += 1
            mod.reset_all_mem()
            try:
                py_fn(*args)
                rep.valid_inputs_tested += 1
            except ZsMustError as exc:
                msg = str(exc)
                if msg.startswith(f"Precondition failed at '{fname}'"):
                    rep.precondition_rejected += 1
                else:
                    rep.valid_inputs_tested += 1
                    shrunk_args, f_kind, f_msg = _shrink_counterexample(
                        fname, py_fn, mod.reset_all_mem, contract.param_phys_types,
                        args, ZsMustError, ZsTrapError,
                    )
                    rep.counterexamples.append(
                        Counterexample(
                            fn_name=fname,
                            args=shrunk_args,
                            failure_kind=f_kind,
                            message=f_msg,
                        )
                    )
                    break
            except ZsTrapError as exc:
                rep.valid_inputs_tested += 1
                shrunk_args, f_kind, f_msg = _shrink_counterexample(
                    fname, py_fn, mod.reset_all_mem, contract.param_phys_types,
                    args, ZsMustError, ZsTrapError,
                )
                rep.counterexamples.append(
                    Counterexample(
                        fn_name=fname,
                        args=shrunk_args,
                        failure_kind=f_kind,
                        message=f_msg or str(exc),
                    )
                )
                break

        reports.append(rep)

    return reports


def run_single_bit_fault_campaign(
    checked: CheckedProgram,
    mem_name: str,
    setup_fn_name: str,
    setup_args: Tuple[Any, ...],
    check_fn_name: str,
    check_args: Tuple[Any, ...],
    expected_clean_result: Any,
    error_sentinel: Any,
    word_Indices: Optional[Sequence[int]] = None,
) -> FaultSimReport:
    """Exhaustively flips every single bit (64 bits per word) across selected `mem` words
    after `setup_fn` runs, then calls `check_fn` to verify whether corruption is detected!
    """
    mod = load_python_module(checked, "zs_fault_mod")
    ZsError = mod.ZsError
    mem_decl = checked.mems[mem_name]
    slots = list(word_Indices) if word_Indices is not None else list(range(mem_decl.size))

    rep = FaultSimReport(mem_name=mem_name, bits_flipped_per_trial=1)
    setup_fn = getattr(mod, setup_fn_name)
    check_fn = getattr(mod, check_fn_name)

    # Verify clean baseline first
    mod.reset_all_mem()
    setup_fn(*setup_args)
    baseline = check_fn(*check_args)
    if baseline != expected_clean_result:
        raise RuntimeError(
            f"Baseline fault-sim run returned {baseline!r}, expected {expected_clean_result!r}"
        )

    for slot in slots:
        for bit in range(64):
            mask = 1 << bit
            rep.total_faults_injected += 1
            mod.reset_all_mem()
            setup_fn(*setup_args)
            arr = getattr(mod, mem_name)
            arr[slot] = (arr[slot] ^ mask) & MASK64
            try:
                res = check_fn(*check_args)
                if res == error_sentinel:
                    rep.detected_cleanly += 1
                else:
                    rep.silent_corruption_escapes += 1
                    if len(rep.escape_examples) < 5:
                        rep.escape_examples.append((slot, mask, res))
            except ZsError:
                rep.caught_by_must_or_trap += 1

    return rep
