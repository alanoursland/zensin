"""Guy Steele / IDL-Capture Source-to-Source Language Grower (`zsc grow`).

Demonstrates why Zensin's 1-token keyword-anchored local disambiguation is so
powerful: higher-level systems constructs (`bitfield` and strided `table` records)
can be parsed unambiguously with simple regex capture groups—zero symbol table—and
expanded into 100% pure, canonically formatted `Zs-0` verified by the standard
proving pipeline.
"""

from __future__ import annotations
import re
from typing import List, Tuple
from .parser import parse
from .printer import print_program


class GrowError(Exception):
    pass


# Keyword-anchored top-level capture patterns (1-token locally disambiguated!)
BITFIELD_BLOCK_RE = re.compile(
    r"(?m)^[ \t]*bitfield[ \t]+([A-Za-z_][A-Za-z0-9_]*)[ \t]*\{([^}]*)\}"
)
BITFIELD_ENTRY_RE = re.compile(
    r"^[ \t]*([A-Za-z_][A-Za-z0-9_]*)[ \t]*:[ \t]*(\d+)[ \t]*\.\.[ \t]*(\d+)[ \t]*$"
)

TABLE_BLOCK_RE = re.compile(
    r"(?m)^[ \t]*table[ \t]+([A-Za-z_][A-Za-z0-9_]*)[ \t]*\[[ \t]*(\d+)[ \t]*\][ \t]*\{([^}]*)\}"
)
TABLE_ENTRY_RE = re.compile(
    r"^[ \t]*([A-Za-z_][A-Za-z0-9_]*)[ \t]*:[ \t]*([A-Za-z_][A-Za-z0-9_#() ,]*?)[ \t]*$"
)


def _strip_line_comment(line: str) -> str:
    idx = line.find("//")
    return line[:idx] if idx >= 0 else line


def _expand_bitfield(match: re.Match) -> str:
    bf_name = match.group(1)
    raw_body = match.group(2)

    fields: List[Tuple[str, int, int]] = []
    occupied_bits = 0
    seen_names = set()

    for raw_line in raw_body.splitlines():
        line = _strip_line_comment(raw_line).strip()
        if not line:
            continue
        em = BITFIELD_ENTRY_RE.match(line)
        if not em:
            raise GrowError(f"Malformed entry '{line}' in bitfield '{bf_name}' (expected 'name: lo..hi')")
        fname, lo_s, hi_s = em.group(1), em.group(2), em.group(3)
        lo, hi = int(lo_s), int(hi_s)
        if fname in seen_names:
            raise GrowError(f"Duplicate field '{fname}' in bitfield '{bf_name}'")
        seen_names.add(fname)
        if not (0 <= lo < hi <= 64):
            raise GrowError(
                f"Invalid bit range {lo}..{hi} for '{bf_name}.{fname}' (must satisfy 0 <= lo < hi <= 64)"
            )
        width = hi - lo
        shifted_mask = ((1 << width) - 1) << lo
        if occupied_bits & shifted_mask:
            raise GrowError(f"Overlapping bit range {lo}..{hi} for '{bf_name}.{fname}' in bitfield '{bf_name}'")
        occupied_bits |= shifted_mask
        fields.append((fname, lo, hi))

    if not fields:
        raise GrowError(f"Bitfield '{bf_name}' must declare at least one field")

    chunks: List[str] = [f"// --- Grown from `bitfield {bf_name}` ---"]
    for fname, lo, hi in fields:
        width = hi - lo
        max_val = (1 << width) - 1
        max_hex = hex(max_val)
        clear_mask_hex = hex((~(max_val << lo)) & 0xFFFF_FFFF_FFFF_FFFF)
        pred_name = f"{bf_name}_{fname}_Fits"

        if width < 64:
            chunks.append(f"pred {pred_name}(val: u64) {{\n    val <= {max_hex}\n}}")
            shift_extract = f"(word >> {lo})" if lo > 0 else "word"
            chunks.append(
                f"fn {bf_name}_get_{fname}(word: u64) -> (val: {pred_name}) {{\n"
                f"    let extracted = {shift_extract} & {max_hex}\n"
                f"    return extracted\n"
                f"}}"
            )
            shift_insert = f"(val << {lo})" if lo > 0 else "val"
            chunks.append(
                f"fn {bf_name}_set_{fname}(word: u64, val: {pred_name}) -> (updated: u64) {{\n"
                f"    let cleared = word & {clear_mask_hex}\n"
                f"    let merged = cleared | {shift_insert}\n"
                f"    return merged\n"
                f"}}"
            )
        else:
            chunks.append(
                f"fn {bf_name}_get_{fname}(word: u64) -> (val: u64) {{\n    return word\n}}"
            )
            chunks.append(
                f"fn {bf_name}_set_{fname}(word: u64, val: u64) -> (updated: u64) {{\n    return val\n}}"
            )

    return "\n\n".join(chunks)


def _expand_table(match: re.Match) -> str:
    t_name = match.group(1)
    cap = int(match.group(2))
    raw_body = match.group(3)

    if cap <= 0:
        raise GrowError(f"Table '{t_name}' capacity must be > 0")

    cols: List[Tuple[str, str]] = []
    seen_cols = set()
    for raw_line in raw_body.splitlines():
        line = _strip_line_comment(raw_line).strip()
        if not line:
            continue
        em = TABLE_ENTRY_RE.match(line)
        if not em:
            raise GrowError(f"Malformed field '{line}' in table '{t_name}' (expected 'field: Type')")
        cname, ctype = em.group(1), em.group(2).strip()
        if cname in seen_cols:
            raise GrowError(f"Duplicate column '{cname}' in table '{t_name}'")
        if ctype == "bool" or "#" in ctype:
            raise GrowError(
                f"Table '{t_name}.{cname}' uses '{ctype}'; contiguous word tables store u64 or u64-predicates"
            )
        seen_cols.add(cname)
        cols.append((cname, ctype))

    if not cols:
        raise GrowError(f"Table '{t_name}' must declare at least one field")

    stride = len(cols)
    total_words = cap * stride
    row_pred = f"{t_name}_Row"
    mem_name = f"{t_name}_mem"

    chunks: List[str] = [
        f"// --- Grown from `table {t_name}[{cap}]` ---",
        f"const {t_name}_CAP: u64 = {cap}",
        f"const {t_name}_STRIDE: u64 = {stride}",
        f"mem {mem_name}[{total_words}]",
        f"pred {row_pred}(row: u64) {{\n    row < {cap}\n}}",
    ]

    for col_idx, (cname, ctype) in enumerate(cols):
        offset_expr = f"(row * {stride}) + {col_idx}" if col_idx > 0 else f"row * {stride}"
        chunks.append(
            f"fn {t_name}_get_{cname}(row: {row_pred}) -> (val: u64) {{\n"
            f"    let slot = {offset_expr}\n"
            f"    must(slot < {total_words})\n"
            f"    return {mem_name}[slot]\n"
            f"}}"
        )
        chunks.append(
            f"fn {t_name}_set_{cname}(row: {row_pred}, val: {ctype}) {{\n"
            f"    let slot = {offset_expr}\n"
            f"    must(slot < {total_words})\n"
            f"    {mem_name}[slot] = val\n"
            f"}}"
        )
        # Only expose direct `#` mutable word references for unconstrained `u64` columns
        # so predicate-guarded columns cannot have their invariant bypassed via `@ref`!
        if ctype in ("u64", "Word"):
            chunks.append(
                f"fn {t_name}_ref_{cname}(row: {row_pred}) -> (ptr: u64#) {{\n"
                f"    let slot = {offset_expr}\n"
                f"    must(slot < {total_words})\n"
                f"    return #{mem_name}[slot]\n"
                f"}}"
            )

    return "\n\n".join(chunks)


def grow_source(zsg_source: str, canonical_format: bool = True) -> str:
    """Expands `bitfield` and `table` declarations into pure `Zs-0` source."""
    stage1 = BITFIELD_BLOCK_RE.sub(_expand_bitfield, zsg_source)
    stage2 = TABLE_BLOCK_RE.sub(_expand_table, stage1)

    # Catch any leftover unexpanded `bitfield` or `table` header that had syntax errors
    for kw in ("bitfield", "table"):
        m = re.search(rf"(?m)^[ \t]*{kw}\b", stage2)
        if m:
            line_no = stage2[: m.start()].count("\n") + 1
            raise GrowError(f"Unclosed or malformed '{kw}' declaration at line {line_no}")

    if canonical_format:
        ast = parse(stage2)
        return print_program(ast)
    return stage2
