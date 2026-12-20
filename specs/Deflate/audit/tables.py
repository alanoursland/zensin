"""Checks the tables in specs/Deflate/Tables.lean against the ones in RFC 1951's text.

Usage: python3 specs/Deflate/audit/tables.py RFC_DIR, run from the repository root, where
RFC_DIR holds rfc1951.txt from https://www.rfc-editor.org/rfc/. It checks the length and
distance tables (§3.2.5), the fixed literal/length code lengths (§3.2.6) and the order of
the code-length code lengths (§3.2.7). Only length symbol 284 should differ, by the
DECISION (zlib) in Tables.lean. Exits with status 1 if anything else differs.

These tables are shared by the decoder and the rules in Relation.lean, so the agreement
theorems can't catch a mistake in them. This script and the tests against zlib can.
"""
import re, sys, pathlib
rfc = pathlib.Path(sys.argv[1], "rfc1951.txt").read_text()
lean = pathlib.Path("specs/Deflate/Tables.lean").read_text()
failures = []

def check(name, ok, detail=""):
    print(("ok      " if ok else "DIFFERS ") + name + (f": {detail}" if detail and not ok else ""))
    if not ok:
        failures.append(name)

def lean_list(name):
    body = lean[lean.index(f"def {name}"):]; body = body[body.index("[")+1: body.index("]")]
    return [tuple(map(int, t)) for t in re.findall(r"⟨(\d+), (\d+), (\d+)⟩", body)]

# §3.2.5 tables: rows like "257   0     3       267   1   15,16     277   4   67-82"
start = rfc.index("Code Bits Length(s)")
mid = rfc.index("The extra bits should be interpreted", start)
end = rfc.index("3.2.6. Compression with fixed", mid)
def rows(t):
    out = {}
    for line in t.splitlines():
        for code, extra, rng in re.findall(r"(\d+)\s+(\d+)\s+(\d+(?:[-,]\d+)?)", line):
            a = list(map(int, re.split(r"[-,]", rng))); out[int(code)] = (int(extra), a[0], a[-1])
    return out
lens, dists = rows(rfc[start:mid]), rows(rfc[mid:end])
L = [lens[c] for c in range(257, 286)]; D = [dists[c] for c in range(30)]
mine_L, mine_D = lean_list("lengthRanges"), lean_list("distanceRanges")
diff_L = [(257 + i, a, b) for i, (a, b) in enumerate(zip(L, mine_L)) if a != b]
check("lengthRanges has 29 rows", len(mine_L) == 29, str(len(mine_L)))
check("lengthRanges matches §3.2.5, except 284's high end (DECISION (zlib))",
      diff_L == [(284, (5, 227, 257), (5, 227, 258))], str(diff_L))
diff_D = [(i, a, b) for i, (a, b) in enumerate(zip(D, mine_D)) if a != b]
check("distanceRanges has 30 rows", len(mine_D) == 30, str(len(mine_D)))
check("distanceRanges matches §3.2.5", diff_D == [], str(diff_D))

# §3.2.6: "Lit Value    Bits ..." rows like "0 - 143     8"
s6 = rfc[end:rfc.index("3.2.7. Compression with dynamic", end)]
fixed = [(int(a), int(b), int(n)) for a, b, n in re.findall(r"\n\s+(\d+) - (\d+)\s+(\d)\s", s6)]
want = " ++ ".join(f"List.replicate {b - a + 1} {n}" for a, b, n in fixed)
check("fixedLiteralLengths matches §3.2.6", want in lean, want)

# §3.2.7: the order of the code-length code lengths.
s7 = rfc[end:rfc.index("3.3. Compliance", end)]
order = re.search(r"\(HCLEN \+ 4\) x 3 bits: code lengths for the code length\s+"
                  r"alphabet given just above, in the order: ([\d, \n]+)", s7)
rfc_order = [int(x) for x in re.findall(r"\d+", order.group(1))] if order else None
mine_order = [int(x) for x in re.findall(
    r"\d+", re.search(r"def codeLengthOrder : List Nat :=\s*\[([^\]]*)\]", lean).group(1))]
check("codeLengthOrder matches §3.2.7", rfc_order == mine_order, f"{rfc_order} vs {mine_order}")

sys.exit(1 if failures else 0)
