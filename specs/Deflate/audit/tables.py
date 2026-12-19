"""Compares the tables in specs/Deflate/Tables.lean with the ones in RFC 1951's text.

Usage: python3 specs/Deflate/audit/tables.py RFC_DIR, run from the repository root, where
RFC_DIR holds rfc1951.txt from https://www.rfc-editor.org/rfc/. Prints the rows that differ:
only length symbol 284 should, by the DECISION (zlib) in Tables.lean.
"""
import re, sys, pathlib
rfc = pathlib.Path(sys.argv[1], "rfc1951.txt").read_text()
lean = pathlib.Path("specs/Deflate/Tables.lean").read_text()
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
print("rows parsed:", len(lens), len(dists))
L = [lens[c] for c in range(257, 286)]; D = [dists[c] for c in range(30)]
mine_L, mine_D = lean_list("lengthRanges"), lean_list("distanceRanges")
print("length rows differing:", [(257+i, a, b) for i, (a, b) in enumerate(zip(L, mine_L)) if a != b])
print("distance rows differing:", [(i, a, b) for i, (a, b) in enumerate(zip(D, mine_D)) if a != b])
print(len(L), len(mine_L), len(D), len(mine_D))
s6 = rfc[end:rfc.index("3.2.7. Compression with dynamic", end)]
print(re.findall(r"\n\s+(\d+) - (\d+)\s+(\d)\s", s6))
s7 = rfc[end:rfc.index("3.3. Compliance", end)]
order = re.search(r"\(HCLEN \+ 4\) x 3 bits: code lengths for the code length\s+alphabet given just above, in the order: ([\d, \n]+)", s7)
print("order:", re.sub(r"\s+", " ", order.group(1)).strip() if order else s7[:0])
print(re.search(r"codeLengthOrder : List Nat :=\s*\[([^\]]*)\]", lean).group(1))
