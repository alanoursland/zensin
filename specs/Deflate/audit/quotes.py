"""Checks that each phrase in double quotes in the specification appears in RFC 1950 or 1951.

Usage: python3 specs/Deflate/audit/quotes.py RFC_DIR, run from the repository root, where
RFC_DIR holds rfc1950.txt and rfc1951.txt from https://www.rfc-editor.org/rfc/. Prints each
quoted phrase that neither RFC contains. Some are not quotations, such as command-line
options; the rest are misquotations.
"""
import re, sys, pathlib
rfc = {}
for n in ("1950", "1951"):
    t = pathlib.Path(sys.argv[1], f"rfc{n}.txt").read_text()
    t = re.sub(r"\n\s*\n\s*\n[^\n]*\[Page \d+\]\s*\n\s*\x0c?\s*RFC \d+[^\n]*\n", "\n", t)  # page breaks
    t = re.sub(r"(\w)-\n\s+(\w)", r"\1-\2", t)  # words split at a line break
    rfc[n] = re.sub(r"\s+", " ", t)
bad = 0
for f in sorted(pathlib.Path("specs/Deflate").rglob("*.lean")) + [pathlib.Path("specs/Deflate/README.md"), pathlib.Path("specs/Deflate/AUDIT.md")]:
    text = f.read_text()
    which = "1950" if f.name == "Zlib.lean" else None
    for m in re.finditer(r'"([^"\n]*(?:\n[^"\n]*){0,6}?)"', text):
        q = re.sub(r"\s*(--|>|\|)?\s*\n\s*(--|>)?\s*", " ", m.group(1)).strip()
        q = re.sub(r"\s+", " ", q)
        if len(q) < 12 or "{" in q: continue
        parts = [p.strip() for p in re.split(r"\s*(?:\.\.\.|…)\s*", q) if p.strip()]
        found = [n for n in rfc if all(p in rfc[n] for p in parts)]
        if not found:
            bad += 1; print(f"NOT FOUND {f}: {q!r}")
print("not found:", bad)
