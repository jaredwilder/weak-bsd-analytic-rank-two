"""Curve pipeline loader (kbk process round 1): which pieces of the E32 close are curve-generic
and which are curve-specific, read from the local CLEAN close file. One call; no box, no model.

Usage: python curve_pipeline.py [close.lean]
"""
import re
import sys
from pathlib import Path

HERE = Path(__file__).parent
SRC = Path(sys.argv[1]) if len(sys.argv) > 1 else HERE / "s7t4_E32_weakBSD_CLEAN.lean"

# A declaration is curve-specific if its statement mentions the E32 curve or its Gaussian data.
SPECIFIC = re.compile(r"E32|hcA6|\bhc\b|hc_|LambdaE32|latF|lat1|lat2|Gnorm|E32R|E32Q|-1, 0⟩")
DECL = re.compile(r"^(?:private |noncomputable |protected )*(theorem|lemma|def|instance|abbrev)\s+([^\s:(\[{]+)")


def main() -> int:
    text = SRC.read_text(encoding="utf-8").splitlines()
    decls = []
    for i, line in enumerate(text):
        m = DECL.match(line)
        if not m:
            continue
        # statement = header line up to ':=' (at most 8 lines)
        stmt = " ".join(text[i:i + 8]).split(":=")[0]
        decls.append((m.group(2), bool(SPECIFIC.search(stmt)), i + 1))
    gen = [d for d in decls if not d[1]]
    spec = [d for d in decls if d[1]]
    print(f"file {SRC.name}: {len(text)} lines, {len(decls)} declarations")
    print(f"GENERIC (reusable for any curve): {len(gen)}")
    print(f"CURVE-SPECIFIC (redo per curve):  {len(spec)}")
    lines_spec = sum(1 for _ in spec)
    print("first 25 curve-specific:", ", ".join(d[0] for d in spec[:25]))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
