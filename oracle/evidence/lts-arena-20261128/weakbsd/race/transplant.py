#!/usr/bin/env python3
"""Transplant a line range of a Lean file onto a new curve (kbk process r8).

Every declaration NAMED inside the range is renamed NAME -> NAME_w (whole-word, inside the range only), so the
copy never clashes with the original; then literal substitutions (e.g. the curve's coefficients) are applied.
Usage: transplant.py SRC START END OUT_APPEND 'old=>new' ...   (appends the transformed range to OUT_APPEND)
"""
import re, sys

src, start, end, out = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
subs = [a.split("=>", 1) for a in sys.argv[5:]]
lines = open(src, encoding="utf-8").read().split("\n")
chunk = "\n".join(lines[start - 1:end])
decl = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+)?(?:noncomputable\s+)?"
                  r"(?:theorem|lemma|def|abbrev|instance)\s+([^\s:({\[]+)", re.M)
names = sorted({m.group(1) for m in decl.finditer(chunk)}, key=len, reverse=True)
for n in names:
    chunk = re.sub(r"(?<![\w.'])" + re.escape(n) + r"(?![\w'])", n + "_w", chunk)
for old, new in subs:
    chunk = chunk.replace(old, new)
with open(out, "a", encoding="utf-8") as f:
    f.write("\n\n/- ===== transplant of lines %d-%d (%d decls renamed _w) ===== -/\n" % (start, end, len(names)))
    f.write(chunk + "\n")
print("renamed", len(names), "decls:", " ".join(names[:40]))
