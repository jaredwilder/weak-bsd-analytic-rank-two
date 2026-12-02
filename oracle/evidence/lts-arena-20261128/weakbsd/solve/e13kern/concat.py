"""Single-file receipt: fin.lean (E13Base) + e13A + e13B + e13C + e13D with the module imports dropped."""
import sys
d = sys.argv[1]
base = open(d + "/E13Base.lean", encoding="utf-8").read().rstrip("\n").split("\n")
assert base[0].startswith("import ")
# scope fin.lean's file-level `open`s (as the module boundary did in the E13Base -> E13A chain)
out = ["\n".join([base[0], "", "section FinBase"] + base[1:] + ["", "end FinBase"])]
for f in ("e13A.lean", "e13B.lean", "e13C.lean", "e13D.lean"):
    lines = open(d + "/" + f, encoding="utf-8").read().split("\n")
    assert lines[0].startswith("import E13")
    out.append("\n".join(lines[1:]))
open(d + "/e13k.lean", "w", encoding="utf-8", newline="\n").write("\n\n".join(out) + "\n")
print("ok")
