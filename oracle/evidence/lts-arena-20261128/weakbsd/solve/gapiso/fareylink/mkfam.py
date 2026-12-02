"""mkfam.py N : write EnFareyLink_N.lean = (farey41 certificate file + link_part) re-instantiated for prime N
from ../farey41/certN.json. N=41 must reproduce the 41 file byte-for-byte (self-test)."""
import json, sys, re, os
H = os.path.dirname(os.path.abspath(__file__))
N = int(sys.argv[1])
base = open(os.path.join(H, "..", "farey41", "E41Chi41Farey.lean"), encoding="utf-8").read()
link = open(os.path.join(H, "link_part.lean"), encoding="utf-8").read()
txt = base + link
d = json.load(open(os.path.join(H, "..", "farey41", "cert%d.json" % N), encoding="utf-8"))
assert d["N"] == N and len(d["paths"]) == N and len(d["x"]) == 96
# protected blocks: row41 table and rep table are N-independent
def cut(t, start, endmark):
    i = t.index(start); j = t.index(endmark, i) + len(endmark); return t[:i], t[i:j], t[j:]
pre, rowblk, post = cut(txt, "def row41 : Fin 96", "\n]\n")
txt = pre + "@@ROW@@" + post
pre, repblk, post = cut(txt, "def rep : Vertex", "\n]\n")
txt = pre + "@@REP@@" + post
pre, _, post = cut(txt, "def FareyPath41 : Fin 41", "\n]\n")
paths = ",\n".join("  [" + ", ".join("⟨%d, %d, %d, %d, %d⟩" % tuple(e) for e in p) + "]" for p in d["paths"])
txt = pre + "@@PATH@@" + post
pre, _, post = cut(txt, "def coef41 : Fin 96", "\n]\n")
txt = pre + "@@COEF@@" + post
txt = txt.replace("a^20 % 41", "a^@@H@@ % 41").replace("41", str(N)).replace("@@H@@", str((N - 1) // 2))
txt = txt.replace("@@PATH@@", "def FareyPath%d : Fin %d → List FareyEdge := ![\n%s\n]\n" % (N, N, paths))
txt = txt.replace("@@COEF@@", "def coef%d : Fin 96 → ℤ := ![\n  %s\n]\n" % (N, ", ".join(map(str, d["x"]))))
txt = txt.replace("@@ROW@@", rowblk.replace("row41", "row%d" % N)).replace("@@REP@@", repblk)
out = os.path.join(H, "EFareyLink_%d.lean" % N)
open(out, "w", encoding="utf-8", newline="\n").write(txt)
print(out, len(txt))
