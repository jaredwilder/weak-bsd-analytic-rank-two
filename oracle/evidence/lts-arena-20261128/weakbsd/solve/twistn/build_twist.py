"""Port the E5 coefficient-twist block (fin.lean 9739-10300: E5Q, its LFunction Hecke recursion, the twist of
its point counts against E32, reduction counts) to y^2 = x^3 - P^2 x. Base = fin.lean 1..10300 kept verbatim
(the generic twist theorems live there), ported block appended with 5 -> P token replacement.
Usage: python build_twist.py fin.lean out.lean P
"""
import re
import sys

src = open(sys.argv[1], encoding="utf-8").read().split("\n")
P = int(sys.argv[3])
base = src[:10300]
block = "\n".join(src[9738:10300])
NUM = {"5": str(P), "25": str(P * P), "50": str(2 * P * P), "10": str(2 * P), "20": str(4 * P),
       "1000000": str(64 * P ** 6)}


def tok(m):
    s = m.group(0)
    if s.isdigit():
        return NUM.get(s, s)
    if re.fullmatch(r"[A-Za-z_][A-Za-z_0-9]*", s):
        if s in ("ZMod",):
            return s
        s = s.replace("25", "\x01").replace("50", "\x02").replace("5", str(P))
        return s.replace("\x01", str(P * P)).replace("\x02", str(2 * P * P))
    return s


block = re.sub(r"[A-Za-z_][A-Za-z_0-9]*|\d+", tok, block)
block = block.replace("Nat.prime_five", "(show Nat.Prime %d by norm_num)" % P)
out = "\n".join(base) + "\n\n/-! ===== PORTED TWIST BLOCK, n = %d ===== -/\n" % P + block + "\n"
names = sorted(set(re.findall(r"^theorem (E%d\S+)" % P, block, re.M)))
out += "\n" + "\n".join("#print axioms %s" % n for n in names[-6:]) + "\n"
open(sys.argv[2], "w", encoding="utf-8", newline="\n").write(out)
print("ported theorems:", len(names), names[:12])
