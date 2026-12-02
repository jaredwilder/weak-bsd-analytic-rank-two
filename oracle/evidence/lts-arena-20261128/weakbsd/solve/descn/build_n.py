"""Port the closed E5 2-descent (fin.lean) to y^2 = x^3 - P^2 x for an odd prime P = 5 mod 8.
Generalises e13desc/build.py (CLEAN first fire at P = 13). Usage: python build_n.py fin.lean out.lean P
The only P-specific mathematics is the conic obstruction a^2 = 2 b^2 mod P, which holds because 2 is a
non-residue mod every prime P = 5 mod 8; the mod-P key is checked by `decide` over ZMod P.
"""
import re
import sys

src = open(sys.argv[1], encoding="utf-8").read().split("\n")
P = int(sys.argv[3])
assert P % 8 == 5


def L(a, b):
    return src[a - 1:b]


parts = ["import Mathlib", "", "open WeierstrassCurve", ""]
parts += L(3333, 3348) + ["end E5R", ""]
parts += L(3558, 3618) + [""]
parts += L(3624, 3664) + [""]
parts += L(3693, 3706) + [""]
parts += L(3729, 3766) + [""]
parts += L(3967, 3977) + ["end E5D", ""]
parts += L(4027, 4063) + [""]
parts += L(4090, 4141) + [""]
parts += L(4182, 4209) + [""]
parts += L(4278, 4336) + [""]
parts += L(4341, 4427) + [""]
parts += L(4432, 4631) + [""]
parts += L(4636, 5003) + [""]
parts += L(5006, 5008)
text = "\n".join(parts)
text = text.replace("  | sorry\n", "\n")
assert "sorry" not in text

NUM = {"5": str(P), "25": str(P * P), "50": str(2 * P * P), "10": str(2 * P), "20": str(4 * P)}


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


text = re.sub(r"[A-Za-z_][A-Za-z_0-9]*|\d+", tok, text)
# divisor case splits over ±P², ±2P² grow with P: give interval_cases room (e37d timed out at 200000)
text = text.replace("\ntheorem div%d " % (P * P), "\nset_option maxHeartbeats 8000000 in\ntheorem div%d " % (P * P))
text = text.replace("\ntheorem div%d " % (2 * P * P), "\nset_option maxHeartbeats 8000000 in\ntheorem div%d " % (2 * P * P))
# the mod-P conic key `decide`s over all P^2 pairs: e61d hit maximum recursion depth at P = 61
text = text.replace("\ntheorem mod%d_key " % P,
                    "\nset_option maxRecDepth 200000 in\nset_option maxHeartbeats 8000000 in\ntheorem mod%d_key " % P)
text = text.replace("Nat.prime_five", "(show Nat.Prime %d by norm_num)" % P)
text = text.replace("E%d_descent_bound1%d" % (P, P), "E%d_descent_bound15_E" % P)
Q = P * P
text += """

/-- the goal, stated on the literal curve y^2 = x^3 - %(Q)dx. -/
theorem E%(P)d_descent_bound15 :
    Nat.card ((⟨0,0,0,-%(Q)d,0⟩ : WeierstrassCurve ℚ).toAffine.Point ⧸
      (zsmulAddGroupHom (α := (⟨0,0,0,-%(Q)d,0⟩ : WeierstrassCurve ℚ).toAffine.Point) 2).range) ≤ 15 :=
  E%(P)d_descent_bound15_E
#print axioms E%(P)d_descent_bound15
""" % {"P": P, "Q": Q}
open(sys.argv[2], "w", encoding="utf-8", newline="\n").write(text)
