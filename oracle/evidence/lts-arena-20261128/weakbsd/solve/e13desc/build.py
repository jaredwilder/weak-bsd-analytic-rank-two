import re, sys
src = open(sys.argv[1], encoding="utf-8").read().split("\n")
def L(a, b): return src[a - 1:b]
parts = []
parts += ["import Mathlib", "", "open WeierstrassCurve", ""]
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
NUM = {"5": "13", "25": "169", "50": "338", "10": "26", "20": "52"}
def tok(m):
    s = m.group(0)
    if s.isdigit():
        return NUM.get(s, s)
    if re.fullmatch(r"[A-Za-z_][A-Za-z_0-9]*", s):
        if s in ("ZMod",): return s
        s = s.replace("25", "\x01").replace("50", "\x02").replace("5", "13")
        return s.replace("\x01", "169").replace("\x02", "338")
    return s
# only touch code tokens, keep comments roughly (fine either way)
text = re.sub(r"[A-Za-z_][A-Za-z_0-9]*|\d+", tok, text)
text = text.replace("Nat.prime_five", "Nat.prime_thirteen")
text = text.replace("E13_descent_bound113", "E13_descent_bound15_E")
text += """

/-- the goal, stated on the literal curve y^2 = x^3 - 169x. -/
theorem E13_descent_bound15 :
    Nat.card ((⟨0,0,0,-169,0⟩ : WeierstrassCurve ℚ).toAffine.Point ⧸
      (zsmulAddGroupHom (α := (⟨0,0,0,-169,0⟩ : WeierstrassCurve ℚ).toAffine.Point) 2).range) ≤ 15 :=
  E13_descent_bound15_E

#print axioms E13_descent_bound15
#print axioms E13_descent_bound15_E"""
open(sys.argv[2], "w", encoding="utf-8", newline="\n").write(text + "\n")
print("lines", text.count("\n") + 1)
