"""Part B for N: the scaled CM blocks mod 4N (E{N}L), Mellin match, q-series, the c_N = LFunction bridge and
Fr / Gr pieces, ported from E13Base (= E5_CLOSED/fin.lean) exactly as e13kern/build_B.py did for 13.
Usage: python gen_B.py N"""
import re
import sys

N = int(sys.argv[1])
here = sys.path[0]
src = open(here + "/../../e13kern/E13Base.lean", encoding="utf-8").read().split("\n")


def L(a, b):
    return src[a - 1:b]


parts = ["@@IMPORT@@", "", "open IsDedekindDomain WithZero IsDiscreteValuationRing", "",
         "set_option linter.style.longLine false", "set_option linter.unusedVariables false",
         "set_option maxHeartbeats 1000000", "set_option maxRecDepth 200000", "", "open E5T", ""]
parts += L(11642, 12066) + [""]
parts += L(12101, 12114) + [""]
parts += L(12372, 12483) + ["", "end E5Final", ""]
text = "\n".join(parts)
for nm, v in (("lat5_eq_sum s ab", "s"), ("latq_eq_sum t ab", "t")):
    old = "  convert h using 1\n  funext ab\n  exact " + nm
    assert old in text
    fn = nm.split()[0]
    lhs = "lat5 s" if v == "s" else "latq t"
    text = text.replace(old, "  rw [show " + lhs + " = fun ab => _ from funext (fun ab => " + fn + " " + v + " ab)]\n  exact h")
assert not re.search(r"^\s*sorry", text, re.M)
NUM = {"5": str(N), "20": str(4 * N), "400": str(16 * N * N), "800": str(32 * N * N)}
KEEP = {"E32Q", "theta_product_hasSumS", "theta_product_mellinS"}


def tok(m):
    s = m.group(0)
    if s.isdigit():
        return NUM.get(s, s)
    if s in KEEP or "32" in s:
        return s
    s = s.replace("five", "n" + str(N))
    if "5" in s:
        s = s.replace("5", str(N))
    return s


text = re.sub(r"[A-Za-zα-ωΑ-Ωχ_][A-Za-z_0-9α-ωΑ-Ωχ'₀-₉]*|\d+", tok, text)
CHI_T = f"  if n % {N} = 1 ∨ n % {N} = 4 then 1 else if n % {N} = 2 ∨ n % {N} = 3 then -1 else 0"
assert CHI_T in text
QR = sorted({(k * k) % N for k in range(1, N)})
text = text.replace(CHI_T, f"  if n % {N} = 0 then 0 else if " + " ∨ ".join(f"n % {N} = {r}" for r in QR) + " then 1 else -1")
text = text.replace("@@IMPORT@@", f"import E{N}A")
open(f"{here}/E{N}B.lean", "w", encoding="utf-8", newline="\n").write(text + "\n")
print("lines", text.count("\n") + 1)
