"""Part B: E13L (the 338 scaled CM blocks mod 52, Mellin match, q-series), the c13 = LFunction bridge and the
E13 analytic pieces (Fr13, match, series, continuity, decay, Gr), ported by token replacement from E5_CLOSED/fin.lean.
Imports e13A (the chi13 twist identity)."""
import re, sys
src = open(sys.argv[1], encoding="utf-8").read().split("\n")
def L(a, b): return src[a - 1:b]
parts = ["import E13A", "", "open IsDedekindDomain WithZero IsDiscreteValuationRing", "", "set_option linter.style.longLine false", "set_option linter.unusedVariables false",
         "set_option maxHeartbeats 1000000", "set_option maxRecDepth 200000", "", "open E13T", ""]
parts += L(11642, 12066) + [""]        # namespace E5L ... end E5L
parts += L(12101, 12114) + [""]        # chi5_bridge, c5_eq_E5_LFunction
parts += L(12372, 12483) + ["", "end E5Final", ""]   # E5Final up to Gr5_one
text = "\n".join(parts)
# convert would unfold the 2704-element residue filter: rewrite the summand function instead
for nm, v in (("lat5_eq_sum s ab", "s"), ("latq_eq_sum t ab", "t")):
    old = "  convert h using 1\n  funext ab\n  exact " + nm
    assert old in text
    fn = nm.split()[0]
    lhs = "lat5 s" if v == "s" else "latq t"
    text = text.replace(old, "  rw [show " + lhs + " = fun ab => _ from funext (fun ab => " + fn + " " + v + " ab)]\n  exact h")
assert not re.search(r"^\s*sorry", text, re.M)
CHI_OLD = "  if n % 5 = 1 ∨ n % 5 = 4 then 1 else if n % 5 = 2 ∨ n % 5 = 3 then -1 else 0"
assert CHI_OLD in text
text = text.replace(CHI_OLD, "  if n % 5 = 0 then 0 else if n % 5 = 1 ∨ n % 5 = 3 ∨ n % 5 = 4 ∨ n % 5 = 9 ∨ n % 5 = 10 ∨ n % 5 = 12 then 1 else -1")
NUM = {"5": "13", "20": "52", "400": "2704", "800": "5408", "18": "338"}
KEEP = {"E32Q", "theta_product_hasSumS", "theta_product_mellinS"}
def tok(m):
    s = m.group(0)
    if s.isdigit():
        return NUM.get(s, s)
    if s in KEEP or "32" in s:
        return s
    s = s.replace("five", "thirteen")
    if "5" in s:
        s = s.replace("5", "13")
    return s
text = re.sub(r"[A-Za-zα-ωΑ-Ωχ_][A-Za-z_0-9α-ωΑ-Ωχ'₀-₉]*|\d+", tok, text)
open(sys.argv[2], "w", encoding="utf-8", newline="\n").write(text + "\n")
print("lines", text.count("\n") + 1)
