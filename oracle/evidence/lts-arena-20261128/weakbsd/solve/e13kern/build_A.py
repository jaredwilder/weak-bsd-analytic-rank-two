"""Part A: the chi13 twist identity E13Q.LFunction n = chi13 n * E32Q.LFunction n, ported by token replacement
from the E5 sections of E5_CLOSED/fin.lean. Output imports the E13Base module (= fin.lean verbatim)."""
import re, sys
src = open(sys.argv[1], encoding="utf-8").read().split("\n")
def L(a, b): return src[a - 1:b]
parts = ["import E13Base", "", "open IsDedekindDomain WithZero IsDiscreteValuationRing", "", "set_option linter.style.longLine false", "set_option linter.unusedVariables false", ""]
parts += ["namespace E13T", ""]
parts += L(9741, 9790) + [""]          # E5part
parts += L(9794, 9883) + [""]          # E5two
parts += ["section E5five", "open IsDedekindDomain NumberField WeierstrassCurve IsLocalRing WithZero",
          "variable (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))"]
parts += L(9914, 9940) + [""]          # E5_vals_at_five
parts += L(9945, 9957) + [""]          # fact, chi5, chi5_sq
parts += L(9978, 10088) + [""]         # E5fiveB, bad_twist_full, ap_formula
parts += L(10176, 10184) + [""]        # chi5_reciprocity
parts += L(10420, 10554) + [""]        # E5redAll, W2bFinal
parts += L(10776, 10782) + [""]        # chi5_val, quadChar5_tri
parts += L(10821, 10833) + [""]        # E5_abs_le_sq
parts += ["end E13T", ""]
text = "\n".join(parts)
assert not re.search(r"^s*sorry", text, re.M), "sorry in part A"
NUM = {"5": "13", "25": "169", "1000000": "308915776", "1200": "8112", "15625": "4826809", "75": "507"}
KEEP = {"E32Q", "E32_red_count_odd", "E32_LFunction_rec", "E32_LFunction_ppow_zero", "E32_ap_formula",
        "E32_abs_le_sq", "theta_product_hasSumS"}
def tok(m):
    s = m.group(0)
    if s.isdigit():
        return NUM.get(s, s)
    if s in KEEP or "32" in s:
        return s
    s = s.replace("five", "thirteen")
    if "5" in s:
        s = s.replace("25", "\x01").replace("5", "13").replace("\x01", "169")
    return s
text = re.sub(r"[A-Za-zα-ωΑ-Ωχ_][A-Za-z_0-9α-ωΑ-Ωχ'₀-₉]*|\d+", tok, text)
# lines that are not a pure 5 -> 13 translation
text = text.replace("Nat.one_lt_pow (Nat.one_le_iff_ne_zero.mp hj) (by norm_num : 1 < 13)",
                    "Nat.one_lt_pow (Nat.one_le_iff_ne_zero.mp hj) (by norm_num : 1 < 13)")
open(sys.argv[2], "w", encoding="utf-8", newline="\n").write(text + "\n")
print("lines", text.count("\n") + 1)
