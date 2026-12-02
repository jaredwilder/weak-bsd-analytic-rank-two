"""Part C: THE E13 KERNEL FUNCTIONAL EQUATION Fr13(1/x) = -(5408 x^2) Fr13(5408 x).
Ported pieces of E5's GAP A chain (mod 20 -> mod 52, -10 -> -26, -40 -> -104) plus new pieces
(e13C_mid.part: Finset dual kernel; e13C_end.part: the symbolic Gauss-sum residue formula replacing E5's
400 brute-force residue certificates, Fr13_inv and the FE). Imports E13B."""
import re, sys
src = open(sys.argv[1], encoding="utf-8").read().split("\n")
here = sys.argv[3]
def L(a, b): return src[a - 1:b]
def port(lines):
    text = "\n".join(lines)
    NUM = {"5": "13", "20": "52", "10": "26", "40": "104"}
    def tok(m):
        s = m.group(0)
        if s.isdigit():
            return NUM.get(s, s)
        if s.startswith("ζ20"):
            return "ζ52" + s[3:].replace("five", "thirteen")
        s = s.replace("five", "thirteen")
        if "5" in s:
            s = s.replace("5", "13")
        return s
    return re.sub(r"[A-Za-zα-ωΑ-Ωχζ_][A-Za-z_0-9α-ωΑ-Ωχζ'₀-₉]*|\d+", tok, text)
mid = open(here + "/e13C_mid.part", encoding="utf-8").read()
end = open(here + "/e13C_end.part", encoding="utf-8").read()
out = ["import E13B", "", "open IsDedekindDomain WithZero IsDiscreteValuationRing", "",
       "set_option linter.style.longLine false", "set_option linter.unusedVariables false",
       "set_option maxHeartbeats 1000000", "set_option maxRecDepth 200000", "", "open E13T", "",
       "namespace E13K", "open HurwitzZeta Real Complex", ""]
out.append(port(L(12500, 12517)))
out.append(port(L(12528, 12539)))
out.append(port(L(12579, 12594)))
out.append(mid)
out.append("def chi13i (n : ℤ) : ℤ :=\n  if n % 13 = 0 then 0 else if n % 13 = 1 ∨ n % 13 = 3 ∨ n % 13 = 4 ∨ n % 13 = 9 ∨ n % 13 = 10 ∨ n % 13 = 12 then 1 else -1")
out.append(port(L(12622, 12625)))
out.append(port(L(12628, 12767)))
out.append(port(L(12805, 12806)))
out.append(port(L(12928, 12949)))
out.append(port(L(12992, 13032)))
out.append(end)
text = "\n\n".join(out) + "\n"
assert not re.search(r"^\s*sorry", text, re.M)
open(sys.argv[2], "w", encoding="utf-8", newline="\n").write(text)
print("lines", text.count("\n") + 1)
