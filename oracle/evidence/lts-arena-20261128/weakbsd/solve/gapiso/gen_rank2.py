"""Generate the Lean rank>=2 file for y^2 = x^3 - n^2 x from two points (the E34 template, any n).
Usage: python gen_rank2.py n x1 y1 x2 y2 out.lean
Uses the general lemmas of E34Rank1.lean (everything before '/-! ## E34 -/'); emits the curve section with,
for each of the 12 descent cases, a provably non-square coordinate (negative, or numerator not a square)."""
import sys
from fractions import Fraction as F
from math import isqrt

n = int(sys.argv[1])
P = (F(sys.argv[2]), F(sys.argv[3]))
Q = (F(sys.argv[4]), F(sys.argv[5]))
out = sys.argv[6]
src = open("E34Rank1.lean", encoding="utf-8").read()
head = src.split("/-! ## E34 -/")[0]

assert P[1] ** 2 == P[0] ** 3 - n * n * P[0] and Q[1] ** 2 == Q[0] ** 3 - n * n * Q[0]
lam = (Q[1] - P[1]) / (Q[0] - P[0])
xS = lam * lam - P[0] - Q[0]


def issq_nat(m):
    return m >= 0 and isqrt(m) ** 2 == m


def lit(q):
    q = F(q)
    s = f"({q.numerator} : ℚ)" if q.denominator == 1 else f"({q.numerator} / {q.denominator} : ℚ)"
    return s


def comps(x):
    """the four translate cases: list of (expr-in-x as Lean text, value) triples per case"""
    X = lit(x)
    return [
        [(f"{X}", x), (f"{X} - {n}", x - n), (f"{X} + {n}", x + n)],
        [(f"-{n} ^ 2 / {X}", -F(n * n) / x), (f"-{n} ^ 2 / {X} - {n}", -F(n * n) / x - n),
         (f"-{n} ^ 2 / {X} + {n}", -F(n * n) / x + n)],
        [(f"{n} * ({X} + {n}) / ({X} - {n})", n * (x + n) / (x - n)),
         (f"{n} * ({X} + {n}) / ({X} - {n}) - {n}", n * (x + n) / (x - n) - n),
         (f"{n} * ({X} + {n}) / ({X} - {n}) + {n}", n * (x + n) / (x - n) + n)],
        [(f"-{n} * ({X} - {n}) / ({X} + {n})", -n * (x - n) / (x + n)),
         (f"-{n} * ({X} - {n}) / ({X} + {n}) - {n}", -n * (x - n) / (x + n) - n),
         (f"-{n} * ({X} - {n}) / ({X} + {n}) + {n}", -n * (x - n) / (x + n) + n)],
    ]


def proof_for(case):
    acc = ["hs.1", "hs.2.1", "hs.2.2"]
    for i, (expr, v) in enumerate(case):
        if v < 0:
            return f"  · exact fun hs => nsq_neg (by norm_num) {acc[i]}"
    for i, (expr, v) in enumerate(case):
        if not issq_nat(v.numerator):
            k = isqrt(v.numerator)
            return (f"  · intro hs; apply nsq_rat {lit(v)} {v.numerator} (by norm_num) "
                    f"(nsq_nat {v.numerator} {k} (by norm_num) (by norm_num))\n"
                    f"    have e : ({expr}) = {lit(v)} := by norm_num\n"
                    f"    rw [← e]; exact {acc[i]}")
    raise SystemExit(f"no certificate for case {case}")


def nd_block(name, ptname, x, unfold):
    lines = [f"theorem {name} (M : E.Point) (hM : (2 : ℤ) • M = 0) (Z : E.Point) : {ptname} + M ≠ (2 : ℤ) • Z := by"]
    lines += unfold
    lines.append("  refine not_double_tors (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ M hM Z")
    for case in comps(x):
        lines.append(proof_for(case))
    return "\n".join(lines)


body = src.split("/-! ## E34 -/")[1]
tail_start = body.index("/-- **E34: (−16,120) and (−2,48) are independent")
curve = body[:body.index("/-- the three 2-torsion points are not doubles -/")]
curve = curve.replace("Wn 34", f"Wn {n}").replace("34 ^ 2", f"{n} ^ 2")
curve = curve.replace("theorem hP : E.Nonsingular (-16) 120", f"theorem hP : E.Nonsingular {lit(P[0])} {lit(P[1])}")
curve = curve.replace("theorem hQ : E.Nonsingular (-2) 48", f"theorem hQ : E.Nonsingular {lit(Q[0])} {lit(Q[1])}")
curve = curve.replace("theorem h1 : E.Nonsingular 34 0", f"theorem h1 : E.Nonsingular {n} 0")
curve = curve.replace("theorem h2 : E.Nonsingular (-34) 0", f"theorem h2 : E.Nonsingular (-{n}) 0")
curve = curve.replace("Point.some (-16) 120 hP", f"Point.some {lit(P[0])} {lit(P[1])} hP")
curve = curve.replace("Point.some (-2) 48 hQ", f"Point.some {lit(Q[0])} {lit(Q[1])} hQ")
curve = curve.replace("(2178 / 49 : ℚ)", lit(xS)).replace("= 2178 / 49", f"= {lit(xS)}")
curve = curve.replace("(by norm_num : (-16 : ℚ) ≠ -2)", f"(by norm_num : {lit(P[0])} ≠ {lit(Q[0])})")
curve = curve.replace("E.addX (-16) (-2) (E.slope (-16) (-2) 120 48)",
                      f"E.addX {lit(P[0])} {lit(Q[0])} (E.slope {lit(P[0])} {lit(Q[0])} {lit(P[1])} {lit(Q[1])})")

tnd = body[body.index("/-- the three 2-torsion points are not doubles -/"):body.index("theorem P_nd")]
tnd = tnd.replace("x = 34 ∨ x = -34", f"x = {n} ∨ x = -{n}").replace("34 ^ 2", f"{n} ^ 2")
tnd = tnd.replace("(x - 34)", f"(x - {n})").replace("(x + 34)", f"(x + {n})").replace("x ≠ 34", f"x ≠ {n}")
tnd = tnd.replace("x ≠ -34", f"x ≠ -{n}").replace("34 * (", f"{n} * (").replace("-34 * (", f"-{n} * (")
tnd = tnd.replace(" - 34)", f" - {n})").replace(" + 34)", f" + {n})")
tnd = tnd.replace("nsq_rat 34 34 (by norm_num) (nsq_nat 34 5 (by norm_num) (by norm_num))",
                  f"nsq_rat {n} {n} (by norm_num) (nsq_nat {n} {isqrt(n)} (by norm_num) (by norm_num))")

blocks = [nd_block("P_nd", "P", P[0], ["  unfold P"]), nd_block("Q_nd", "Q", Q[0], ["  unfold Q"]),
          nd_block("S_nd", "P + Q", xS, ["  obtain ⟨yS, hS', e⟩ := hS", "  rw [e]"])]
rest = body[tail_start:].split("#print axioms")[0]
text = head + f"/-! ## E{n} (generated by gen_rank2.py) -/\n" + curve + tnd + "\n\n".join(blocks) + "\n\n" + rest
text += "#print axioms R2.indep_aux\n#print axioms R2.rank_ge_two\n"
text = text.replace("namespace R2", f"namespace R2n{n}").replace("end R2", f"end R2n{n}")
text = text.replace("#print axioms R2.", f"#print axioms R2n{n}.")
open(out, "w", encoding="utf-8").write(text)
print("wrote", out, "xS =", xS)
