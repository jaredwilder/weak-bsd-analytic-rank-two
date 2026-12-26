"""mk_spec48c.py - LC48c spec: LC48b repaired.

Kernel on LC48b_fullBSD_Q.lean:7437:4: "Function expected at LCmazurTate m f but this term has type
MonoidAlgebra ℂ (ZMod m)ˣ". In this Mathlib a group-algebra element is a structure; its coefficient at `a` is
`x.coeff a` (MonoidAlgebra.coeff, coeff_sum, coeff_single).      usage: python -u LC/mk_spec48c.py [--force]
"""
import io
import json
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import mk_spec48 as m  # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))
MT = (
    "/-- LC48 (615217b5): the coefficient of the Mazur-Tate element at `a` is the cusp symbol at a/m. -/\n"
    "theorem LCmazurTate_coeff (m : ℕ) [NeZero m] (f : UpperHalfPlane → ℂ) (a : (ZMod m)ˣ) :\n"
    "    (LCmazurTate m f).coeff a = LCcuspSym " + m.QA + " f := by\n"
    "  classical\n"
    "  unfold LCmazurTate\n"
    "  rw [MonoidAlgebra.coeff_sum, Finsupp.finset_sum_apply]\n"
    "  simp [MonoidAlgebra.coeff_single, Finsupp.single_apply]\n\n"
    "/-- LC48 (615217b5): THE MAZUR-TATE ELEMENTS ARE INTEGRAL, for every elliptic curve over ℚ: for every level m,\n"
    "every coefficient and every prime p = 1 mod N, (a_p - (p + 1)) * Re(coefficient) is an integer multiple of ω. -/\n"
    "theorem LC_mazurTate_integral (ED : WeierstrassCurve ℚ) [ED.IsElliptic] :\n"
    "    ∃ (f : " + m.M + "Newform) (ω : ℝ) (c : ℚ), (∀ n, f.a n = (ED.LFunction n : ℂ)) ∧ f.eps = 1 ∧ 0 ≤ ω ∧\n"
    "      ω = (c : ℝ) * ED.period ∧\n"
    "      ∀ (m : ℕ) [NeZero m] (a : (ZMod m)ˣ) (p : ℕ), p.Prime → (p : ZMod f.level) = 1 →\n"
    "        ∃ n : ℤ, " + m.AP + " * ((LCmazurTate m f).coeff a).re = (n : ℝ) * ω := by\n"
    "  obtain ⟨f, ω, c, hfa, hf1, hω, hc, hall⟩ := LC_cuspSym_integral ED\n"
    "  refine ⟨f, ω, c, hfa, hf1, hω, hc, fun m _ a p hp hcp => ?_⟩\n"
    "  rw [LCmazurTate_coeff]\n"
    "  exact hall _ p hp hcp\n\n"
    "#print axioms LC_mazurTate_integral\n\n")


def main() -> int:
    cusp = io.open(os.path.join(HERE, "LCCusp1.lean"), encoding="utf-8").read()
    cusp = "".join(l for l in cusp.splitlines(True) if not l.startswith("import ") and not l.startswith("#print"))
    spec = {"tag": "LC48c (cowboy ride volley 4, repair of LC48b; fire with: bash LC/lc_fire.sh --priv "
                   "LC48c_fullBSD_Q.lean): the coefficients of every Mazur-Tate element are cusp symbols, and "
                   "(a_p - (p+1)) * Re(coefficient) is an integer multiple of the modular real period.",
            "edits": [{"old": m.A0, "new": cusp.strip("\n") + "\n\n" + m.A0}, {"old": m.A3, "new": m.ALLSYM + m.A3},
                      {"old": m.A4, "new": m.CUSPINT + MT + m.A4}]}
    out = os.path.join(HERE, "spec_LC48c.json")
    if os.path.exists(out) and "--force" not in sys.argv:
        raise SystemExit("REFUSED: %s exists (pass --force)" % out)
    json.dump(spec, io.open(out, "w", encoding="utf-8", newline="\n"), ensure_ascii=False, indent=1)
    print("WROTE", os.path.basename(out))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
