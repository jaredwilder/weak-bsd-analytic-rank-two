"""mk_spec61.py - LC61a spec (cowboy ride, volley 18): THE OPEN GOAL WITH NO L-FUNCTION IN IT.

Base LC60a. Adds, in namespace FullBSDQ.LCRoot:
  LC_L_leading_integral_re    Re L^(r)(E,1) = (2 pi / sqrt N) * Re integral over x > 0 of (log x)^r f(i x/sqrt N),
                              r = rank, every elliptic curve over Q
  LC_sha_formula_iff_modular  for any real numbers q, Omega, R:
                                  Re L^(r)(E,1) / r! = q * Omega * R
                                  <=>  (2 pi / sqrt N) * Re(integral) / r! = q * Omega * R
                              With q = Sha * Tamagawa / torsion^2, Omega = period, R = regulator the left side is the
                              statement of the one open theorem (LC_leading_term_formula); the right side has no
                              L-function in it.
usage: python -u LC/mk_spec61.py [--force]
"""
import io
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
A4 = ("set_option maxHeartbeats 1600000 in\n"
      "-- FROZEN (/solve 615217b5, 12-24): the whole problem, statement never changed")
RK = "Module.finrank ℤ E.Point"
INT = "(∫ x in Set.Ioi (0 : ℝ), (Real.log x : ℂ) ^ (" + RK + ") * f (Cadence.ray (√N) x))"
BIND = ("(E : Affine ℚ) [E.IsElliptic] (LD : ℂ → ℂ)\n"
        "    (hLD : OAI.NumberTheory.EllipticRank.IsLFunction E LD)")
HEAD = "∃ (N : ℕ) (f : Newform), 0 < N ∧ (∀ n, f.a n = (E.LFunction n : ℂ)) ∧ f.eps = 1 ∧\n"

THM = (
    "namespace FullBSDQ.LCRoot\n\n"
    "open CongruenceSubgroup UpperHalfPlane MeasureTheory Filter Topology\n"
    "open OAI.NumberTheory.RankCircuits.XL.Classic\n"
    "open OAI.NumberTheory.Transcendence.MixedTate.Modular\n\n"
    "/-- LC61 (615217b5): Re L^(r)(E,1) = (2π/√N) * Re ∫_{x>0} (log x)^r f(i x/√N) dx, r = rank. -/\n"
    "theorem LC_L_leading_integral_re " + BIND + " :\n"
    "    " + HEAD +
    "      (iteratedDeriv (" + RK + ") LD 1).re = 2 * Real.pi / Real.sqrt N * " + INT + ".re := by\n"
    "  obtain ⟨N, f, hN, hfa, hf1, h⟩ := LC_L_leading_integral E LD hLD\n"
    "  refine ⟨N, f, hN, hfa, hf1, ?_⟩\n"
    "  have hs : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)\n"
    "  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity\n"
    "  have h1 : (N : ℂ) ^ ((1 : ℂ) / 2) = ((Real.sqrt (N : ℝ) : ℝ) : ℂ) := by\n"
    "    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (Nat.cast_nonneg N)]\n"
    "    first\n"
    "      | (push_cast; rfl)\n"
    "      | (push_cast; done)\n"
    "      | norm_num\n"
    "  have h2 : (2 * (Real.pi : ℂ)) ^ (-(1 : ℂ)) = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) := by\n"
    "    rw [Complex.cpow_neg_one]\n"
    "    first\n"
    "      | (push_cast; done)\n"
    "      | (push_cast; ring)\n"
    "      | simp\n"
    "  rw [h1, h2] at h\n"
    "  have h3 : (((Real.sqrt (N : ℝ) * (2 * Real.pi)⁻¹ : ℝ)) : ℂ) * iteratedDeriv (" + RK + ") LD 1 =\n"
    "      " + INT + " := by\n"
    "    rw [← h]\n"
    "    first\n"
    "      | (push_cast; done)\n"
    "      | (push_cast; ring)\n"
    "  have h4 := congrArg Complex.re h3\n"
    "  rw [Complex.re_ofReal_mul] at h4\n"
    "  rw [← h4]\n"
    "  first\n"
    "    | (field_simp; done)\n"
    "    | (field_simp; ring)\n\n"
    "/-- LC61 (615217b5): THE OPEN GOAL WITH NO L-FUNCTION IN IT. For any reals q, Ω, R the leading-term statement\n"
    "Re L^(r)(E,1) / r! = q * Ω * R is equivalent to the same statement with Re L^(r)(E,1) replaced by\n"
    "(2π/√N) * Re ∫_{x>0} (log x)^r f(i x/√N) dx. -/\n"
    "theorem LC_sha_formula_iff_modular " + BIND + " :\n"
    "    " + HEAD +
    "      ∀ q Ω R : ℝ,\n"
    "        ((iteratedDeriv (" + RK + ") LD 1).re / ((" + RK + ").factorial : ℝ) = q * Ω * R ↔\n"
    "          2 * Real.pi / Real.sqrt N * " + INT + ".re /\n"
    "            ((" + RK + ").factorial : ℝ) = q * Ω * R) := by\n"
    "  obtain ⟨N, f, hN, hfa, hf1, h⟩ := LC_L_leading_integral_re E LD hLD\n"
    "  exact ⟨N, f, hN, hfa, hf1, fun q Ω R => by rw [h]⟩\n\n"
    "#print axioms LC_sha_formula_iff_modular\n\n"
    "end FullBSDQ.LCRoot\n\n")


def main() -> int:
    spec = {"tag": "LC61a (cowboy ride volley 18; fire with: bash LC/lc_fire.sh --priv LC61a_fullBSD_Q.lean): "
                   "Re L^(r)(E,1) = (2 pi/sqrt N) * Re integral of (log x)^r f(i x/sqrt N); the leading-term "
                   "statement restated with no L-function.",
            "edits": [{"old": A4, "new": THM + A4}]}
    out = os.path.join(HERE, "spec_LC61a.json")
    if os.path.exists(out) and "--force" not in sys.argv:
        raise SystemExit("REFUSED: %s exists (pass --force)" % out)
    json.dump(spec, io.open(out, "w", encoding="utf-8", newline="\n"), ensure_ascii=False, indent=1)
    print("WROTE", os.path.basename(out))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
