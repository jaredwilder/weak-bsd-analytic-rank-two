"""mk_spec35.py - LC35a..e specs (step 29): five kernel runs, a ladder of forms of the ONE goal left.

LC34a left one goal: the leading-term formula. Here the formula theorem also takes what both callers hold
(torsion order positive, period positive, regulator positive, the arithmetic number positive), and each file PROVES
the formula from a sharper statement:
  LC35a  ratio form            Re L^(r)(1) / (r! * (period * regulator)) = q
  LC35b  no division at all    Re L^(r)(1) * torsion^2 = Sha * Tamagawa * period * regulator * r!
  LC35c  a whole number        Re L^(r)(1) * torsion^2 / (r! * (period * regulator)) = Sha * Tamagawa
  LC35d  integrality + count   that left side is some natural number k, and k = Sha * Tamagawa
  LC35e  Sha read off L        Sha = Re L^(r)(1) * torsion^2 / (r! * (period * regulator) * Tamagawa)
usage: python -u LC/mk_spec35.py [--force]
"""
import io
import json
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import mk_spec33 as z  # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))
FR = z.FR
Q = z.j.QEXPR
X = "Complex.re (iteratedDeriv (" + FR + ") L (1 : ℂ))"
FACT = "(↑(Nat.factorial (" + FR + ")) : ℝ)"
SHA = "(Nat.card ↥(Affine.tateShafarevich E) : ℝ)"
TAM = "(Projective.tamagawaProduct (toProjective E) : ℝ)"
TAMQ = "(Projective.tamagawaProduct (toProjective E) : ℚ)"
T = "(Nat.card ↥(AddCommGroup.torsion (Affine.Point E)) : ℝ)"
D = "(" + FACT + " * (period E * Affine.Point.regulator E))"

BINDERS = (z.BINDERS + "\n"
           "    (htors : (0 : ℕ) < Nat.card ↥(AddCommGroup.torsion (Affine.Point E)))\n"
           "    (hper : (0 : ℝ) < period E) (hreg : (0 : ℝ) < Affine.Point.regulator E)\n"
           "    (hqpos : (0 : ℚ) < " + Q + ")")
PRE = ("  have hne : " + FACT + " ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)\n"
       "  have hT2 : " + T + " ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr htors.ne')\n"
       "  have hD : " + D + " ≠ 0 := mul_ne_zero hne (mul_ne_zero hper.ne' hreg.ne')\n"
       "  rw [div_eq_iff hne]\n")
BODY = {
    "a": ("  suffices h : " + X + " / " + D + " = ((" + Q + " : ℚ) : ℝ) by\n"
          "    rw [(div_eq_iff hD).mp h]\n    ring\n"
          "  refine ?LC_real_derivative_over_factorial_times_period_times_regulator_is_the_arithmetic_number\n"),
    "b": ("  suffices h : " + X + " * " + T + " ^ 2 = " + SHA + " * " + TAM + " * period E * Affine.Point.regulator E * " + FACT + " by\n"
          "    have h2 : " + X + " = " + SHA + " * " + TAM + " * period E * Affine.Point.regulator E * " + FACT + " / " + T + " ^ 2 := (eq_div_iff hT2).mpr h\n"
          "    rw [h2]\n    push_cast\n    ring\n"
          "  refine ?LC_real_derivative_times_torsion_squared_is_sha_times_tamagawa_times_period_times_regulator_times_factorial\n"),
    "c": ("  suffices h : " + X + " * " + T + " ^ 2 / " + D + " = " + SHA + " * " + TAM + " by\n"
          "    have h1 := (div_eq_iff hD).mp h\n"
          "    have h2 : " + X + " = " + SHA + " * " + TAM + " * " + D + " / " + T + " ^ 2 := (eq_div_iff hT2).mpr h1\n"
          "    rw [h2]\n    push_cast\n    ring\n"
          "  refine ?LC_normalized_real_derivative_times_torsion_squared_is_sha_times_tamagawa\n"),
    "d": ("  suffices h : " + X + " * " + T + " ^ 2 / " + D + " = " + SHA + " * " + TAM + " by\n"
          "    have h1 := (div_eq_iff hD).mp h\n"
          "    have h2 : " + X + " = " + SHA + " * " + TAM + " * " + D + " / " + T + " ^ 2 := (eq_div_iff hT2).mpr h1\n"
          "    rw [h2]\n    push_cast\n    ring\n"
          "  have hK : ∃ k : ℕ, " + X + " * " + T + " ^ 2 / " + D + " = (k : ℝ) ∧ (k : ℝ) = " + SHA + " * " + TAM + " := "
          "?LC_normalized_real_derivative_times_torsion_squared_is_a_natural_number_and_that_number_is_sha_times_tamagawa\n"
          "  obtain ⟨k, hk, hk2⟩ := hK\n"
          "  exact hk.trans hk2\n"),
    "e": ("  have hTamQ : " + TAMQ + " ≠ 0 := by\n"
          "    intro hz\n    rw [hz, mul_zero, zero_div] at hqpos\n    exact lt_irrefl _ hqpos\n"
          "  have hTam : " + TAM + " ≠ 0 := by exact_mod_cast hTamQ\n"
          "  have hD2 : " + D + " * " + TAM + " ≠ 0 := mul_ne_zero hD hTam\n"
          "  suffices h : " + SHA + " = " + X + " * " + T + " ^ 2 / (" + D + " * " + TAM + ") by\n"
          "    have h1 := (eq_div_iff hD2).mp h\n"
          "    have h2 : " + X + " = " + SHA + " * (" + D + " * " + TAM + ") / " + T + " ^ 2 := (eq_div_iff hT2).mpr h1.symm\n"
          "    rw [h2]\n    push_cast\n    ring\n"
          "  refine ?LC_the_order_of_sha_is_the_normalized_real_derivative_times_torsion_squared_over_tamagawa\n"),
}
WORDS = {
    "a": "the one goal in ratio form: Re L^(r)(1) / (r! * period * regulator) = q",
    "b": "the one goal with no division: Re L^(r)(1) * torsion^2 = Sha * Tamagawa * period * regulator * r!",
    "c": "the one goal as a whole number: Re L^(r)(1) * torsion^2 / (r! * period * regulator) = Sha * Tamagawa",
    "d": "the one goal as integrality plus count: the normalized value is a natural number k, and k = Sha * Tamagawa",
    "e": "the one goal as the order of Sha read off the L-function",
}


def main() -> int:
    args = " htors hper hreg "
    for s in "abcde":
        thm = z.DOC + "theorem LC_leading_term_formula " + BINDERS + " :\n" + z.STMT + PRE + BODY[s] + "\n"
        call = "LC_leading_term_formula E L hLf" + args + "hR"
        edits = [{"from": z.PPART_FROM_ALL, "to": z.PPART_TO, "keep_to": True,
                  "new": "    have hLCq : (0 : ℚ) < q := hRq ▸ hR\n"
                         "    exact LC_leading_term_formula E L hLf" + args + "hLCq\n\n"},
                 {"old": z.j.S1_OLD, "new": z.s1(call)}, {"old": z.j.S2_OLD, "new": z.s2(call)},
                 {"old": z.ANCHOR_THM, "new": thm + z.ANCHOR_THM}]
        tag = "LC35%s (step 29; fire with: bash LC/lc_fire.sh --priv LC35%s_fullBSD_Q.lean): %s." % (s, s, WORDS[s])
        out = os.path.join(HERE, "spec_LC35%s.json" % s)
        if os.path.exists(out) and "--force" not in sys.argv:
            raise SystemExit("REFUSED: %s exists (pass --force)" % out)
        json.dump({"tag": tag, "edits": edits}, io.open(out, "w", encoding="utf-8", newline="\n"),
                  ensure_ascii=False, indent=1)
        print("WROTE", os.path.basename(out), len(edits), "edits")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
