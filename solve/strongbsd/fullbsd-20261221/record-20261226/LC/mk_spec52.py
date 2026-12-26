"""mk_spec52.py - LC52a spec (cowboy ride, volley 9): THE PULL-BACK OF dx/y IS D * 2 pi i f(z) dz.

Base LC51a. For the parametrization X = wp_L(D F), Y = wp_L'(D F) of volley 8:
  LC_wp_eichler_hasDerivAt             chain rule: X'(z) = Y(z) * D * 2 pi i f(z) wherever D F(z) is off the lattice
  LC_modular_parametrization_differential
                                       the same in existence form with the curve's lattice and the integer D of the
                                       lattice comparison: the invariant differential dX / Y of the curve pulls back
                                       to D * (2 pi i f(z) dz). The constant of this parametrization is the integer D.
usage: python -u LC/mk_spec52.py [--force]
"""
import io
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
A4 = ("set_option maxHeartbeats 1600000 in\n"
      "-- FROZEN (/solve 615217b5, 12-24): the whole problem, statement never changed")
M = "OAI.NumberTheory.Transcendence.MixedTate.Modular."
G2 = "((-2 * C.b₄ + C.b₂ ^ 2 / 12 : ℚ) : ℂ)"
G3 = "((-C.b₆ + C.b₂ * C.b₄ / 6 - C.b₂ ^ 3 / 216 : ℚ) : ℂ)"
FF = "(f : UpperHalfPlane → ℂ)"
F = M + "ePrimitive " + FF
TAU = "(2 * (Real.pi : ℂ) * Complex.I * f z)"

THM = (
    "/-- LC52 (615217b5): chain rule for the parametrization. Wherever D * F(z) is not a lattice point,\n"
    "the derivative of z ↦ ℘(D F(z)) is ℘'(D F(z)) * D * 2πi f(z). -/\n"
    "theorem LC_wp_eichler_hasDerivAt (f : " + M + "Newform) (L : PeriodPair) (D : ℂ) (z : UpperHalfPlane)\n"
    "    (hz : D * " + F + " z ∉ L.lattice) :\n"
    "    HasDerivAt (fun w : ℂ => L.weierstrassP (D * " + F + " (UpperHalfPlane.ofComplex w)))\n"
    "      (L.derivWeierstrassP (D * " + F + " z) * (D * " + TAU + ")) (z : ℂ) := by\n"
    "  have hF : HasDerivAt (" + F + " ∘ UpperHalfPlane.ofComplex) " + TAU + " (z : ℂ) :=\n"
    "    (" + M + "Newform.global f).primitive.deriv z\n"
    "  have hDF : HasDerivAt (fun w : ℂ => D * (" + F + " ∘ UpperHalfPlane.ofComplex) w)\n"
    "      (D * " + TAU + ") (z : ℂ) := hF.const_mul D\n"
    "  have hw : HasDerivAt L.weierstrassP (L.derivWeierstrassP (D * " + F + " z))\n"
    "      (D * " + F + " z) := by\n"
    "    have h := (L.analyticOnNhd_weierstrassP _ hz).differentiableAt.hasDerivAt\n"
    "    rwa [L.deriv_weierstrassP] at h\n"
    "  have hy : D * " + F + " z =\n"
    "      (fun w : ℂ => D * (" + F + " ∘ UpperHalfPlane.ofComplex) w) (z : ℂ) := by\n"
    "    simp [Function.comp]\n"
    "  first\n"
    "    | exact HasDerivAt.comp_of_eq (z : ℂ) hw hDF hy\n"
    "    | exact hw.comp_of_eq hDF hy\n\n"
    "/-- LC52 (615217b5): THE PULL-BACK OF dx/y, for every elliptic curve over ℚ. With L the curve's period lattice\n"
    "and D the integer of the lattice comparison: D * F changes by lattice points under Γ0(N), and wherever D F(z) is\n"
    "off the lattice, d/dz ℘(D F(z)) = ℘'(D F(z)) * D * 2πi f(z). So dX / Y = D * 2πi f(z) dz. -/\n"
    "theorem LC_modular_parametrization_differential (C : WeierstrassCurve ℚ) [C.IsElliptic]\n"
    "    (f : " + M + "Newform) (hfa : ∀ n, f.a n = (C.LFunction n : ℂ)) (hf1 : f.eps = 1) :\n"
    "    ∃ (L : PeriodPair) (D : ℤ), L.g₂ = " + G2 + " ∧\n"
    "      L.g₃ = " + G3 + " ∧ D ≠ 0 ∧\n"
    "      (∀ γ ∈ CongruenceSubgroup.Gamma0 f.level, (D : ℂ) * " + M + "symbol γ f ∈ L.lattice) ∧\n"
    "      ∀ z : UpperHalfPlane, (D : ℂ) * " + F + " z ∉ L.lattice →\n"
    "        HasDerivAt (fun w : ℂ => L.weierstrassP ((D : ℂ) * " + F + " (UpperHalfPlane.ofComplex w)))\n"
    "          (L.derivWeierstrassP ((D : ℂ) * " + F + " z) * ((D : ℂ) * " + TAU + ")) (z : ℂ) := by\n"
    "  obtain ⟨L, D, hg2, hg3, hD, hall⟩ := LC_modular_lattice_commensurable C f hfa hf1\n"
    "  exact ⟨L, D, hg2, hg3, hD, hall, fun z hz => LC_wp_eichler_hasDerivAt f L (D : ℂ) z hz⟩\n\n"
    "#print axioms LC_modular_parametrization_differential\n\n")


def main() -> int:
    spec = {"tag": "LC52a (cowboy ride volley 9; fire with: bash LC/lc_fire.sh --priv LC52a_fullBSD_Q.lean): the "
                   "invariant differential of the curve pulls back to D * 2 pi i f(z) dz under the parametrization.",
            "edits": [{"old": A4, "new": THM + A4}]}
    out = os.path.join(HERE, "spec_LC52a.json")
    if os.path.exists(out) and "--force" not in sys.argv:
        raise SystemExit("REFUSED: %s exists (pass --force)" % out)
    json.dump(spec, io.open(out, "w", encoding="utf-8", newline="\n"), ensure_ascii=False, indent=1)
    print("WROTE", os.path.basename(out))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
