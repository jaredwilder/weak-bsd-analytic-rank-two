"""mk_spec51.py - LC51a spec (cowboy ride, volley 8): THE MODULAR PARAMETRIZATION.

Base LC50a. From the two-sided lattice comparison: with F the Eichler integral of the curve's newform and L the
curve's period lattice (g2, g3 rational, the curve's own), ONE integer D != 0 has
    D * F(gamma z) - D * F(z)  in  L           for every gamma in Gamma0(N), every z in the upper half-plane,
so   X(z) = wp_L(D F(z))  and  Y(z) = wp_L'(D F(z))   are Gamma0(N)-INVARIANT functions on the upper half-plane with
    Y^2 = 4 X^3 - g2 X - g3     (g2, g3 the curve's rational invariants)
wherever D F(z) is not a lattice point. The curve is parametrized by modular functions.
usage: python -u LC/mk_spec51.py [--force]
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
F = M + "ePrimitive (f : UpperHalfPlane → ℂ)"
DF = "((D : ℂ) * " + F + " z)"
DFG = "((D : ℂ) * " + F + " (γ • z))"
G0 = "∀ γ ∈ CongruenceSubgroup.Gamma0 f.level, ∀ z : UpperHalfPlane,"

THM = (
    "/-- LC51 (615217b5): THE MODULAR PARAMETRIZATION, for every elliptic curve over ℚ. With F the Eichler integral\n"
    "of the curve's newform and L a period pair with the curve's rational g₂, g₃: ONE integer D ≠ 0 makes D * F\n"
    "change by lattice points under Γ0(N), so X = ℘(D F) and Y = ℘'(D F) are Γ0(N)-invariant and satisfy\n"
    "Y² = 4 X³ - g₂ X - g₃. -/\n"
    "theorem LC_modular_parametrization (C : WeierstrassCurve ℚ) [C.IsElliptic] (f : " + M + "Newform)\n"
    "    (hfa : ∀ n, f.a n = (C.LFunction n : ℂ)) (hf1 : f.eps = 1) :\n"
    "    ∃ (L : PeriodPair) (D : ℤ), L.g₂ = " + G2 + " ∧\n"
    "      L.g₃ = " + G3 + " ∧ D ≠ 0 ∧\n"
    "      (" + G0 + "\n        " + DFG + " - " + DF + " ∈ L.lattice) ∧\n"
    "      (" + G0 + "\n        L.weierstrassP " + DFG + " = L.weierstrassP " + DF + ") ∧\n"
    "      (" + G0 + "\n        L.derivWeierstrassP " + DFG + " = L.derivWeierstrassP " + DF + ") ∧\n"
    "      (∀ z : UpperHalfPlane, " + DF + " ∉ L.lattice →\n"
    "        L.derivWeierstrassP " + DF + " ^ 2 =\n"
    "          4 * L.weierstrassP " + DF + " ^ 3 - " + G2 + " * L.weierstrassP " + DF + " -\n"
    "            " + G3 + ") := by\n"
    "  obtain ⟨L, D, hg2, hg3, hD, hall⟩ := LC_modular_lattice_commensurable C f hfa hf1\n"
    "  have hgl : " + M + "Global (2 : ℤ) (f : UpperHalfPlane → ℂ) := " + M + "Newform.global f\n"
    "  have hinv := FullBSDQ.S5Period.inv_gamma0' f hf1\n"
    "  have key : " + G0 + "\n"
    "      " + DFG + " = " + DF + " + (D : ℂ) * " + M + "symbol γ f := fun γ hγ z => by\n"
    "    rw [hgl.period hinv hγ z, mul_add]\n"
    "  refine ⟨L, D, hg2, hg3, hD, ?_, ?_, ?_, ?_⟩\n"
    "  · intro γ hγ z\n"
    "    rw [key γ hγ z, add_sub_cancel_left]\n"
    "    exact hall γ hγ\n"
    "  · intro γ hγ z\n"
    "    rw [key γ hγ z]\n"
    "    exact L.weierstrassP_add_coe _ ⟨_, hall γ hγ⟩\n"
    "  · intro γ hγ z\n"
    "    rw [key γ hγ z]\n"
    "    exact L.derivWeierstrassP_add_coe _ ⟨_, hall γ hγ⟩\n"
    "  · intro z hz\n"
    "    have h := L.derivWeierstrassP_sq _ hz\n"
    "    rw [hg2, hg3] at h\n"
    "    linear_combination h\n\n"
    "#print axioms LC_modular_parametrization\n\n")


def main() -> int:
    spec = {"tag": "LC51a (cowboy ride volley 8; fire with: bash LC/lc_fire.sh --priv LC51a_fullBSD_Q.lean): the "
                   "modular parametrization - wp(D F) and wp'(D F) are Gamma0(N)-invariant and satisfy the curve's "
                   "Weierstrass equation.",
            "edits": [{"old": A4, "new": THM + A4}]}
    out = os.path.join(HERE, "spec_LC51a.json")
    if os.path.exists(out) and "--force" not in sys.argv:
        raise SystemExit("REFUSED: %s exists (pass --force)" % out)
    json.dump(spec, io.open(out, "w", encoding="utf-8", newline="\n"), ensure_ascii=False, indent=1)
    print("WROTE", os.path.basename(out))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
