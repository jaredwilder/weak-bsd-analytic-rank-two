"""mk_spec55.py - LC55a spec (cowboy ride, volley 12): MANIN-DRINFELD FOR THE CURVE.

Base LC54a. With L the curve's period lattice and D the constant of the modular parametrization:
  LC_manin_drinfeld     for EVERY rational cusp q and every prime p = 1 mod N,
                            (a_p - (p + 1)) * D * cuspSym(q)   lies in the lattice.
So the image D * cuspSym(q) mod L of every cusp under the parametrization is a TORSION point of C / L, of order
dividing a_p - (p + 1) for every such p. (Every cusp symbol is a modular symbol, volley 4; Manin's Hecke identity
for every matrix of SL2(Z); the two-sided lattice comparison, volley 7.)
usage: python -u LC/mk_spec55.py [--force]
"""
import io
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
A4 = ("set_option maxHeartbeats 1600000 in\n"
      "-- FROZEN (/solve 615217b5, 12-24): the whole problem, statement never changed")
M = "OAI.NumberTheory.Transcendence.MixedTate.Modular."
SYM = M + "symbol"
G2 = "((-2 * C.b₄ + C.b₂ ^ 2 / 12 : ℚ) : ℂ)"
G3 = "((-C.b₆ + C.b₂ * C.b₄ / 6 - C.b₂ ^ 3 / 216 : ℚ) : ℂ)"
APC = "(((C.LFunction p : ℤ) : ℂ) - ((p : ℂ) + 1))"

THM = (
    "/-- LC55 (615217b5): MANIN-DRINFELD FOR THE CURVE. For every elliptic curve over ℚ with newform f, L the curve's\n"
    "period lattice and D the constant of the modular parametrization: for every rational cusp q and every prime\n"
    "p = 1 mod N, (a_p - (p + 1)) * (D * cuspSym q) is a lattice point. Every cusp maps to a torsion point of ℂ/L. -/\n"
    "theorem LC_manin_drinfeld (C : WeierstrassCurve ℚ) [C.IsElliptic] (f : " + M + "Newform)\n"
    "    (hfa : ∀ n, f.a n = (C.LFunction n : ℂ)) (hf1 : f.eps = 1) :\n"
    "    ∃ (L : PeriodPair) (D : ℤ), L.g₂ = " + G2 + " ∧\n"
    "      L.g₃ = " + G3 + " ∧ D ≠ 0 ∧\n"
    "      (∀ γ ∈ CongruenceSubgroup.Gamma0 f.level, (D : ℂ) * " + SYM + " γ f ∈ L.lattice) ∧\n"
    "      ∀ (q : ℚ) (p : ℕ), p.Prime → (p : ZMod f.level) = 1 →\n"
    "        " + APC + " * ((D : ℂ) * LCcuspSym q f) ∈ L.lattice := by\n"
    "  obtain ⟨L, D, hg2, hg3, hD, hall⟩ := LC_modular_lattice_commensurable C f hfa hf1\n"
    "  refine ⟨L, D, hg2, hg3, hD, hall, fun q p hp hc => ?_⟩\n"
    "  haveI : NeZero f.level := ⟨by have := " + M + "Newform.level_ge_five f; omega⟩\n"
    "  obtain ⟨γ, hγ⟩ := FullBSDQ.LCCusp.cuspSym_is_symbol (" + M + "Newform.global f) q\n"
    "  obtain ⟨δM, hδM, hrelM⟩ := " + M + "Transport.manin (N := f.level) hp hc γ\n"
    "  have hMD := hrelM f dvd_rfl\n"
    "  have hq : LCcuspSym q f = " + SYM + " γ f := hγ\n"
    "  have e : " + APC + " * ((D : ℂ) * LCcuspSym q f) = ∑ i, (D : ℂ) * " + SYM + " (δM i) f := by\n"
    "    rw [hq, ← Finset.mul_sum, ← hMD, hfa]\n"
    "    ring\n"
    "  rw [e]\n"
    "  exact Submodule.sum_mem _ (fun i _ => hall (δM i) (CongruenceSubgroup.Gamma1_in_Gamma0 _ (hδM i)))\n\n"
    "#print axioms LC_manin_drinfeld\n\n")


def main() -> int:
    spec = {"tag": "LC55a (cowboy ride volley 12; fire with: bash LC/lc_fire.sh --priv LC55a_fullBSD_Q.lean): "
                   "Manin-Drinfeld for the curve - every cusp maps to a torsion point of C/L of order dividing "
                   "a_p - (p+1).",
            "edits": [{"old": A4, "new": THM + A4}]}
    out = os.path.join(HERE, "spec_LC55a.json")
    if os.path.exists(out) and "--force" not in sys.argv:
        raise SystemExit("REFUSED: %s exists (pass --force)" % out)
    json.dump(spec, io.open(out, "w", encoding="utf-8", newline="\n"), ensure_ascii=False, indent=1)
    print("WROTE", os.path.basename(out))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
