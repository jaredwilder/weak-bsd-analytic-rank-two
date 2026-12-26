"""mk_spec53.py - LC53a spec (cowboy ride, volley 10): D * (a_p - (p+1)) * L(E,1) IS A PERIOD OF THE CURVE.

Base LC52a. With the SAME lattice L and the SAME integer D as the modular parametrization (volleys 7-9):
  LC_L1_in_lattice     for every elliptic curve over Q and every prime p = 1 mod N,
                           D * (a_p - (p + 1)) * L(E,1)   lies in the curve's period lattice.
The auxiliary denominator of the L-value is the constant of the parametrization (Manin's identity + period_link +
the two-sided lattice comparison).
usage: python -u LC/mk_spec53.py [--force]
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
G2 = "((-2 * ED.b₄ + ED.b₂ ^ 2 / 12 : ℚ) : ℂ)"
G3 = "((-ED.b₆ + ED.b₂ * ED.b₄ / 6 - ED.b₂ ^ 3 / 216 : ℚ) : ℂ)"
AP = "(((ED.LFunction p : ℤ) : ℂ) - ((p : ℂ) + 1))"

THM = (
    "/-- LC53 (615217b5): D * (a_p - (p + 1)) * L(E,1) IS A PERIOD OF THE CURVE, for every elliptic curve over ℚ and\n"
    "every prime p = 1 mod N, with L the curve's period lattice and D the integer of the modular parametrization. -/\n"
    "theorem LC_L1_in_lattice (ED : WeierstrassCurve ℚ) [ED.IsElliptic] (LD : ℂ → ℂ)\n"
    "    (hLD : OAI.NumberTheory.EllipticRank.IsLFunction ED LD) :\n"
    "    ∃ (f : " + M + "Newform) (L : PeriodPair) (D : ℤ), (∀ n, f.a n = (ED.LFunction n : ℂ)) ∧ f.eps = 1 ∧\n"
    "      L.g₂ = " + G2 + " ∧\n"
    "      L.g₃ = " + G3 + " ∧ D ≠ 0 ∧\n"
    "      (∀ γ ∈ CongruenceSubgroup.Gamma0 f.level, (D : ℂ) * " + SYM + " γ f ∈ L.lattice) ∧\n"
    "      ∀ p : ℕ, p.Prime → (p : ZMod f.level) = 1 →\n"
    "        (D : ℂ) * " + AP + " * LD 1 ∈ L.lattice := by\n"
    "  obtain ⟨f, hf1, hfa⟩ := OAI.NumberTheory.Transcendence.Modularity.EC.ModularityTheorem.assembled ED\n"
    "  obtain ⟨L, D, hg2, hg3, hD, hall⟩ := LC_modular_lattice_commensurable ED f hfa hf1\n"
    "  have hL1 : LD 1 = " + SYM + " ModularGroup.S f :=\n"
    "    FullBSDQ.Formalizer.PeriodLink.period_link ED f hfa LD hLD\n"
    "  refine ⟨f, L, D, hfa, hf1, hg2, hg3, hD, hall, fun p hp hc => ?_⟩\n"
    "  haveI : NeZero f.level := ⟨by have := " + M + "Newform.level_ge_five f; omega⟩\n"
    "  obtain ⟨δM, hδM, hrelM⟩ := " + M + "Transport.manin (N := f.level) hp hc ModularGroup.S\n"
    "  have hMD := hrelM f dvd_rfl\n"
    "  have e : (D : ℂ) * " + AP + " * LD 1 = ∑ i, (D : ℂ) * " + SYM + " (δM i) f := by\n"
    "    rw [hL1, ← Finset.mul_sum, ← hMD, hfa]\n"
    "    ring\n"
    "  rw [e]\n"
    "  exact Submodule.sum_mem _ (fun i _ => hall (δM i) (CongruenceSubgroup.Gamma1_in_Gamma0 _ (hδM i)))\n\n"
    "#print axioms LC_L1_in_lattice\n\n")


def main() -> int:
    spec = {"tag": "LC53a (cowboy ride volley 10; fire with: bash LC/lc_fire.sh --priv LC53a_fullBSD_Q.lean): "
                   "D * (a_p - (p+1)) * L(E,1) lies in the curve's period lattice, D the integer of the modular "
                   "parametrization.",
            "edits": [{"old": A4, "new": THM + A4}]}
    out = os.path.join(HERE, "spec_LC53a.json")
    if os.path.exists(out) and "--force" not in sys.argv:
        raise SystemExit("REFUSED: %s exists (pass --force)" % out)
    json.dump(spec, io.open(out, "w", encoding="utf-8", newline="\n"), ensure_ascii=False, indent=1)
    print("WROTE", os.path.basename(out))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
