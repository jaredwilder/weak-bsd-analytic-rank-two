"""mk_spec50.py - LC50a spec (cowboy ride, volley 7): THE LATTICE COMPARISON, BOTH SIGNS.

Base LC49a. Until now the proof used only the plus (real) half of the comparison between the newform's modular
symbols and the curve's period lattice. Adds:
  LCLat1 block                       rational span of a lattice (LC/LCLat1.lean, kernel-clean alone)
  LCLib.symbol_minus_rat             the library's rational comparison with the sign -1 (LC/LCLib_minus_part.lean,
                                     kernel-clean alone in LC/LCLib_minus.lean)
  LC_symbol_ratSpan                  EVERY modular symbol of the curve's newform has a nonzero integer multiple in the
                                     curve's period lattice (the lattice with the curve's g2, g3)
  LC_modular_lattice_commensurable   ONE integer D != 0 with D * symbol(gamma) in the curve's period lattice for
                                     EVERY Gamma0(N) loop gamma: D * (modular lattice) sits inside the curve's lattice
usage: python -u LC/mk_spec50.py [--force]
"""
import io
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
A1 = "namespace FullBSDQ.S5Period\nopen OAI.NumberTheory.Transcendence.MixedTate.Modular CongruenceSubgroup"
ALIB = "end FullBSDQ.LCLib"
A4 = ("set_option maxHeartbeats 1600000 in\n"
      "-- FROZEN (/solve 615217b5, 12-24): the whole problem, statement never changed")
M = "OAI.NumberTheory.Transcendence.MixedTate.Modular."
T = "OAI.NumberTheory.Transcendence."
SYM = M + "symbol"
SL = "Matrix.SpecialLinearGroup (Fin 2) ℤ"
G2 = "((-2 * C.b₄ + C.b₂ ^ 2 / 12 : ℚ) : ℂ)"
G3 = "((-C.b₆ + C.b₂ * C.b₄ / 6 - C.b₂ ^ 3 / 216 : ℚ) : ℂ)"
ECQ = "(⟨C⟩ : " + T + "Modularity.EC ℚ)"

THMS = (
    "/-- LC50 (615217b5): THE LATTICE COMPARISON, both signs. Every modular symbol of the curve's newform has a\n"
    "nonzero integer multiple in the curve's period lattice (any period pair with the curve's g₂, g₃). -/\n"
    "theorem LC_symbol_ratSpan (C : WeierstrassCurve ℚ) [C.IsElliptic] (f : " + M + "Newform)\n"
    "    (hfa : ∀ n, f.a n = (C.LFunction n : ℂ)) (hf1 : f.eps = 1) (L : PeriodPair)\n"
    "    (hg2 : L.g₂ = " + G2 + ")\n"
    "    (hg3 : L.g₃ = " + G3 + ")\n"
    "    (γ : " + SL + ") : FullBSDQ.LCLat.RatSpan L.lattice (" + SYM + " γ f) := by\n"
    "  have hconj : ∀ z : ℂ, (starRingEnd ℂ) z ∈ L.lattice ↔ z ∈ L.lattice :=\n"
    "    FullBSDQ.LC_lattice_conj_of_real L (by rw [hg2]; exact map_ratCast (starRingEnd ℂ) _)\n"
    "      (by rw [hg3]; exact map_ratCast (starRingEnd ℂ) _)\n"
    "  obtain ⟨U, hcal⟩ := " + T + "MixedTate.Twists.LC_curve_calibrated C L hg2 hg3\n"
    "  have hspan : ∀ j, FullBSDQ.LCLat.RatSpan L.lattice (U.v j) := fun j => by\n"
    "    obtain ⟨d, hd, hmem⟩ := hcal j\n"
    "    exact FullBSDQ.LCLat.ratSpan_of_rat_mul_mem d hd hmem\n"
    "  obtain ⟨j, -, R, hR⟩ := FullBSDQ.LCLib.symbol_plus_rat " + ECQ + " U f ⟨hf1, funext fun n => hfa n⟩ γ\n"
    "  obtain ⟨j', -, R', hR'⟩ := FullBSDQ.LCLib.symbol_minus_rat " + ECQ + " U f ⟨hf1, funext fun n => hfa n⟩ γ\n"
    "  exact FullBSDQ.LCLat.ratSpan_of_plus_minus hconj _ (U.v j) (U.v j') R R' (hspan j) (hspan j') hR hR'\n\n"
    "/-- LC50 (615217b5): THE MODULAR LATTICE SITS IN THE CURVE'S LATTICE UP TO ONE INTEGER. For every elliptic curve\n"
    "over ℚ and its newform there are a period pair with the curve's g₂, g₃ and ONE integer D ≠ 0 with\n"
    "D * symbol(γ) in its lattice for every Γ0(N) loop γ. -/\n"
    "theorem LC_modular_lattice_commensurable (C : WeierstrassCurve ℚ) [C.IsElliptic] (f : " + M + "Newform)\n"
    "    (hfa : ∀ n, f.a n = (C.LFunction n : ℂ)) (hf1 : f.eps = 1) :\n"
    "    ∃ (L : PeriodPair) (D : ℤ), L.g₂ = " + G2 + " ∧\n"
    "      L.g₃ = " + G3 + " ∧ D ≠ 0 ∧\n"
    "      ∀ γ ∈ CongruenceSubgroup.Gamma0 f.level, (D : ℂ) * " + SYM + " γ f ∈ L.lattice := by\n"
    "  haveI hCE : (C.map (algebraMap ℚ ℂ)).IsElliptic := inferInstance\n"
    "  obtain ⟨τ, ⟨σ⟩⟩ := " + T + "Modularity.EC.exists_short\n"
    "    (⟨C.map (algebraMap ℚ ℂ)⟩ : " + T + "Modularity.EC ℂ)\n"
    "  obtain ⟨Mc, -, hMg2, hMg3⟩ := FullBSDQ.LC_curve_pair C τ hCE σ\n"
    "  haveI : NeZero f.level := ⟨by have := " + M + "Newform.level_ge_five f; omega⟩\n"
    "  let φ : CongruenceSubgroup.Gamma0 f.level →* Multiplicative ℂ := MonoidHom.mk'\n"
    "    (fun γ => Multiplicative.ofAdd (" + SYM + " (γ : " + SL + ") (f : UpperHalfPlane → ℂ)))\n"
    "    (fun γ δ => by\n"
    "      rw [← ofAdd_add, Subgroup.coe_mul, FullBSDQ.S5Period.LC_symbol_mul f hf1 _ _ γ.2 δ.2])\n"
    "  obtain ⟨D, hD, hall⟩ := FullBSDQ.LCLat.ratSpan_common_fg φ Mc.lattice\n"
    "    (fun g => LC_symbol_ratSpan C f hfa hf1 Mc hMg2 hMg3 g.1)\n"
    "  exact ⟨Mc, D, hMg2, hMg3, hD, fun γ hγ => hall ⟨γ, hγ⟩⟩\n\n"
    "#print axioms LC_symbol_ratSpan\n"
    "#print axioms LC_modular_lattice_commensurable\n\n")


def main() -> int:
    lat = io.open(os.path.join(HERE, "LCLat1.lean"), encoding="utf-8").read()
    lat = "".join(l for l in lat.splitlines(True) if not l.startswith("import ") and not l.startswith("#print"))
    minus = io.open(os.path.join(HERE, "LCLib_minus_part.lean"), encoding="utf-8").read()
    spec = {"tag": "LC50a (cowboy ride volley 7; fire with: bash LC/lc_fire.sh --priv LC50a_fullBSD_Q.lean): the "
                   "lattice comparison with both signs - one integer D with D * symbol(gamma) in the curve's period "
                   "lattice for every Gamma0(N) loop.",
            "edits": [{"old": A1, "new": lat.strip("\n") + "\n\n" + A1},
                      {"old": ALIB, "new": minus.strip("\n") + "\n\n" + ALIB},
                      {"old": A4, "new": THMS + A4}]}
    out = os.path.join(HERE, "spec_LC50a.json")
    if os.path.exists(out) and "--force" not in sys.argv:
        raise SystemExit("REFUSED: %s exists (pass --force)" % out)
    json.dump(spec, io.open(out, "w", encoding="utf-8", newline="\n"), ensure_ascii=False, indent=1)
    print("WROTE", os.path.basename(out))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
