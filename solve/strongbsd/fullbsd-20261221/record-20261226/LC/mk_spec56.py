"""mk_spec56.py - LC56a spec (cowboy ride, volley 13): RANK ZERO IS READ OFF ONE MODULAR SYMBOL.

Base LC55a. Adds:
  LC_curve_lattice_unique           any two period pairs with the curve's g2, g3 have the SAME lattice (library
                                    lattice_ext), so "the curve's period lattice" in volleys 7-12 is one lattice
  LC_symbol_S_eq_cuspSym_zero       the modular symbol of S is the cusp symbol at 0
  LC_rank_zero_iff_symbol_ne_zero   rank E(Q) = 0  <=>  symbol(S) of the curve's newform is nonzero
  LC_rank_zero_iff_cusp_zero        every elliptic curve over Q: its newform f has  rank = 0 <=> cuspSym 0 f != 0
(library: order of vanishing = rank, BSD.RADCOM.main; period_link L(1) = symbol(S).)
usage: python -u LC/mk_spec56.py [--force]
"""
import io
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
A4 = ("set_option maxHeartbeats 1600000 in\n"
      "-- FROZEN (/solve 615217b5, 12-24): the whole problem, statement never changed")
M = "OAI.NumberTheory.Transcendence.MixedTate.Modular."
T = "OAI.NumberTheory.Transcendence."
SYM = M + "symbol"
G2 = "((-2 * C.b₄ + C.b₂ ^ 2 / 12 : ℚ) : ℂ)"
G3 = "((-C.b₆ + C.b₂ * C.b₄ / 6 - C.b₂ ^ 3 / 216 : ℚ) : ℂ)"

THM = (
    "/-- LC56 (615217b5): THE curve's period lattice. Any two period pairs with the curve's g₂, g₃ have the same\n"
    "lattice. -/\n"
    "theorem LC_curve_lattice_unique (C : WeierstrassCurve ℚ) (L M : PeriodPair)\n"
    "    (hL2 : L.g₂ = " + G2 + ") (hL3 : L.g₃ = " + G3 + ")\n"
    "    (hM2 : M.g₂ = " + G2 + ") (hM3 : M.g₃ = " + G3 + ") :\n"
    "    L.lattice = M.lattice :=\n"
    "  " + T + "MixedTate.Elliptic.lattice_ext (hL2.trans hM2.symm) (hL3.trans hM3.symm)\n\n"
    "/-- LC56 (615217b5): the modular symbol of S is the cusp symbol at 0. -/\n"
    "theorem LC_symbol_S_eq_cuspSym_zero (f : " + M + "Newform) :\n"
    "    " + SYM + " ModularGroup.S f = LCcuspSym 0 f := by\n"
    "  have h := FullBSDQ.LCCusp.symbol_eq_cuspSym (" + M + "Newform.global f) ModularGroup.S\n"
    "    (by simp [ModularGroup.S])\n"
    "  have e : ((ModularGroup.S 0 0 : ℤ) : ℚ) / ((ModularGroup.S 1 0 : ℤ) : ℚ) = 0 := by simp [ModularGroup.S]\n"
    "  rw [e] at h\n"
    "  exact h\n\n"
    "/-- LC56 (615217b5): RANK ZERO IS READ OFF ONE MODULAR SYMBOL. For an elliptic curve over ℚ and its newform f:\n"
    "the rank of E(ℚ) is zero exactly when the modular symbol of S is nonzero. -/\n"
    "theorem LC_rank_zero_iff_symbol_ne_zero (E : Affine ℚ) [E.IsElliptic] (f : " + M + "Newform)\n"
    "    (hfa : ∀ n, f.a n = (E.LFunction n : ℂ)) :\n"
    "    Module.finrank ℤ E.Point = 0 ↔ " + SYM + " ModularGroup.S f ≠ 0 := by\n"
    "  obtain ⟨⟨L, hLf, -⟩, hrank⟩ := OAI.NumberTheory.BSD.RADCOM.main E inferInstance\n"
    "  have hL1 : L 1 = " + SYM + " ModularGroup.S f :=\n"
    "    FullBSDQ.Formalizer.PeriodLink.period_link E f hfa L hLf\n"
    "  obtain ⟨a, ha, hr⟩ := hrank L hLf\n"
    "  change Module.rank ℤ E.Point = (a : Cardinal) at hr\n"
    "  have hf := Module.finrank_eq_of_rank_eq hr\n"
    "  have han : AnalyticAt ℂ L 1 := hLf.1.analyticAt 1\n"
    "  rw [hf, ← hL1]\n"
    "  constructor\n"
    "  · intro h0\n"
    "    rw [h0] at ha\n"
    "    exact han.analyticOrderAt_eq_zero.mp (by simpa using ha)\n"
    "  · intro hne\n"
    "    have h0 := han.analyticOrderAt_eq_zero.mpr hne\n"
    "    rw [h0] at ha\n"
    "    first\n"
    "      | exact_mod_cast ha.symm\n"
    "      | simpa using ha.symm\n\n"
    "/-- LC56 (615217b5): every elliptic curve over ℚ has a newform f with: rank E(ℚ) = 0 ⟺ the cusp symbol of f at\n"
    "0 is nonzero. -/\n"
    "theorem LC_rank_zero_iff_cusp_zero (E : Affine ℚ) [E.IsElliptic] :\n"
    "    ∃ f : " + M + "Newform, (∀ n, f.a n = (E.LFunction n : ℂ)) ∧ f.eps = 1 ∧\n"
    "      (Module.finrank ℤ E.Point = 0 ↔ LCcuspSym 0 f ≠ 0) := by\n"
    "  obtain ⟨f, hf1, hfa⟩ := " + T + "Modularity.EC.ModularityTheorem.assembled E\n"
    "  refine ⟨f, hfa, hf1, ?_⟩\n"
    "  rw [← LC_symbol_S_eq_cuspSym_zero f]\n"
    "  exact LC_rank_zero_iff_symbol_ne_zero E f hfa\n\n"
    "#print axioms LC_curve_lattice_unique\n"
    "#print axioms LC_rank_zero_iff_cusp_zero\n\n")


def main() -> int:
    spec = {"tag": "LC56a (cowboy ride volley 13; fire with: bash LC/lc_fire.sh --priv LC56a_fullBSD_Q.lean): rank "
                   "zero <=> the modular symbol from 0 to infinity is nonzero; the curve's period lattice is unique.",
            "edits": [{"old": A4, "new": THM + A4}]}
    out = os.path.join(HERE, "spec_LC56a.json")
    if os.path.exists(out) and "--force" not in sys.argv:
        raise SystemExit("REFUSED: %s exists (pass --force)" % out)
    json.dump(spec, io.open(out, "w", encoding="utf-8", newline="\n"), ensure_ascii=False, indent=1)
    print("WROTE", os.path.basename(out))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
