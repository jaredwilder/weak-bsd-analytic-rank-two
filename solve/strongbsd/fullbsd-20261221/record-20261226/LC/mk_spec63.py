"""mk_spec63.py - LC63a spec (cowboy ride, volley 20): THE WRONG-PARITY LOG-MOMENTS ALL VANISH.

Base LC62a. With M_j = integral over x > 0 of (log x)^j * f(i x/sqrt N) dx and r = rank E(Q):
  LCMom1 block                          the functional equation on derivatives at the centre (LC/LCMom1.lean)
  LCRoot.LC_wrong_parity_moments_vanish every elliptic curve over Q:  M_j = 0 whenever j + r is odd.
(The functional equation of the completion has sign (-1)^r, volley 3; its derivatives at 1 are the M_j, volley 17.)
usage: python -u LC/mk_spec63.py [--force]
"""
import io
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
A1 = "namespace FullBSDQ.S5Period\nopen OAI.NumberTheory.Transcendence.MixedTate.Modular CongruenceSubgroup"
A4 = ("set_option maxHeartbeats 1600000 in\n"
      "-- FROZEN (/solve 615217b5, 12-24): the whole problem, statement never changed")
RK = "Module.finrank ℤ E.Point"
MOM = "(∫ x in Set.Ioi (0 : ℝ), (Real.log x : ℂ) ^ j * f (Cadence.ray (√N) x))"

THM = (
    "namespace FullBSDQ.LCRoot\n\n"
    "open CongruenceSubgroup UpperHalfPlane MeasureTheory Filter Topology\n"
    "open OAI.NumberTheory.RankCircuits.XL.Classic\n"
    "open OAI.NumberTheory.Transcendence.MixedTate.Modular\n\n"
    "/-- LC63 (615217b5): THE WRONG-PARITY LOG-MOMENTS ALL VANISH. For every elliptic curve over ℚ with rank r,\n"
    "modular level N and newform f:  ∫_{x>0} (log x)^j f(i x/√N) dx = 0 whenever j + r is odd. -/\n"
    "theorem LC_wrong_parity_moments_vanish (E : Affine ℚ) [E.IsElliptic] (LD : ℂ → ℂ)\n"
    "    (hLD : OAI.NumberTheory.EllipticRank.IsLFunction E LD) :\n"
    "    ∃ (N : ℕ) (f : Newform), 0 < N ∧ (∀ n, f.a n = (E.LFunction n : ℂ)) ∧ f.eps = 1 ∧\n"
    "      ∀ j : ℕ, Odd (j + " + RK + ") → " + MOM + " = 0 := by\n"
    "  obtain ⟨f, hf1, hfa⟩ := OAI.NumberTheory.Transcendence.Modularity.EC.ModularityTheorem.assembled E\n"
    "  obtain ⟨A, ⟨N, hn⟩, hp⟩ := OAI.NumberTheory.RankCircuits.LT.modularity E inferInstance\n"
    "  haveI : NeZero N := ⟨hn.pos.ne'⟩\n"
    "  obtain ⟨F, hs, he⟩ := hn.cusp\n"
    "  obtain ⟨w, hw, hfe⟩ : ∃ w : ℂ, w ≠ 0 ∧ fricke N F = -w • (F : ℍ → ℂ) := by\n"
    "    rcases he with he | he\n"
    "    · exact ⟨-1, by norm_num, by simpa using he⟩\n"
    "    · exact ⟨1, one_ne_zero, by simpa using he⟩\n"
    "  have hLp := FullBSDQ.Formalizer.PeriodLink.L_eq_plain E A hp F hs hw hfe LD hLD\n"
    "  obtain ⟨hdΛ, hFE⟩ := Cadence.fe hw hfe\n"
    "  have hΛL : ∀ s : ℂ, 0 < s.re → Cadence.completed F s =\n"
    "      (N : ℂ) ^ (s / 2) * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s * LD s := by\n"
    "    intro s hs0\n"
    "    rw [Cadence.plain_complete hs0, Cadence.scale_eq, hLp]\n"
    "  have hpar := FullBSDQ.LC_root_number_parity E LD (Cadence.completed F) hLD N hn.pos hΛL w hFE\n"
    "  have hFz := FullBSDQ.Formalizer.PeriodLink.form_eq E A hp F hs f hfa\n"
    "  refine ⟨N, f, hn.pos, hfa, hf1, fun j hj => ?_⟩\n"
    "  have h0 := FullBSDQ.LCMom.iteratedDeriv_eq_zero_of_fe (Cadence.completed F) w hFE j\n"
    "    (by rw [hpar]; exact FullBSDQ.LCMom.neg_one_pow_ne_of_odd_add j _ hj)\n"
    "  rw [completed_iteratedDeriv F hw hfe j] at h0\n"
    "  simp only [hFz] at h0\n"
    "  exact h0\n\n"
    "#print axioms LC_wrong_parity_moments_vanish\n\n"
    "end FullBSDQ.LCRoot\n\n")


def main() -> int:
    mom = io.open(os.path.join(HERE, "LCMom1.lean"), encoding="utf-8").read()
    mom = "".join(l for l in mom.splitlines(True) if not l.startswith("import ") and not l.startswith("#print"))
    spec = {"tag": "LC63a (cowboy ride volley 20; fire with: bash LC/lc_fire.sh --priv LC63a_fullBSD_Q.lean): the "
                   "log-moments of the modular form of parity opposite to the rank all vanish.",
            "edits": [{"old": A1, "new": mom.strip("\n") + "\n\n" + A1}, {"old": A4, "new": THM + A4}]}
    out = os.path.join(HERE, "spec_LC63a.json")
    if os.path.exists(out) and "--force" not in sys.argv:
        raise SystemExit("REFUSED: %s exists (pass --force)" % out)
    json.dump(spec, io.open(out, "w", encoding="utf-8", newline="\n"), ensure_ascii=False, indent=1)
    print("WROTE", os.path.basename(out))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
