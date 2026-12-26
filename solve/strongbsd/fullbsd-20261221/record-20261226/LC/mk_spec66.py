"""mk_spec66.py - LC66a spec (cowboy ride, volley 23): ONE NEWFORM, ITS OWN LEVEL, ALL THE MOMENT STATEMENTS.

Base LC65a. Volleys 17-19 each produced their own existential level and newform. Here, for ANY newform f with the
curve's coefficients and with N replaced by f.level (volley 21):
  LCRoot.LC_moments_at_level
      (a) for every n:  n = rank  <=>  M_j = 0 for j < n and M_n != 0
      (b) (f.level)^(1/2) * (2 pi)^(-1) * L^(rank)(E,1) = M_rank
      where M_j = integral over x > 0 of (log x)^j * f(i x / sqrt(f.level)) dx.
The proof text of volleys 17 and 19 is reused verbatim (sliced from mk_spec60 / mk_spec62), then the atlas level is
substituted by f.level.
usage: python -u LC/mk_spec66.py [--force]
"""
import io
import json
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import mk_spec60 as m60  # noqa: E402
import mk_spec62 as m62  # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))
A4 = ("set_option maxHeartbeats 1600000 in\n"
      "-- FROZEN (/solve 615217b5, 12-24): the whole problem, statement never changed")
RK = "Module.finrank ℤ E.Point"


def cut(s: str, a: str, b: str) -> str:
    if s.count(a) != 1 or s.count(b) != 1:
        raise SystemExit("REFUSED: marker count a=%d b=%d for %r .. %r" % (s.count(a), s.count(b), a[:40], b[:40]))
    i, j = s.index(a), s.index(b)
    if not i < j:
        raise SystemExit("REFUSED: markers out of order")
    return s[i:j]


def mom(j: str) -> str:
    return ("(∫ x in Set.Ioi (0 : ℝ), (Real.log x : ℂ) ^ " + j +
            " * f (Cadence.ray (√(f.level : ℝ)) x))")


def thm() -> str:
    chain60 = cut(m60.THM, "  have hLp := FullBSDQ.Formalizer.PeriodLink.L_eq_plain",
                  "  refine ⟨N, f, hn.pos, hfa, hf1, ?_⟩")
    chain62 = cut(m62.THM, "  have hΛan : AnalyticAt ℂ (Cadence.completed F) 1",
                  "  refine ⟨N, f, hn.pos, hfa, hf1, fun n => ?_⟩")
    return (
        "namespace FullBSDQ.LCRoot\n\n"
        "open CongruenceSubgroup UpperHalfPlane MeasureTheory Filter Topology\n"
        "open OAI.NumberTheory.RankCircuits.XL.Classic\n"
        "open OAI.NumberTheory.Transcendence.MixedTate.Modular\n\n"
        "/-- LC66 (615217b5): ONE NEWFORM, ITS OWN LEVEL. For any newform f with the curve's coefficients, with\n"
        "M_j = ∫_{x>0} (log x)^j f(i x/√(f.level)) dx:  n = rank ⟺ (M_j = 0 for j < n and M_n ≠ 0), and\n"
        "(f.level)^(1/2) * (2π)^(-1) * L^(rank)(E,1) = M_rank. -/\n"
        "theorem LC_moments_at_level (E : Affine ℚ) [E.IsElliptic] (LD : ℂ → ℂ)\n"
        "    (hLD : OAI.NumberTheory.EllipticRank.IsLFunction E LD) (f : Newform)\n"
        "    (hfa : ∀ n, f.a n = (E.LFunction n : ℂ)) :\n"
        "    (∀ n : ℕ, (n = " + RK + " ↔\n"
        "      (∀ j < n, " + mom("j") + " = 0) ∧\n"
        "        " + mom("n") + " ≠ 0)) ∧\n"
        "      (f.level : ℂ) ^ ((1 : ℂ) / 2) * (2 * (Real.pi : ℂ)) ^ (-(1 : ℂ)) *\n"
        "          iteratedDeriv (" + RK + ") LD 1 =\n"
        "        " + mom("(" + RK + ")") + " := by\n"
        "  obtain ⟨A, ⟨N, hn⟩, hp⟩ := OAI.NumberTheory.RankCircuits.LT.modularity E inferInstance\n"
        "  haveI : NeZero N := ⟨hn.pos.ne'⟩\n"
        "  obtain ⟨F, hs, he⟩ := hn.cusp\n"
        "  obtain ⟨w, hw, hfe⟩ : ∃ w : ℂ, w ≠ 0 ∧ fricke N F = -w • (F : ℍ → ℂ) := by\n"
        "    rcases he with he | he\n"
        "    · exact ⟨-1, by norm_num, by simpa using he⟩\n"
        "    · exact ⟨1, one_ne_zero, by simpa using he⟩\n"
        "  obtain ⟨hlev, -, -⟩ := atlas_level_eq E LD hLD A hp F hs hw hfe f hfa\n"
        + chain60 + chain62 +
        "  subst hlev\n"
        "  refine ⟨fun n => ?_, ?_⟩\n"
        "  · rw [hf, ← key n, hordA]\n"
        "    constructor\n"
        "    · intro h\n"
        "      rw [h]\n"
        "    · intro h\n"
        "      exact_mod_cast h.symm\n"
        "  · rw [hf, ← hint, hmain]\n"
        "    simp only [hGf, Complex.Gamma_one, mul_one]\n\n"
        "#print axioms LC_moments_at_level\n\n"
        "end FullBSDQ.LCRoot\n\n")


def main() -> int:
    spec = {"tag": "LC66a (cowboy ride volley 23; fire with: bash LC/lc_fire.sh --priv LC66a_fullBSD_Q.lean): for "
                   "any newform of the curve at its own level, the rank is its first non-vanishing log-moment and "
                   "that moment is sqrt(level)/(2 pi) * L^(rank)(E,1).",
            "edits": [{"old": A4, "new": thm() + A4}]}
    out = os.path.join(HERE, "spec_LC66a.json")
    if os.path.exists(out) and "--force" not in sys.argv:
        raise SystemExit("REFUSED: %s exists (pass --force)" % out)
    json.dump(spec, io.open(out, "w", encoding="utf-8", newline="\n"), ensure_ascii=False, indent=1)
    print("WROTE", os.path.basename(out))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
