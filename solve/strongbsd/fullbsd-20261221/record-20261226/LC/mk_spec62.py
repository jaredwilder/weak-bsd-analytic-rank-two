"""mk_spec62.py - LC62a spec (cowboy ride, volley 19): THE RANK IS THE FIRST NON-VANISHING LOG-MOMENT.

Base LC61a. For every elliptic curve over Q with modular level N and newform f, write
    M_j = integral over x > 0 of (log x)^j * f(i x / sqrt N) dx.
  LCRoot.LC_rank_eq_first_moment    for every natural number n:
        n = rank E(Q)   <=>   M_j = 0 for all j < n   and   M_n != 0.
The Mordell-Weil rank is read off the modular form alone. (Library: order of vanishing = rank; the completion is a
Mellin transform, so its derivatives at 1 are the M_j (volley 17); Mathlib: order = n iff the first n derivatives
vanish and the n-th does not.)
usage: python -u LC/mk_spec62.py [--force]
"""
import io
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
A4 = ("set_option maxHeartbeats 1600000 in\n"
      "-- FROZEN (/solve 615217b5, 12-24): the whole problem, statement never changed")
G = "(N : ℂ) ^ (s / 2) * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s"


def mom(form: str, j: str) -> str:
    return "(∫ x in Set.Ioi (0 : ℝ), (Real.log x : ℂ) ^ " + j + " * " + form + " (Cadence.ray (√N) x))"


THM = (
    "namespace FullBSDQ.LCRoot\n\n"
    "open CongruenceSubgroup UpperHalfPlane MeasureTheory Filter Topology\n"
    "open OAI.NumberTheory.RankCircuits.XL.Classic\n"
    "open OAI.NumberTheory.Transcendence.MixedTate.Modular\n\n"
    "/-- LC62 (615217b5): THE RANK IS THE FIRST NON-VANISHING LOG-MOMENT of the modular form on the imaginary axis.\n"
    "For every elliptic curve over ℚ with modular level N and newform f, and every n:\n"
    "n = rank E(ℚ)  ⟺  ∫_{x>0} (log x)^j f(i x/√N) dx = 0 for all j < n, and ≠ 0 for j = n. -/\n"
    "theorem LC_rank_eq_first_moment (E : Affine ℚ) [E.IsElliptic] (LD : ℂ → ℂ)\n"
    "    (hLD : OAI.NumberTheory.EllipticRank.IsLFunction E LD) :\n"
    "    ∃ (N : ℕ) (f : Newform), 0 < N ∧ (∀ n, f.a n = (E.LFunction n : ℂ)) ∧ f.eps = 1 ∧\n"
    "      ∀ n : ℕ, (n = Module.finrank ℤ E.Point ↔\n"
    "        (∀ j < n, " + mom("f", "j") + " = 0) ∧\n"
    "          " + mom("f", "n") + " ≠ 0) := by\n"
    "  obtain ⟨f, hf1, hfa⟩ := OAI.NumberTheory.Transcendence.Modularity.EC.ModularityTheorem.assembled E\n"
    "  obtain ⟨A, ⟨N, hn⟩, hp⟩ := OAI.NumberTheory.RankCircuits.LT.modularity E inferInstance\n"
    "  haveI : NeZero N := ⟨hn.pos.ne'⟩\n"
    "  obtain ⟨F, hs, he⟩ := hn.cusp\n"
    "  obtain ⟨w, hw, hfe⟩ : ∃ w : ℂ, w ≠ 0 ∧ fricke N F = -w • (F : ℍ → ℂ) := by\n"
    "    rcases he with he | he\n"
    "    · exact ⟨-1, by norm_num, by simpa using he⟩\n"
    "    · exact ⟨1, one_ne_zero, by simpa using he⟩\n"
    "  have hLp := FullBSDQ.Formalizer.PeriodLink.L_eq_plain E A hp F hs hw hfe LD hLD\n"
    "  have hΛL : ∀ s : ℂ, 0 < s.re → Cadence.completed F s = (" + G + ") * LD s := by\n"
    "    intro s hs0\n"
    "    rw [Cadence.plain_complete hs0, Cadence.scale_eq, hLp]\n"
    "  obtain ⟨hdΛ, -⟩ := Cadence.fe hw hfe\n"
    "  obtain ⟨-, hrank⟩ := OAI.NumberTheory.BSD.RADCOM.main E inferInstance\n"
    "  obtain ⟨a, ha, hr⟩ := hrank LD hLD\n"
    "  change Module.rank ℤ E.Point = (a : Cardinal) at hr\n"
    "  have hf := Module.finrank_eq_of_rank_eq hr\n"
    "  have hLan : AnalyticAt ℂ LD 1 := hLD.1.analyticAt 1\n"
    "  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.pos.ne'\n"
    "  have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 :=\n"
    "    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)\n"
    "  set Gf : ℂ → ℂ := fun s => " + G + " with hGf\n"
    "  have hGdiff : DifferentiableOn ℂ Gf {s : ℂ | 0 < s.re} := fun s hs0 =>\n"
    "    (((DifferentiableAt.const_cpow (differentiableAt_id.div_const 2) (Or.inl hN0)).mul\n"
    "      (DifferentiableAt.const_cpow differentiableAt_id.neg (Or.inl h2pi))).mul\n"
    "        (Complex.differentiableAt_Gamma s (fun m hm => by\n"
    "          have h : 0 < s.re := hs0\n"
    "          have h2 : s.re = -(m : ℝ) := by rw [hm]; simp\n"
    "          have h3 : (0 : ℝ) ≤ m := Nat.cast_nonneg m\n"
    "          linarith))).differentiableWithinAt\n"
    "  have hopen : {s : ℂ | 0 < s.re} ∈ 𝓝 (1 : ℂ) :=\n"
    "    (Complex.continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds (by simp)\n"
    "  have hGan : AnalyticAt ℂ Gf 1 := hGdiff.analyticAt hopen\n"
    "  have hG1 : Gf 1 ≠ 0 := by\n"
    "    simp only [hGf]\n"
    "    refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_\n"
    "    · rw [Complex.cpow_def_of_ne_zero hN0]; exact Complex.exp_ne_zero _\n"
    "    · rw [Complex.cpow_def_of_ne_zero h2pi]; exact Complex.exp_ne_zero _\n"
    "    · rw [Complex.Gamma_one]; exact one_ne_zero\n"
    "  have hre : ∀ᶠ s : ℂ in 𝓝 1, 0 < s.re := hopen\n"
    "  have hev : Cadence.completed F =ᶠ[𝓝 1] (Gf * LD) := by\n"
    "    filter_upwards [hre] with s hs0\n"
    "    exact hΛL s hs0\n"
    "  have hΛan : AnalyticAt ℂ (Cadence.completed F) 1 := hdΛ.analyticAt 1\n"
    "  have hordA : analyticOrderAt (Cadence.completed F) 1 = (a : ℕ∞) := by\n"
    "    rw [analyticOrderAt_congr hev, analyticOrderAt_mul hGan hLan,\n"
    "      hGan.analyticOrderAt_eq_zero.mpr hG1, zero_add, ha]\n"
    "  have hFz := FullBSDQ.Formalizer.PeriodLink.form_eq E A hp F hs f hfa\n"
    "  have hM : ∀ k : ℕ, iteratedDeriv k (Cadence.completed F) 1 = " + mom("f", "k") + " := by\n"
    "    intro k\n"
    "    rw [completed_iteratedDeriv F hw hfe k]\n"
    "    simp only [hFz]\n"
    "  have key : ∀ n : ℕ, (analyticOrderAt (Cadence.completed F) 1 = (n : ℕ∞) ↔\n"
    "      (∀ j < n, " + mom("f", "j") + " = 0) ∧\n"
    "        " + mom("f", "n") + " ≠ 0) := by\n"
    "    intro n\n"
    "    first\n"
    "      | rw [analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hΛan]\n"
    "      | rw [hΛan.analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero]\n"
    "    simp only [hM]\n"
    "  refine ⟨N, f, hn.pos, hfa, hf1, fun n => ?_⟩\n"
    "  rw [hf, ← key n, hordA]\n"
    "  constructor\n"
    "  · intro h\n"
    "    rw [h]\n"
    "  · intro h\n"
    "    exact_mod_cast h.symm\n\n"
    "#print axioms LC_rank_eq_first_moment\n\n"
    "end FullBSDQ.LCRoot\n\n")


def main() -> int:
    spec = {"tag": "LC62a (cowboy ride volley 19; fire with: bash LC/lc_fire.sh --priv LC62a_fullBSD_Q.lean): the "
                   "rank is the first j with a non-vanishing integral of (log x)^j * f(i x/sqrt N).",
            "edits": [{"old": A4, "new": THM + A4}]}
    out = os.path.join(HERE, "spec_LC62a.json")
    if os.path.exists(out) and "--force" not in sys.argv:
        raise SystemExit("REFUSED: %s exists (pass --force)" % out)
    json.dump(spec, io.open(out, "w", encoding="utf-8", newline="\n"), ensure_ascii=False, indent=1)
    print("WROTE", os.path.basename(out))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
