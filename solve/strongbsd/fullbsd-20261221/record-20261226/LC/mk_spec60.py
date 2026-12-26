"""mk_spec60.py - LC60a spec (cowboy ride, volley 17): THE LEADING COEFFICIENT AT EVERY RANK AS A MODULAR INTEGRAL.

Base LC59b. The Sha goal's analytic side is L^(r)(E,1), r = rank. Adds:
  LCMellin1 block               every derivative of the Mellin transform of a tame function (LC/LCMellin1.lean,
                                kernel-clean alone)
  LCRoot.ray_tame               the curve's modular form along the imaginary axis is tame
  LCRoot.completed_iteratedDeriv  r-th derivative of the completed L-function at 1 = integral of (log x)^r F(ix/sqrt N)
  LCRoot.LC_L_leading_integral  every elliptic curve over Q, r = its rank, N its modular level, f its newform:
                                    N^(1/2) * (2 pi)^(-1) * L^(r)(E,1) = integral over x > 0 of (log x)^r f(i x/sqrt N)
  (library: order of vanishing = rank; Mathlib: trailing coefficient of a product; the head's
   trailing_eq_iteratedDeriv applied to both the L-function and its completion.)
usage: python -u LC/mk_spec60.py [--force]
"""
import io
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
A1 = "namespace FullBSDQ.S5Period\nopen OAI.NumberTheory.Transcendence.MixedTate.Modular CongruenceSubgroup"
A4 = ("set_option maxHeartbeats 1600000 in\n"
      "-- FROZEN (/solve 615217b5, 12-24): the whole problem, statement never changed")
G = "(N : ℂ) ^ (s / 2) * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s"
RAYF = "(fun x : ℝ => F (Cadence.ray (√N) x))"
RK = "Module.finrank ℤ E.Point"


def integral(form: str, r: str) -> str:
    return "∫ x in Set.Ioi (0 : ℝ), (Real.log x : ℂ) ^ " + r + " * " + form + " (Cadence.ray (√N) x)"


THM = (
    "namespace FullBSDQ.LCRoot\n\n"
    "open CongruenceSubgroup UpperHalfPlane MeasureTheory Filter Topology\n"
    "open OAI.NumberTheory.RankCircuits.XL.Classic\n"
    "open OAI.NumberTheory.Transcendence.MixedTate.Modular\n\n"
    "/-- LC60 (615217b5): the modular form along the imaginary axis is tame. -/\n"
    "theorem ray_tame {N : ℕ} [NeZero N] (F : CuspForm (Gamma0 N) 2) {w : ℂ} (hw : w ≠ 0)\n"
    "    (hfe : fricke N F = -w • (F : ℍ → ℂ)) : FullBSDQ.LCMellin.Tame " + RAYF + " := by\n"
    "  have hn := NeZero.pos N\n"
    "  have hd : 0 < √(N:ℝ) := by positivity\n"
    "  have hc : ContinuousOn " + RAYF + " (Set.Ioi 0) :=\n"
    "    F.holo'.continuous.comp_continuousOn (Cadence.ray_cont hd)\n"
    "  have hi := hc.locallyIntegrableOn (μ := volume) measurableSet_Ioi\n"
    "  let P : WeakFEPair ℂ := {\n"
    "    f := fun x => F (Cadence.ray (√N) x)\n"
    "    g := fun x => F (Cadence.ray (√N) x)\n"
    "    k := 2\n"
    "    ε := w\n"
    "    f₀ := 0\n"
    "    g₀ := 0\n"
    "    hf_int := hi\n"
    "    hg_int := hi\n"
    "    hk := by norm_num\n"
    "    hε := hw\n"
    "    h_feq := Cadence.ray_invert hfe\n"
    "    hf_top := Cadence.rapid hd F\n"
    "    hg_top := Cadence.rapid hd F }\n"
    "  have hbot : " + RAYF + " =O[𝓝[>] 0] (· ^ (-(0:ℝ))) := by\n"
    "    refine (P.hf_zero (-(0:ℝ))).congr' (Eventually.of_forall fun x => ?_) EventuallyEq.rfl\n"
    "    first | simp [P] | (change _ - _ • (0:ℂ) = _; rw [smul_zero, sub_zero])\n"
    "  refine ⟨hc, fun a => ?_, fun b hb => ?_⟩\n"
    "  · exact (Cadence.rapid hd F (-a)).congr' (Eventually.of_forall fun x => sub_zero _) EventuallyEq.rfl\n"
    "  · exact hbot.trans (FullBSDQ.LCMellin.isBigO_one_rpow_neg b hb.le)\n\n"
    "/-- LC60 (615217b5): every derivative of the completed L-function at 1 is a modular integral. -/\n"
    "theorem completed_iteratedDeriv {N : ℕ} [NeZero N] (F : CuspForm (Gamma0 N) 2) {w : ℂ} (hw : w ≠ 0)\n"
    "    (hfe : fricke N F = -w • (F : ℍ → ℂ)) (r : ℕ) :\n"
    "    iteratedDeriv r (Cadence.completed F) 1 = " + integral("F", "r") + " :=\n"
    "  (ray_tame F hw hfe).iteratedDeriv_mellin_one r\n\n"
    "/-- LC60 (615217b5): THE LEADING COEFFICIENT AT EVERY RANK AS A MODULAR INTEGRAL. For every elliptic curve over\n"
    "ℚ with rank r, modular level N and newform f:\n"
    "N^(1/2) * (2π)^(-1) * L^(r)(E,1) = ∫_{x>0} (log x)^r * f(i x/√N) dx. -/\n"
    "theorem LC_L_leading_integral (E : Affine ℚ) [E.IsElliptic] (LD : ℂ → ℂ)\n"
    "    (hLD : OAI.NumberTheory.EllipticRank.IsLFunction E LD) :\n"
    "    ∃ (N : ℕ) (f : Newform), 0 < N ∧ (∀ n, f.a n = (E.LFunction n : ℂ)) ∧ f.eps = 1 ∧\n"
    "      (N : ℂ) ^ ((1 : ℂ) / 2) * (2 * (Real.pi : ℂ)) ^ (-(1 : ℂ)) * iteratedDeriv (" + RK + ") LD 1 =\n"
    "        " + integral("f", "(" + RK + ")") + " := by\n"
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
    "  -- order of vanishing = rank\n"
    "  obtain ⟨-, hrank⟩ := OAI.NumberTheory.BSD.RADCOM.main E inferInstance\n"
    "  obtain ⟨a, ha, hr⟩ := hrank LD hLD\n"
    "  change Module.rank ℤ E.Point = (a : Cardinal) at hr\n"
    "  have hf := Module.finrank_eq_of_rank_eq hr\n"
    "  have hLan : AnalyticAt ℂ LD 1 := hLD.1.analyticAt 1\n"
    "  have hordL : meromorphicOrderAt LD 1 = (a : ℕ) := by\n"
    "    rw [hLan.meromorphicOrderAt_eq, ha, ENat.map_natCast]\n"
    "    try rfl\n"
    "  -- the factor N^(s/2) (2π)^(-s) Γ(s): analytic and nonzero at 1\n"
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
    "  have hevNE : Cadence.completed F =ᶠ[𝓝[≠] 1] (Gf * LD) := hev.filter_mono nhdsWithin_le_nhds\n"
    "  have hordΛ : meromorphicOrderAt (Cadence.completed F) 1 = (a : ℕ) := by\n"
    "    rw [meromorphicOrderAt_congr hevNE, meromorphicOrderAt_mul_of_ne_zero hGan hG1, hordL]\n"
    "  have hTΛ := Q4aProof.trailing_eq_iteratedDeriv (Cadence.completed F) hdΛ a hordΛ\n"
    "  have hTL := Q4aProof.trailing_eq_iteratedDeriv LD hLD.1 a hordL\n"
    "  have hTmul : meromorphicTrailingCoeffAt (Cadence.completed F) 1 =\n"
    "      Gf 1 * meromorphicTrailingCoeffAt LD 1 := by\n"
    "    rw [meromorphicTrailingCoeffAt_congr_nhdsNE hevNE,\n"
    "      MeromorphicAt.meromorphicTrailingCoeffAt_mul hGan.meromorphicAt hLan.meromorphicAt,\n"
    "      hGan.meromorphicTrailingCoeffAt_of_ne_zero hG1]\n"
    "  rw [hTΛ, hTL] at hTmul\n"
    "  have hfac : (a.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr a.factorial_ne_zero\n"
    "  have hmain : iteratedDeriv a (Cadence.completed F) 1 = Gf 1 * iteratedDeriv a LD 1 := by\n"
    "    calc iteratedDeriv a (Cadence.completed F) 1\n"
    "        = iteratedDeriv a (Cadence.completed F) 1 / (a.factorial : ℂ) * (a.factorial : ℂ) := by\n"
    "          field_simp\n"
    "      _ = Gf 1 * (iteratedDeriv a LD 1 / (a.factorial : ℂ)) * (a.factorial : ℂ) := by rw [hTmul]\n"
    "      _ = Gf 1 * iteratedDeriv a LD 1 := by field_simp\n"
    "  rw [completed_iteratedDeriv F hw hfe a] at hmain\n"
    "  have hFz := FullBSDQ.Formalizer.PeriodLink.form_eq E A hp F hs f hfa\n"
    "  have hint : (" + integral("F", "a") + ") = " + integral("f", "a") + " := by\n"
    "    simp only [hFz]\n"
    "  refine ⟨N, f, hn.pos, hfa, hf1, ?_⟩\n"
    "  rw [hf, ← hint, hmain]\n"
    "  simp only [hGf, Complex.Gamma_one, mul_one]\n\n"
    "#print axioms LC_L_leading_integral\n\n"
    "end FullBSDQ.LCRoot\n\n")


def main() -> int:
    mel = io.open(os.path.join(HERE, "LCMellin1.lean"), encoding="utf-8").read()
    mel = "".join(l for l in mel.splitlines(True) if not l.startswith("import ") and not l.startswith("#print"))
    spec = {"tag": "LC60a (cowboy ride volley 17; fire with: bash LC/lc_fire.sh --priv LC60a_fullBSD_Q.lean): at "
                   "every rank r, sqrt N/(2 pi) * L^(r)(E,1) = integral of (log x)^r * f(i x/sqrt N) over x > 0.",
            "edits": [{"old": A1, "new": mel.strip("\n") + "\n\n" + A1}, {"old": A4, "new": THM + A4}]}
    out = os.path.join(HERE, "spec_LC60a.json")
    if os.path.exists(out) and "--force" not in sys.argv:
        raise SystemExit("REFUSED: %s exists (pass --force)" % out)
    json.dump(spec, io.open(out, "w", encoding="utf-8", newline="\n"), ensure_ascii=False, indent=1)
    print("WROTE", os.path.basename(out))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
