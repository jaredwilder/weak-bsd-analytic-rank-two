"""mk_spec59.py - LC59a spec (cowboy ride, volley 16): THE DERIVATIVE L'(E,1) AS A MODULAR INTEGRAL.

Base LC58a. The rank-one side of the wall asks for L'(E,1). The library's completed L-function is the Mellin
transform of the modular form along the imaginary axis, so (Mathlib mellin_hasDerivAt_of_isBigO_rpow):
  LCRoot.completed_hasDerivAt     d/ds Lambda(s) at s = 1  =  integral over x > 0 of  log x * F(i x / sqrt N)
  LCRoot.LC_L_deriv_integral      every elliptic curve over Q with L(E,1) = 0 (positive rank):
                                      sqrt N / (2 pi) * L'(E,1)  =  integral over x > 0 of  log x * f(i x / sqrt N) dx
                                  (written N^(1/2) * (2 pi)^(-1); product rule, Gamma(1) = 1)
usage: python -u LC/mk_spec59.py [--force]
"""
import io
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
A4 = ("set_option maxHeartbeats 1600000 in\n"
      "-- FROZEN (/solve 615217b5, 12-24): the whole problem, statement never changed")
G = "(N : ℂ) ^ (s / 2) * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s"
INTF = "∫ x in Set.Ioi (0 : ℝ), (Real.log x : ℂ) * F (Cadence.ray (√N) x)"
INTf = "∫ x in Set.Ioi (0 : ℝ), (Real.log x : ℂ) * f (Cadence.ray (√N) x)"

THM = (
    "namespace FullBSDQ.LCRoot\n\n"
    "open CongruenceSubgroup UpperHalfPlane MeasureTheory Filter Topology\n"
    "open OAI.NumberTheory.RankCircuits.XL.Classic\n"
    "open OAI.NumberTheory.Transcendence.MixedTate.Modular\n\n"
    "/-- LC59 (615217b5): the derivative of the completed L-function at 1 is the integral of log x * F(i x/√N). -/\n"
    "theorem completed_hasDerivAt {N : ℕ} [NeZero N] (F : CuspForm (Gamma0 N) 2) {w : ℂ} (hw : w ≠ 0)\n"
    "    (hfe : fricke N F = -w • (F : ℍ → ℂ)) :\n"
    "    HasDerivAt (Cadence.completed F) (" + INTF + ") 1 := by\n"
    "  have hn := NeZero.pos N\n"
    "  have hd : 0 < √(N:ℝ) := by positivity\n"
    "  have hi := (F.holo'.continuous.comp_continuousOn (Cadence.ray_cont hd)).locallyIntegrableOn\n"
    "    (μ := volume) measurableSet_Ioi\n"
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
    "  have hbot : (fun x : ℝ => F (Cadence.ray (√N) x)) =O[𝓝[>] 0] (· ^ (-(0:ℝ))) := by\n"
    "    refine (P.hf_zero (-(0:ℝ))).congr' (Eventually.of_forall fun x => ?_) EventuallyEq.rfl\n"
    "    first | simp [P] | (change _ - _ • (0:ℂ) = _; rw [smul_zero, sub_zero])\n"
    "  have htop : (fun x : ℝ => F (Cadence.ray (√N) x)) =O[atTop] (· ^ (-(2:ℝ))) :=\n"
    "    (Cadence.rapid hd F (-(2:ℝ))).congr' (Eventually.of_forall fun x => sub_zero _) EventuallyEq.rfl\n"
    "  have h := (mellin_hasDerivAt_of_isBigO_rpow hi htop (by norm_num) hbot (by norm_num)).2\n"
    "  have h2 : HasDerivAt (Cadence.completed F)\n"
    "      (mellin (fun t : ℝ => Real.log t • F (Cadence.ray (√N) t)) 1) 1 := h\n"
    "  have e : mellin (fun t : ℝ => Real.log t • F (Cadence.ray (√N) t)) 1 = " + INTF + " := by\n"
    "    unfold mellin\n"
    "    first\n"
    "      | exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun t _ => by simp [Complex.real_smul])\n"
    "      | exact MeasureTheory.setIntegral_congr measurableSet_Ioi (fun t _ => by simp [Complex.real_smul])\n"
    "  rw [e] at h2\n"
    "  exact h2\n\n"
    "/-- LC59 (615217b5): L'(E,1) AS A MODULAR INTEGRAL, for every elliptic curve over ℚ with L(E,1) = 0. With N the\n"
    "modular level and f the newform:  N^(1/2) * (2π)^(-1) * L'(E,1) = ∫_{x>0} log x * f(i x/√N) dx. -/\n"
    "theorem LC_L_deriv_integral (E : Affine ℚ) [E.IsElliptic] (LD : ℂ → ℂ)\n"
    "    (hLD : OAI.NumberTheory.EllipticRank.IsLFunction E LD) (h0 : LD 1 = 0) :\n"
    "    ∃ (N : ℕ) (f : Newform), 0 < N ∧ (∀ n, f.a n = (E.LFunction n : ℂ)) ∧ f.eps = 1 ∧\n"
    "      (N : ℂ) ^ ((1 : ℂ) / 2) * (2 * (Real.pi : ℂ)) ^ (-(1 : ℂ)) * deriv LD 1 = " + INTf + " := by\n"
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
    "  have hΛ := completed_hasDerivAt F hw hfe\n"
    "  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.pos.ne'\n"
    "  have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 :=\n"
    "    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)\n"
    "  set Gf : ℂ → ℂ := fun s => " + G + " with hGf\n"
    "  have hG : DifferentiableAt ℂ Gf 1 :=\n"
    "    ((DifferentiableAt.const_cpow (differentiableAt_id.div_const 2) (Or.inl hN0)).mul\n"
    "      (DifferentiableAt.const_cpow differentiableAt_id.neg (Or.inl h2pi))).mul\n"
    "        Complex.differentiableAt_Gamma_one\n"
    "  have hLd : HasDerivAt LD (deriv LD 1) 1 := (hLD.1 1).hasDerivAt\n"
    "  have hprod : HasDerivAt (fun s : ℂ => Gf s * LD s) (deriv Gf 1 * LD 1 + Gf 1 * deriv LD 1) 1 :=\n"
    "    hG.hasDerivAt.mul hLd\n"
    "  have hre : ∀ᶠ s : ℂ in 𝓝 1, 0 < s.re :=\n"
    "    Complex.continuous_re.continuousAt.eventually (lt_mem_nhds (by simp : (0 : ℝ) < (1 : ℂ).re))\n"
    "  have hev : Cadence.completed F =ᶠ[𝓝 1] fun s : ℂ => Gf s * LD s := by\n"
    "    filter_upwards [hre] with s hs0\n"
    "    exact hΛL s hs0\n"
    "  have hΛ2 := hprod.congr_of_eventuallyEq hev\n"
    "  have hval := hΛ.unique hΛ2\n"
    "  rw [h0, mul_zero, zero_add] at hval\n"
    "  have hFz := FullBSDQ.Formalizer.PeriodLink.form_eq E A hp F hs f hfa\n"
    "  have hint : (" + INTF + ") = " + INTf + " := by\n"
    "    simp only [hFz]\n"
    "  refine ⟨N, f, hn.pos, hfa, hf1, ?_⟩\n"
    "  rw [← hint, hval]\n"
    "  simp only [hGf, Complex.Gamma_one, mul_one]\n\n"
    "#print axioms LC_L_deriv_integral\n\n"
    "end FullBSDQ.LCRoot\n\n")


def main() -> int:
    spec = {"tag": "LC59a (cowboy ride volley 16; fire with: bash LC/lc_fire.sh --priv LC59a_fullBSD_Q.lean): for a "
                   "curve with L(E,1) = 0, sqrt N/(2 pi) * L'(E,1) = integral of log x * f(i x/sqrt N) over x > 0.",
            "edits": [{"old": A4, "new": THM + A4}]}
    out = os.path.join(HERE, "spec_LC59a.json")
    if os.path.exists(out) and "--force" not in sys.argv:
        raise SystemExit("REFUSED: %s exists (pass --force)" % out)
    json.dump(spec, io.open(out, "w", encoding="utf-8", newline="\n"), ensure_ascii=False, indent=1)
    print("WROTE", os.path.basename(out))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
