module
public import Mathlib
public import OAI.NumberTheory.BSD.WeakBSD
public import OAI.NumberTheory.ShaFiniteness.Comparator
public import TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.FinitelyGenerated
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.KernelCard
public import OAI.NumberTheory.EllipticRank.Main
public import OAI.NumberTheory.RankCircuits.Analytic.HW.Radial
public import OAI.NumberTheory.BSD.RADCOM.EC.Local.Frob
public import OAI.NumberTheory.Transcendence.Modularity.GalEC.Complete
public import OAI.NumberTheory.Transcendence.Arith.Prime.Chebotarev
public import OAI.NumberTheory.Transcendence.Modularity.GalEC.GoodProof
public import OAI.NumberTheory.Transcendence.Modularity.GalEC.Pair
public import OAI.NumberTheory.Transcendence.Modularity.Switch.Bridge
public import OAI.NumberTheory.Transcendence.Modularity.EC.TateEquation
public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.WeightedProof
public import OAI.NumberTheory.Transcendence.Proofs.ZetaAndCurvePeriods
public import OAI.NumberTheory.RankCircuits.LT.Coda
public import OAI.NumberTheory.Transcendence.Proofs.PeriodComparisonEstimates
public import OAI.NumberTheory.Transcendence.MixedTate.Modular.Detection
public import OAI.NumberTheory.Transcendence.MixedTate.Modular.Galois
public import OAI.NumberTheory.Transcendence.Proofs.PeriodComparisonEstimates
public import OAI.NumberTheory.Transcendence.Proofs.ComparisonAndMotives
public import OAI.NumberTheory.ShaFiniteness.Green.Galois
public import OAI.NumberTheory.Transcendence.MixedTate.Modular.Calibration
public import OAI.NumberTheory.Transcendence.Proofs.GeometricPeriodFields
import all OAI.NumberTheory.BSD.WeakBSD

noncomputable section

namespace WeierstrassCurve

section Real
variable (W : WeierstrassCurve ℝ)
def realPeriodIntegrand (x : ℝ) : ℝ := (√(W.Ψ₂Sq.eval x))⁻¹
def realPeriod : ℝ := 2 * ∫ x, W.realPeriodIntegrand x
end Real

end WeierstrassCurve

namespace FullBSDQ.LC

/-- LC13: the torus coordinate has a double pole with leading coefficient exactly 1 at the origin:
X(s) = 1/s² + (u² ℘₀(u s) + r), where ℘₀ is the Weierstrass function with its pole term removed. -/
theorem torus_pole (C : WeierstrassCurve ℚ) (τ : UpperHalfPlane)
    (hCE : (C.map (algebraMap ℚ ℂ)).IsElliptic)
    (σ : (OAI.NumberTheory.Transcendence.Modularity.EC.Short τ).Iso (@OAI.NumberTheory.Transcendence.Modularity.EC.mk ℂ _ (C.map (algebraMap ℚ ℂ)) hCE)) (s : ℂ) (hs : s ≠ 0) :
    ((σ.c.u : ℂˣ) : ℂ) ^ 2 * (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ).weierstrassP (((σ.c.u : ℂˣ) : ℂ) * s) + σ.c.r =
      1 / s ^ 2 + (((σ.c.u : ℂˣ) : ℂ) ^ 2 * (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ).weierstrassPExcept 0 (((σ.c.u : ℂˣ) : ℂ) * s) + σ.c.r) := by
  have hu : ((σ.c.u : ℂˣ) : ℂ) ≠ 0 := Units.ne_zero _
  rw [OAI.NumberTheory.Transcendence.MixedTate.Elliptic.expand_X]
  field_simp
  ring

/-- LC17: the torus coordinate runs to +∞ at the pole: Re X(t) → +∞ as t → 0 from the right. -/
theorem torus_tendsto_atTop (C : WeierstrassCurve ℚ) (τ : UpperHalfPlane)
    (hCE : (C.map (algebraMap ℚ ℂ)).IsElliptic)
    (σ : (OAI.NumberTheory.Transcendence.Modularity.EC.Short τ).Iso (@OAI.NumberTheory.Transcendence.Modularity.EC.mk ℂ _ (C.map (algebraMap ℚ ℂ)) hCE)) :
    Filter.Tendsto (fun t : ℝ => (((σ.c.u : ℂˣ) : ℂ) ^ 2 * (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ).weierstrassP (((σ.c.u : ℂˣ) : ℂ) * (t : ℂ)) + σ.c.r).re) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  have hA : AnalyticAt ℂ ((OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ).weierstrassPExcept 0) 0 :=
    PeriodPair.analyticAt_weierstrassPExcept _ 0
  have hc : ContinuousAt (fun z : ℂ => (((σ.c.u : ℂˣ) : ℂ) ^ 2 * (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ).weierstrassPExcept 0 (((σ.c.u : ℂˣ) : ℂ) * z) + σ.c.r)) 0 := by
    have h1 : ContinuousAt (fun z : ℂ => ((σ.c.u : ℂˣ) : ℂ) * z) 0 := (continuous_const.mul continuous_id).continuousAt
    have h2 : ContinuousAt ((OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ).weierstrassPExcept 0) (((σ.c.u : ℂˣ) : ℂ) * 0) := by
      rw [mul_zero]; exact hA.continuousAt
    exact (continuousAt_const.mul (h2.comp h1)).add continuousAt_const
  have hRt : Filter.Tendsto (fun t : ℝ => (((σ.c.u : ℂˣ) : ℂ) ^ 2 * (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ).weierstrassPExcept 0 (((σ.c.u : ℂˣ) : ℂ) * (t : ℂ)) + σ.c.r).re) (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((fun z : ℂ => (((σ.c.u : ℂˣ) : ℂ) ^ 2 * (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.stdPair τ).weierstrassPExcept 0 (((σ.c.u : ℂˣ) : ℂ) * z) + σ.c.r)) 0).re) := by
    have h := (Complex.continuous_re.continuousAt.comp hc).tendsto
    have h2 : Filter.Tendsto (fun t : ℝ => (t : ℂ)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (0 : ℂ)) := by
      have h3 := (Complex.continuous_ofReal.tendsto (0 : ℝ)).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      simpa using h3
    exact h.comp h2
  have hinv : Filter.Tendsto (fun t : ℝ => (t ^ 2)⁻¹) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
    have h0 : Filter.Tendsto (fun t : ℝ => t ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have h4 : Filter.Tendsto (fun t : ℝ => t ^ 2) (nhds 0) (nhds (0 ^ 2)) := (continuous_pow 2).tendsto 0
        simpa using h4.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact pow_pos ht 2
    first
      | exact tendsto_inv_nhdsGT_zero.comp h0
      | exact tendsto_inv_zero_atTop.comp h0
  have hsum := hinv.atTop_add hRt
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt ht)
  have e1 : (1 : ℂ) / (t : ℂ) ^ 2 = (((t ^ 2)⁻¹ : ℝ) : ℂ) := by push_cast; rw [one_div]
  rw [torus_pole C τ hCE σ (t : ℂ) ht0, e1]
  simp only [Complex.add_re, Complex.ofReal_re]

end FullBSDQ.LC

#print axioms FullBSDQ.LC.torus_tendsto_atTop

