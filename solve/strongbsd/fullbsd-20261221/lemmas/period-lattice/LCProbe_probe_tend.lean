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

/-- LC13: the tail of an integrable function goes to 0: ∫ over (y, ∞) → 0 as y → ∞. For the period integrand this
is F(∞) = 0, the value of the tail integral at the pole of the torus coordinate. -/
theorem tail_tendsto_zero (f : ℝ → ℝ) (a : ℝ) (hf : MeasureTheory.IntegrableOn f (Set.Ioi a)) :
    Filter.Tendsto (fun y : ℝ => ∫ t in Set.Ioi y, f t) Filter.atTop (nhds 0) := by
  have h1 := MeasureTheory.intervalIntegral_tendsto_integral_Ioi a hf Filter.tendsto_id
  have h2 : Filter.Tendsto (fun y : ℝ => (∫ t in Set.Ioi a, f t) - ∫ t in a..y, f t) Filter.atTop
      (nhds ((∫ t in Set.Ioi a, f t) - ∫ t in Set.Ioi a, f t)) := tendsto_const_nhds.sub h1
  rw [sub_self] at h2
  refine h2.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop a] with y hy
  have h3 := intervalIntegral.integral_Ioi_sub_Ioi hf hy
  linarith

end FullBSDQ.LC

#print axioms FullBSDQ.LC.tail_tendsto_zero

