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

/-- LC10: the tail of an improper integral is differentiable in its lower end: for f integrable on (a, ∞) and
continuous at x > a, the function y ↦ ∫ t in (y, ∞), f t has derivative -f x at x. Applied to the curve's period
integrand this is F'(x) = -1/√Ψ₂Sq(x) for F(x) = ∫ from x to ∞. -/
theorem tail_deriv (f : ℝ → ℝ) (a x : ℝ) (hf : MeasureTheory.IntegrableOn f (Set.Ioi a)) (hx : a < x)
    (hc : ContinuousAt f x) (hm : StronglyMeasurableAtFilter f (nhds x)) :
    HasDerivAt (fun y : ℝ => ∫ t in Set.Ioi y, f t) (-f x) x := by
  have key : (fun y : ℝ => ∫ t in Set.Ioi y, f t) =ᶠ[nhds x]
      (fun y : ℝ => (∫ t in y..(x + 1), f t) + ∫ t in Set.Ioi (x + 1), f t) := by
    filter_upwards [Ioo_mem_nhds hx (lt_add_one x)] with y hy
    have hy' : MeasureTheory.IntegrableOn f (Set.Ioi y) := hf.mono_set (Set.Ioi_subset_Ioi hy.1.le)
    have h := intervalIntegral.integral_Ioi_sub_Ioi hy' hy.2.le
    linarith
  have hint : IntervalIntegrable f MeasureTheory.volume x (x + 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mpr
      (hf.mono_set (fun t ht => (lt_trans hx ht.1 : a < t)))
  have hd := intervalIntegral.integral_hasDerivAt_left hint hm hc
  have hd2 := hd.add_const (∫ t in Set.Ioi (x + 1), f t)
  exact hd2.congr_of_eventuallyEq key

end FullBSDQ.LC

#print axioms FullBSDQ.LC.tail_deriv

