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

/-- LC11: for the curve's own period integrand the tail integral F(y) = ∫ over (y, ∞) is differentiable at every x
where the 2-torsion cubic is positive, with F'(x) = -1/√Ψ₂Sq(x). -/
theorem integrand_tail_deriv (W : WeierstrassCurve ℝ) (hint : MeasureTheory.Integrable W.realPeriodIntegrand)
    (x : ℝ) (hx : 0 < W.Ψ₂Sq.eval x) :
    HasDerivAt (fun y : ℝ => ∫ t in Set.Ioi y, W.realPeriodIntegrand t) (-(W.realPeriodIntegrand x)) x := by
  have hc : ContinuousAt W.realPeriodIntegrand x := by
    unfold WeierstrassCurve.realPeriodIntegrand
    exact ContinuousAt.inv₀ ((Real.continuous_sqrt.continuousAt).comp (W.Ψ₂Sq.continuous.continuousAt))
      (Real.sqrt_ne_zero'.mpr hx)
  have hmeas : Measurable W.realPeriodIntegrand := by
    unfold WeierstrassCurve.realPeriodIntegrand
    exact (Real.continuous_sqrt.measurable.comp W.Ψ₂Sq.continuous.measurable).inv
  exact tail_deriv _ (x - 1) x hint.integrableOn (by linarith) hc
    hmeas.stronglyMeasurable.stronglyMeasurableAtFilter

/-- LC12: the tail integral carried along a real solution of the period equation has derivative exactly 1.
If Xr is differentiable at s with derivative d < 0, d² = Ψ₂Sq(Xr s) and Ψ₂Sq(Xr s) > 0, then
t ↦ ∫ over (Xr t, ∞) of the period integrand has derivative 1 at s. -/
theorem tail_along (W : WeierstrassCurve ℝ) (hint : MeasureTheory.Integrable W.realPeriodIntegrand)
    (Xr : ℝ → ℝ) (s d : ℝ) (hX : HasDerivAt Xr d s) (hpos : 0 < W.Ψ₂Sq.eval (Xr s))
    (hd : d ^ 2 = W.Ψ₂Sq.eval (Xr s)) (hneg : d < 0) :
    HasDerivAt (fun t : ℝ => ∫ u in Set.Ioi (Xr t), W.realPeriodIntegrand u) 1 s := by
  have h := (integrand_tail_deriv W hint (Xr s) hpos).comp s hX
  have hval : -(W.realPeriodIntegrand (Xr s)) * d = 1 := by
    unfold WeierstrassCurve.realPeriodIntegrand
    rw [← hd, Real.sqrt_sq_eq_abs, abs_of_neg hneg, inv_neg, neg_neg, inv_mul_cancel₀ hneg.ne]
  exact h.congr_deriv hval

/-- LC12: the period integral between two points of a real decreasing solution of the period equation equals the
distance between their parameters: on an open interval where Xr' < 0, Xr'² = Ψ₂Sq(Xr) and Ψ₂Sq(Xr) > 0,
(∫ over (Xr y, ∞)) - (∫ over (Xr x, ∞)) = y - x. -/
theorem tail_length (W : WeierstrassCurve ℝ) (hint : MeasureTheory.Integrable W.realPeriodIntegrand)
    (Xr d : ℝ → ℝ) (a b : ℝ)
    (hcond : ∀ t ∈ Set.Ioo a b, HasDerivAt Xr (d t) t ∧ 0 < W.Ψ₂Sq.eval (Xr t) ∧
      (d t) ^ 2 = W.Ψ₂Sq.eval (Xr t) ∧ d t < 0)
    (x y : ℝ) (hx : x ∈ Set.Ioo a b) (hy : y ∈ Set.Ioo a b) :
    (∫ u in Set.Ioi (Xr y), W.realPeriodIntegrand u) - (∫ u in Set.Ioi (Xr x), W.realPeriodIntegrand u) =
      y - x := by
  have hG : ∀ t ∈ Set.Ioo a b,
      HasDerivAt (fun t : ℝ => (∫ u in Set.Ioi (Xr t), W.realPeriodIntegrand u) - t) 0 t := by
    intro t ht
    obtain ⟨h1, h2, h3, h4⟩ := hcond t ht
    have h0 : HasDerivAt (fun t : ℝ => (∫ u in Set.Ioi (Xr t), W.realPeriodIntegrand u) - t) (1 - 1) t :=
      (tail_along W hint Xr t (d t) h1 h2 h3 h4).sub (hasDerivAt_id' t)
    simpa using h0
  have hconst := IsOpen.is_const_of_deriv_eq_zero isOpen_Ioo isPreconnected_Ioo
    (fun t ht => (hG t ht).differentiableAt.differentiableWithinAt) (fun t ht => (hG t ht).deriv) hx hy
  have hconst' : (∫ u in Set.Ioi (Xr x), W.realPeriodIntegrand u) - x =
      (∫ u in Set.Ioi (Xr y), W.realPeriodIntegrand u) - y := hconst
  linarith

end FullBSDQ.LC

#print axioms FullBSDQ.LC.tail_along
#print axioms FullBSDQ.LC.tail_length

