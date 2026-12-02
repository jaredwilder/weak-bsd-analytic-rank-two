import ActualE2605H1FullSeriesIdentity
/-! CERTIFIED ERROR around the true E2605 FIRST DERIVATIVE, not
an arbitrary heat function, using exact actual Fourier coefficients.
This is the direct finite reduction of H1=0. The finite sum is NOT
asserted to vanish or be an algebraic multiple, and an arbitrarily
small error alone is not an exact vanishing proof. -/
namespace ExactE2605H1Tail
open Real Set MeasureTheory FearlessSquarefreeAnalytic
set_option maxHeartbeats 15000000
set_option maxRecDepth 20000

noncomputable def certifiedPartialFirstMoment (K:ℕ):ℝ :=
  ∑ k∈Finset.range K, a k*coefficientIntegral k

/-- The ORIGINAL analytic first moment differs from its first K TRUE
Hasse-Weil Fourier coefficient integrals by at most a closed-form
exponential tail. No numerical or unproved coefficient assumption. -/
theorem true_E2605_first_moment_CERTIFIED_truncation (K:ℕ) :
  |FearlessExplicitClose.H 1 - certifiedPartialFirstMoment K| ≤
     100 * geometricRatio^(K+1)/
      (FearlessExplicit2605.C^2*(1-geometricRatio)) := by
  have hsum : Summable (fun k:ℕ => a k*coefficientIntegral k) := by
    have hh := hasSum_integral_of_summable_integral_norm
      (F:=term) (fun k => (term_integrable k).integrable)
      terms_norm_integrals_summable
    have hx : (fun k:ℕ => a k*coefficientIntegral k) =
        fun k:ℕ => ∫ t in Ioi (1:ℝ), term k t := by
      funext k
      exact (term_integral k).symm
    rw [hx]
    exact hh.summable
  have hsplit := hsum.sum_add_tsum_nat_add K
  have hrest : FearlessExplicitClose.H 1 - certifiedPartialFirstMoment K =
       ∑'j:ℕ, a (j+K)*coefficientIntegral (j+K) := by
    rw [true_E2605_first_moment_equals_integrated_coefficient_series]
    unfold certifiedPartialFirstMoment
    linarith [hsplit]
  rw [hrest]
  exact true_E2605_untruncated_first_moment_integrated_tail_bound K

#print axioms true_E2605_first_moment_CERTIFIED_truncation
end ExactE2605H1Tail
