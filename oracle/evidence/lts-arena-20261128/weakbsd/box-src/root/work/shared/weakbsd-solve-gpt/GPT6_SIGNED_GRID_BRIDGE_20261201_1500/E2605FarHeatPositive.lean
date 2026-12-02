import E2605QSmall
/-!
NEW UNCONDITIONAL ACTUAL E2605 REAL ANALYTIC RESULT:
the ENTIRE infinite elliptic heat Fourier series is strictly positive
for EVERY real t >= 200000. Uses the kernel-checked original rational
self-dual scale, first genuine elliptic coefficient a1=1, and the
rigorous quadratic-growth bound for ALL remaining coefficients.
No GZK, modularity assumption, numerical quadrature or sorry.
-/
namespace GPT6SignedBridge
open FearlessSeriesBracket GPT6CloseActualEuler GPT6FixedPoint GPT6CloseGrid

theorem E2605_entire_infinite_heat_positive_far_out
    (t : ℝ) (ht : 200000 ≤ t) :
    0 < FearlessExplicit2605.F t := by
  let r : ℝ := FearlessSeriesBracket.q FearlessExplicit2605.C t
  have ht0 : 0 < t := by linarith
  have hr0 : 0 < r := Real.exp_pos _
  have hrsmall : r ≤ (1/1000:ℝ) :=
    E2605_q_small_far_out t ht
  have htailbound := quadratic_tail_lt_q_of_small_q r hr0 hrsmall
  have hcoef : eCoeffs 0 = 1 := by
    change ((FearlessSquarefreeAnalytic.W 2605).LFunction 1:ℝ) = 1
    exact_mod_cast E2605_coefficient_1
  have hprefix : (∑ n ∈ selected 1,
      approx a FearlessExplicit2605.C t n) = r := by
    rw [finite_prefix_matches 1 t]
    simp only [Finset.sum_range_one, Nat.zero_add, pow_one]
    change eCoeffs 0 * r = r
    rw [hcoef]
    ring
  have htail := actual_E2605_Fourier_tail 1 t ht0
  rw [hprefix] at htail
  have hle : -(FearlessSeriesBracket.tail r 2) ≤
      FearlessExplicit2605.F t-r := by
    simpa only [r] using (abs_le.mp htail).1
  linarith

#print axioms E2605_entire_infinite_heat_positive_far_out
end GPT6SignedBridge
