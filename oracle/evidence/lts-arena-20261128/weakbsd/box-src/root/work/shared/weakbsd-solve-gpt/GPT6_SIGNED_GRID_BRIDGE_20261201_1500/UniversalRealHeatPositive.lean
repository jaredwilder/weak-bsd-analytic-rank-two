import GenericHeatPositive
import FearlessGlobal
/-!
NEW unconditional all-rational-curves REAL analytic positivity theorem:
for EVERY rational Weierstrass model E and real c,t with c*t>=64,
the entire genuine real Euler-coefficient heat sum is strictly positive.
It uses only actual multiplicative LFunction coefficients and their
kernel-checked n^2 growth bound, NOT a Fricke functional equation,
modularity, GZK, or any BSD rank assumption.
-/
namespace GPT6SignedBridge

private theorem q_small_of_large_product (c t : ℝ) (hct : 64 ≤ c*t) :
    FearlessSeriesBracket.q c t ≤ (1/1000:ℝ) := by
  let x : ℝ := c*t
  have hx : (64:ℝ) ≤ x := hct
  have hfirst : 1+x/2 ≤ Real.exp (x/2) := by
    simpa only [add_comm] using Real.add_one_le_exp (x/2)
  have hpos : (0:ℝ) ≤ 1+x/2 := by linarith
  have hsquare : (1+x/2)^2 ≤ (Real.exp (x/2))^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hfirst)
      (add_nonneg hpos (Real.exp_pos (x/2)).le)]
  have hlarge : (1000:ℝ) ≤ (1+x/2)^2 := by nlinarith
  have heq : (Real.exp (x/2))^2 = Real.exp x := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hex : (1000:ℝ) ≤ Real.exp x := by linarith
  have hexpos : 0 < Real.exp x := Real.exp_pos x
  have hinv : 1/Real.exp x ≤ (1/1000:ℝ) := by
    apply (div_le_iff₀ hexpos).mpr
    nlinarith
  change Real.exp (-(c*t)) ≤ (1/1000:ℝ)
  rw [show c*t=x from rfl, Real.exp_neg]
  simpa only [one_div] using hinv

/-- Entire, genuine rational elliptic L-function coefficient heat
series has a positive REAL value for all c*t>=64. The actual
LFunction here is the original WeierstrassCurve.LFunction. -/
theorem every_rational_elliptic_real_heat_positive_far_out
    (E : WeierstrassCurve ℚ) (c t : ℝ) (hct : 64 ≤ c*t) :
    0 < FearlessSeriesBracket.series
      (fun k : ℕ => ((E.LFunction (k+1)):ℝ)) c t := by
  have hCoeffs : ∀ k : ℕ,
      |((E.LFunction (k+1)):ℝ)| ≤ ((k:ℝ)+1)^2 := by
    intro k
    simpa only [Nat.cast_add, Nat.cast_one] using
      FearlessGlobal.elliptic_coefficient_bound E (k+1)
  have hOne : ((E.LFunction (0+1)):ℝ) = 1 := by
    norm_num
    exact_mod_cast (WeierstrassCurve.LFunction_isMultiplicative E).map_one
  exact any_quadratic_bounded_real_heat_positive_for_small_q
    (fun k : ℕ => ((E.LFunction (k+1)):ℝ)) hCoeffs hOne c t
    (Real.exp_pos _) (q_small_of_large_product c t hct)

#print axioms every_rational_elliptic_real_heat_positive_far_out
end GPT6SignedBridge
