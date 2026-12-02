import FormalConjectures.Millennium.BSD
/-! /solve step 8 (/thinkbigger): discharging the summability hypothesis of cmKernel_mellin. Rung 1: pointwise
domination |y| / (x²+y²)^σ ≤ (x²+y²)^(1/2-σ). -/
#check @EisensteinSeries.summable_one_div_norm_rpow

theorem cm_term_le (x y σ : ℝ) (h : x ^ 2 + y ^ 2 ≠ 0) :
    |y| / (x ^ 2 + y ^ 2) ^ σ ≤ (x ^ 2 + y ^ 2) ^ ((1 : ℝ) / 2 - σ) := by
  have hp : 0 < x ^ 2 + y ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h)
  have hy : |y| ≤ (x ^ 2 + y ^ 2) ^ ((1 : ℝ) / 2) := by
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg x])
  rw [Real.rpow_sub hp, div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right hy (inv_nonneg.mpr (by positivity))
