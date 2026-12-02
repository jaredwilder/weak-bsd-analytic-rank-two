import ToyEulerCentral
import Mathlib
/-!
SOLVE campaign: explicit analytic negative control. For EVERY r>0,
the exponential Dirichlet polynomial (1 - 2^(1-s))^r has a zero of
order r at s=1, yet is nonvanishing throughout Re(s)>=4.
This is NOT an elliptic L-function and NOT a disproof of BSD.
-/
namespace GPT6Campaign3
open Complex

private theorem toy_factor_norm_exp_lt_one
    (s : ℂ) (hs : (4 : ℝ) ≤ s.re) :
    ‖Complex.exp ((1-s)*(Real.log 2:ℂ))‖ < 1 := by
  rw [Complex.norm_exp, Real.exp_lt_one_iff]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have he : ((1-s)*(Real.log 2:ℂ)).re = (1-s.re)*Real.log 2 := by
    have hr : ((Real.log 2 : ℝ) : ℂ).re = Real.log 2 := Complex.ofReal_re _
    have hi : ((Real.log 2 : ℝ) : ℂ).im = 0 := Complex.ofReal_im _
    rw [Complex.mul_re, hr, hi]
    simp [Complex.sub_re]
  rw [he]
  have hneg : 1 - s.re < 0 := by linarith
  exact mul_neg_of_neg_of_pos hneg hlog

theorem toy_factor_nonzero_right
    (s : ℂ) (hs : (4 : ℝ) ≤ s.re) :
    1 - Complex.exp ((1-s)*(Real.log 2:ℂ)) ≠ 0 := by
  intro h
  have he : Complex.exp ((1-s)*(Real.log 2:ℂ)) = 1 := by
    exact sub_eq_zero.mp (neg_eq_zero.mp (by simpa only [neg_sub] using h))
  have hlt := toy_factor_norm_exp_lt_one s hs
  rw [he] at hlt
  norm_num at hlt

theorem toy_any_order_still_zero_free_right
    (r : ℕ) (s : ℂ) (hs : (4:ℝ) ≤ s.re) :
    (1 - Complex.exp ((1-s)*(Real.log 2:ℂ)))^r ≠ 0 := by
  exact pow_ne_zero r (toy_factor_nonzero_right s hs)

#print axioms toy_factor_nonzero_right
#print axioms toy_any_order_still_zero_free_right
end GPT6Campaign3
