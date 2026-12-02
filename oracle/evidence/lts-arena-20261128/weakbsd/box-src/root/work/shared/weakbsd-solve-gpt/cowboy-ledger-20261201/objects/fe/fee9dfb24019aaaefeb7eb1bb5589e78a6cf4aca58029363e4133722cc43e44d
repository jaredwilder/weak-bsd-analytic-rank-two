import Mathlib
open Real intervalIntegral

/-! /solve step 13 (/kbk rapid r1): the closed form the mesh certificate needs:
∫_u^v e^{-ax} dx = (e^{-au} - e^{-av})/a. With bracket_exp_log (t3_r17) every head term of T_n is bounded
by exp at mesh points times log at mesh points. -/

theorem integral_exp_neg_mul (a u v : ℝ) (ha : a ≠ 0) :
    ∫ x in u..v, exp (-(a * x)) = (exp (-(a * u)) - exp (-(a * v))) / a := by
  have h := intervalIntegral.integral_comp_mul_left (fun y => exp y) (c := -a) (a := u) (b := v) (neg_ne_zero.mpr ha)
  have h2 : (fun x => exp (-(a * x))) = fun x => exp (-a * x) := by ext x; ring_nf
  rw [h2, h, integral_exp]
  simp only [smul_eq_mul, neg_mul, mul_neg]
  field_simp
  ring
