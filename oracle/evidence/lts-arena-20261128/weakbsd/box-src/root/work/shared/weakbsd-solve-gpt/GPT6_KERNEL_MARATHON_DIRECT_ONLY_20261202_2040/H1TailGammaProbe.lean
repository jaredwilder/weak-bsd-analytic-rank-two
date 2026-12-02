import Mathlib
open Real Set MeasureTheory
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000

/-- Actual central H1 coefficient-integral majorant primitive,
not an assumed numerical evaluation. -/
theorem true_exp_first_moment_exact {b:ℝ} (hb:0<b) :
  (∫ t in Ioi (0:ℝ), t * Real.exp (-(b*t))) = 1/b^2 := by
  have h := integral_rpow_mul_exp_neg_mul_rpow
    (p:=1) (q:=1) (b:=b) (by norm_num) (by norm_num) hb
  simp only [rpow_one] at h
  simp only [show (- (1+1:ℝ)/1)=(-2:ℝ) by norm_num,
    one_div_one,mul_one] at h
  have hG : Real.Gamma ((1+1:ℝ)/1) = 1 := by norm_num
  rw [hG] at h
  convert h using 1
  · apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    simp only [rpow_one,one_mul]
    ring_nf
  · simp [one_div]

#print axioms true_exp_first_moment_exact
