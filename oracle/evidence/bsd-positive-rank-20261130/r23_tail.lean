
/-- /solve step 18: MONOTONE IN a. I(a) = ∫₁^∞ e^{-ax} log x is antitone on (0,∞), so the irrational c = 2π/√N
is replaced by rational brackets c⁻ ≤ c ≤ c⁺ in the certificate: I(c⁺k) ≤ I(ck) ≤ I(c⁻k). -/
theorem exp_log_integral_antitone {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ x in Ioi (1 : ℝ), exp (-(b * x)) * Real.log x ≤ ∫ x in Ioi (1 : ℝ), exp (-(a * x)) * Real.log x := by
  refine MeasureTheory.setIntegral_mono_on (integrableOn_exp_log (lt_of_lt_of_le ha hab))
    (integrableOn_exp_log ha) measurableSet_Ioi (fun x (hx : 1 < x) => ?_)
  apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg hx.le)
  apply exp_le_exp.mpr
  nlinarith
