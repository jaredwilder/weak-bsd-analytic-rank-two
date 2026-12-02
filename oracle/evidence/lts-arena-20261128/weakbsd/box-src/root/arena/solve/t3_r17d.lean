import Mathlib
open Real MeasureTheory Set intervalIntegral

/-! /solve step 12 (/thinkbigger): THE REFINABLE BRACKET for the head integrals of T_n. On any [u,v] ⊂ [1,∞):
log u · (e^{-au} - e^{-av})/a ≤ ∫_u^v e^{-ax} log x dx ≤ log v · (e^{-au} - e^{-av})/a. A mesh makes the
kernel certificate for T_n ≠ 0 as tight as needed, using only exp and log at mesh points. -/

theorem integral_exp_neg (a u v : ℝ) (ha : a ≠ 0) :
    ∫ x in u..v, exp (-(a * x)) = (exp (-(a * u)) - exp (-(a * v))) / a := by
  have h : ∀ x ∈ uIcc u v, HasDerivAt (fun x => -exp (-(a * x)) / a) (exp (-(a * x))) x := by
    intro x _
    have := ((hasDerivAt_id x).const_mul a).neg.exp.neg.div_const a
    convert this using 1
    trace_state
    sorry
  rw [integral_eq_sub_of_hasDerivAt h ((by fun_prop : Continuous fun x => exp (-(a * x))).intervalIntegrable u v)]
  ring

theorem bracket_exp_log {a u v : ℝ} (ha : 0 < a) (hu : 1 ≤ u) (huv : u ≤ v) :
    Real.log u * ((exp (-(a * u)) - exp (-(a * v))) / a) ≤ ∫ x in u..v, exp (-(a * x)) * Real.log x ∧
    ∫ x in u..v, exp (-(a * x)) * Real.log x ≤ Real.log v * ((exp (-(a * u)) - exp (-(a * v))) / a) := by
  have hcont : ContinuousOn (fun x => exp (-(a * x)) * Real.log x) (uIcc u v) :=
    (by fun_prop : Continuous fun x => exp (-(a * x))).continuousOn.mul
      (Real.continuousOn_log.mono (fun x hx => by
        rw [uIcc_of_le huv] at hx; simp; linarith [hx.1]))
  have hI : IntervalIntegrable (fun x => exp (-(a * x)) * Real.log x) volume u v := hcont.intervalIntegrable
  have hE : IntervalIntegrable (fun x => exp (-(a * x))) volume u v :=
    (by fun_prop : Continuous fun x => exp (-(a * x))).intervalIntegrable u v
  rw [← integral_exp_neg a u v ha.ne', ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  constructor
  · refine intervalIntegral.integral_mono_on huv (hE.const_mul _) hI (fun x hx => ?_)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) hx.1) (exp_pos _).le
  · refine intervalIntegral.integral_mono_on huv hI (hE.const_mul _) (fun x hx => ?_)
    rw [mul_comm (Real.log v)]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith [hx.1]) hx.2) (exp_pos _).le
