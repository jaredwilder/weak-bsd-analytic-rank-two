import Mathlib
/-!
SOLVE campaign: a genuinely Dirichlet-shaped exponential polynomial can
have arbitrary central analytic order while retaining a normalized
leading coefficient and far-right limit one. This shows explicit
zero-free right half-planes, by themselves, do not predict central rank.
Not an elliptic L-function; NOT a counterexample to BSD.
-/
namespace GPT6Campaign3
open Complex

private lemma log_two_complex_ne_zero : ((Real.log 2 : ℝ):ℂ) ≠ 0 := by
  exact Complex.ofReal_ne_zero.mpr
    (Real.log_ne_zero.mpr ⟨by norm_num, by norm_num, by norm_num⟩)

private theorem toy_factor_simple_zero :
    analyticOrderAt (fun z : ℂ =>
      1 - Complex.exp ((1 - z) * (Real.log 2 : ℂ))) 1 = 1 := by
  let c : ℂ := (Real.log 2 : ℂ)
  let F : ℂ → ℂ := fun z => 1 - Complex.exp ((1-z)*c)
  have han : AnalyticAt ℂ F 1 := by dsimp [F]; fun_prop
  have hzero : F 1 = 0 := by simp [F]
  have hinner : HasDerivAt (fun z : ℂ => (1-z)*c) ((-1)*c) 1 :=
    ((hasDerivAt_id (1:ℂ)).const_sub 1).mul_const c
  have hexp : HasDerivAt
      (fun z : ℂ => Complex.exp ((1-z)*c)) ((-1)*c) 1 := by
    simpa only [Function.comp_def, sub_self, zero_mul, Complex.exp_zero,
      one_mul] using
      (Complex.hasDerivAt_exp ((1-(1:ℂ))*c)).comp 1 hinner
  have hderiv : HasDerivAt F c 1 := by
    simpa only [F, neg_mul, neg_neg, one_mul] using
      (hexp.const_sub 1)
  have hnonzero : deriv F 1 ≠ 0 := by
    rw [hderiv.deriv]
    exact log_two_complex_ne_zero
  have horder := han.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hzero hnonzero
  exact horder

theorem normalized_exponential_dirichlet_model_any_center_order (r : ℕ) :
    analyticOrderAt
      (fun z : ℂ =>
        (1 - Complex.exp ((1-z)*(Real.log 2 : ℂ)))^r) 1 = r := by
  have hf : AnalyticAt ℂ
      (fun z : ℂ => 1 - Complex.exp ((1-z)*(Real.log 2 : ℂ))) 1 := by
    fun_prop
  have h := analyticOrderAt_pow hf r
  rw [toy_factor_simple_zero] at h
  rw [Pi.pow_def] at h
  simpa only [nsmul_eq_mul, mul_one] using h

#print axioms toy_factor_simple_zero
#print axioms normalized_exponential_dirichlet_model_any_center_order
end GPT6Campaign3
