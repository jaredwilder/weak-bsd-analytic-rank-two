import E34Fricke
open Complex E34Local2 FearlessUniversalMellin
namespace E34Lower
noncomputable def H := mellin (heat (FearlessSquarefreeCoeff.EnQ 34) (2*Real.pi))
noncomputable def A (s : ℂ) := ((1/136:ℝ):ℂ)^(-s)
theorem scale (s : ℂ) : mellin E34Fricke.F s = A s * H s := by
  unfold E34Fricke.F A H
  simp_rw [div_eq_mul_inv]
  simpa [smul_eq_mul] using mellin_comp_mul_right (heat (FearlessSquarefreeCoeff.EnQ 34) (2*Real.pi)) s (a := (136:ℝ)⁻¹) (by positivity)
theorem H_zero : H 1 = 0 := by
  have h := E34Central.actual_E34_central_zero
  change H 1 * Gnorm (Complex.log (((2*Real.pi:ℝ):ℂ))) 1 = 0 at h
  exact (mul_eq_zero.mp h).resolve_right (Gnorm_one_ne_zero _)
theorem H_deriv_zero : deriv H 1 = 0 := by
  have hA : Differentiable ℂ A := by
    unfold A
    exact differentiable_id.neg.const_cpow (Or.inl (by norm_num))
  have hH : Differentiable ℂ H := true_E34_actual_HasseWeil_heat_Mellin_entire
  have h := (hA 1).hasDerivAt.mul (hH 1).hasDerivAt
  have he : A * H = mellin E34Fricke.F := by funext s; exact (scale s).symm
  rw [he,H_zero,mul_zero,zero_add] at h
  have hh := h.deriv
  rw [E34Fricke.completed_deriv_zero] at hh
  have ha : A 1 ≠ 0 := by unfold A; norm_num [Complex.cpow_neg]
  exact (mul_eq_zero.mp hh.symm).resolve_left ha
theorem L_deriv_zero : deriv actualE34AnalyticL 1 = 0 := by
  have hH : Differentiable ℂ H := true_E34_actual_HasseWeil_heat_Mellin_entire
  have h := (hH 1).hasDerivAt.mul ((Gnorm_differentiable (Complex.log (((2*Real.pi:ℝ):ℂ)))) 1).hasDerivAt
  rw [H_zero,H_deriv_zero,zero_mul,zero_mul,add_zero] at h
  exact h.deriv
theorem analytic_rank_ge_two : (2:ℕ∞) ≤ analyticOrderAt actualE34AnalyticL 1 := by
  have ha := true_E34_actual_HasseWeil_has_analytic_continuation.1 1
  apply (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (n:=2) ha).2
  intro i hi
  interval_cases i
  · rw [iteratedDeriv_zero,E34Central.actual_E34_central_zero]
  · rw [iteratedDeriv_one,L_deriv_zero]
#print axioms H_deriv_zero
#print axioms L_deriv_zero
#print axioms analytic_rank_ge_two
end E34Lower
