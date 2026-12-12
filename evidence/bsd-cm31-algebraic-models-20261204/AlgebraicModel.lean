import ActualCM
/-! Genuine algebraic models of the three CM source tori after rescaling. -/
namespace BSDCM
open Complex PeriodPair
noncomputable section
set_option maxHeartbeats 8000000
theorem rat_int (q:ℚ) : IsIntegral ℚ (q:ℂ) := isIntegral_algebraMap
theorem scale_to_algebraic (L:PeriodPair) (hj:IsAlgebraic ℚ (j L)) :
    ∃ α:ℂ,α≠0 ∧ IsAlgebraic ℚ (α^4*L.g₂) ∧ IsAlgebraic ℚ (α^6*L.g₃) ∧
      (α^4*L.g₂)^3-27*(α^6*L.g₃)^2≠0 := by
  by_cases hg:L.g₂=0
  · have h3 : L.g₃≠0 := by intro h; exact disc_ne L (by simp [hg,h])
    obtain ⟨α,hα⟩:=IsAlgClosed.exists_pow_nat_eq (1/L.g₃) (n:=6) (by decide)
    have hα' := (eq_div_iff h3).mp hα
    have hn : α≠0 := by intro he; simp [he] at hα'
    refine ⟨α,hn,?_,?_,?_⟩
    · rw [hg,mul_zero]; simpa using (rat_int 0).isAlgebraic
    · rw [hα']; simpa using (rat_int 1).isAlgebraic
    · rw [hα',hg,mul_zero]; norm_num
  · obtain ⟨α,hα⟩:=IsAlgClosed.exists_pow_nat_eq (1/L.g₂) (n:=4) (by decide)
    have hα' := (eq_div_iff hg).mp hα
    have hn : α≠0 := by intro he; simp [he] at hα'
    have hJ : j L≠0 := div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hg)) (disc_ne L)
    have h12 : α^12*L.g₂^3=1 := by
      have h := congrArg (fun z:ℂ=>z^3) hα'
      simpa only [mul_pow,←pow_mul,one_pow] using h
    have he : (α^6*L.g₃)^2=(1-1728*(j L)⁻¹)*(27:ℂ)⁻¹ := by
      have H : (α^6*L.g₃)^2=L.g₃^2/L.g₂^3 := by
        rw [mul_pow,←pow_mul]
        apply (eq_div_iff (pow_ne_zero _ hg)).mpr
        linear_combination L.g₃^2*(h12)
      rw [H]
      unfold j
      rw [inv_div]
      field_simp [hg,disc_ne L]
      <;> ring
    have hI : IsIntegral ℚ ((1-1728*(j L)⁻¹)*(27:ℂ)⁻¹) :=
      by simpa using ((rat_int 1).sub ((rat_int 1728).mul hj.inv.isIntegral)).mul ((rat_int 27).isAlgebraic.inv.isIntegral)
    have h3 := IsIntegral.of_pow (by decide : 0<(2:ℕ)) (he ▸ hI)
    refine ⟨α,hn,?_,h3.isAlgebraic,?_⟩
    · rw [hα']; simpa using (rat_int 1).isAlgebraic
    · have h : (α^4*L.g₂)^3-27*(α^6*L.g₃)^2=α^12*(L.g₂^3-27*L.g₃^2) := by ring
      rw [h]
      exact mul_ne_zero (pow_ne_zero _ hn) (disc_ne L)
theorem actual_algebraic_model (i:Fin 3) :
    ∃ α:ℂ,α≠0 ∧ IsAlgebraic ℚ (α^4*(actual i).g₂) ∧ IsAlgebraic ℚ (α^6*(actual i).g₃) ∧
      (α^4*(actual i).g₂)^3-27*(α^6*(actual i).g₃)^2≠0 :=
  scale_to_algebraic _ (all_actual_CM_j_algebraic i)
#print axioms scale_to_algebraic
#print axioms actual_algebraic_model
end
end BSDCM
