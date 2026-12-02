import GPTConsolidatedNormalization

/-! Finite Euler corrections can preserve the central order even when the
uncompleted global continuation is only meromorphic. -/
namespace Campaign2
open Complex Filter
open scoped Topology

theorem finite_correction_order (M : ℂ → ℂ) (S : Finset ℕ)
    (P Q : ℕ → ℂ → ℂ)
    (hP : ∀ i ∈ S, AnalyticAt ℂ (P i) 1)
    (hQ : ∀ i ∈ S, AnalyticAt ℂ (Q i) 1)
    (hP0 : ∀ i ∈ S, P i 1 ≠ 0)
    (hQ0 : ∀ i ∈ S, Q i 1 ≠ 0) :
    meromorphicOrderAt ((fun z ↦ (∏ i ∈ S, P i z) / (∏ i ∈ S, Q i z)) * M) 1 =
      meromorphicOrderAt M 1 := by
  have hp : AnalyticAt ℂ (fun z ↦ ∏ i ∈ S, P i z) 1 := by
    fun_prop (disch := assumption)
  have hq : AnalyticAt ℂ (fun z ↦ ∏ i ∈ S, Q i z) 1 := by
    fun_prop (disch := assumption)
  have hp0 : (∏ i ∈ S, P i 1) ≠ 0 := Finset.prod_ne_zero_iff.mpr hP0
  have hq0 : (∏ i ∈ S, Q i 1) ≠ 0 := Finset.prod_ne_zero_iff.mpr hQ0
  exact meromorphicOrderAt_mul_of_ne_zero (hp.div hq hq0) (div_ne_zero hp0 hq0)

theorem corrected_continuation
    (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (M : ℂ → ℂ) (S : Finset ℕ) (P Q : ℕ → ℂ → ℂ)
    (hM : Meromorphic M)
    (hP : ∀ i ∈ S, Differentiable ℂ (P i))
    (hQ : ∀ i ∈ S, Differentiable ℂ (Q i))
    (hagree : ∀ z : ℂ, 3 / 2 < z.re →
      E.LSeries z = (∏ i ∈ S, P i z) / (∏ i ∈ S, Q i z) * M z) :
    HasseWeil.HasMeromorphicContinuation E
      ((fun z ↦ (∏ i ∈ S, P i z) / (∏ i ∈ S, Q i z)) * M) := by
  have hp : Meromorphic (fun z ↦ ∏ i ∈ S, P i z) := by
    intro z
    apply AnalyticAt.meromorphicAt
    have h : ∀ i ∈ S, AnalyticAt ℂ (P i) z := fun i hi ↦ (hP i hi).analyticAt z
    fun_prop (disch := assumption)
  have hq : Meromorphic (fun z ↦ ∏ i ∈ S, Q i z) := by
    intro z
    apply AnalyticAt.meromorphicAt
    have h : ∀ i ∈ S, AnalyticAt ℂ (Q i) z := fun i hi ↦ (hQ i hi).analyticAt z
    fun_prop (disch := assumption)
  exact ⟨(hp.div hq).mul hM, fun z hz ↦ (hagree z hz).symm⟩

theorem close_corrected_model
    (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (M : ℂ → ℂ) (S : Finset ℕ) (P Q : ℕ → ℂ → ℂ)
    (hM : Meromorphic M)
    (hP : ∀ i ∈ S, Differentiable ℂ (P i))
    (hQ : ∀ i ∈ S, Differentiable ℂ (Q i))
    (hP0 : ∀ i ∈ S, P i 1 ≠ 0)
    (hQ0 : ∀ i ∈ S, Q i 1 ≠ 0)
    (hagree : ∀ z : ℂ, 3 / 2 < z.re →
      E.LSeries z = (∏ i ∈ S, P i z) / (∏ i ∈ S, Q i z) * M z)
    (hr : meromorphicOrderAt M 1 = Module.finrank ℤ E.Point) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E := by
  refine ⟨_, corrected_continuation E M S P Q hM hP hQ hagree, ?_⟩
  rw [finite_correction_order M S P Q
    (fun i hi ↦ (hP i hi).analyticAt 1)
    (fun i hi ↦ (hQ i hi).analyticAt 1) hP0 hQ0, hr]

noncomputable def goodPoly (p a : ℝ) (s : ℂ) :=
  1 - (a : ℂ) * exp (-(s * (Real.log p : ℂ))) +
    (p : ℂ) * (exp (-(s * (Real.log p : ℂ))))^2

noncomputable def badPoly (p a : ℝ) (s : ℂ) :=
  1 - (a : ℂ) * exp (-(s * (Real.log p : ℂ)))

theorem goodPoly_entire (p a : ℝ) : Differentiable ℂ (goodPoly p a) := by
  unfold goodPoly
  fun_prop

theorem badPoly_entire (p a : ℝ) : Differentiable ℂ (badPoly p a) := by
  unfold badPoly
  fun_prop

theorem goodPoly_center_ne_zero (p a : ℝ) (hp : 0 < p) (ha : a < p+1) :
    goodPoly p a 1 ≠ 0 := by
  have h : exp (-(1 * (Real.log p : ℂ))) = (p : ℂ)⁻¹ := by
    rw [one_mul, exp_neg, ← ofReal_exp, Real.exp_log hp]
  unfold goodPoly
  rw [h]
  intro hz
  have hp0 : (p : ℂ) ≠ 0 := ofReal_ne_zero.mpr hp.ne'
  have he : (p : ℂ) * (1 - (a : ℂ) * (p : ℂ)⁻¹ + (p : ℂ) * ((p : ℂ)⁻¹)^2) =
      (p : ℂ) + 1 - (a : ℂ) := by field_simp; ring
  rw [hz, mul_zero] at he
  have hre := congrArg Complex.re he
  simp at hre
  linarith

theorem badPoly_center_ne_zero (p a : ℝ) (hp : 0 < p) (ha : a < p) :
    badPoly p a 1 ≠ 0 := by
  have h : exp (-(1 * (Real.log p : ℂ))) = (p : ℂ)⁻¹ := by
    rw [one_mul, exp_neg, ← ofReal_exp, Real.exp_log hp]
  unfold badPoly
  rw [h]
  intro hz
  have hp0 : (p : ℂ) ≠ 0 := ofReal_ne_zero.mpr hp.ne'
  have he : (p : ℂ) * (1 - (a : ℂ) * (p : ℂ)⁻¹) =
      (p : ℂ) - (a : ℂ) := by field_simp <;> ring
  rw [hz, mul_zero] at he
  have hre := congrArg Complex.re he
  simp at hre
  linarith

#print axioms finite_correction_order
#print axioms corrected_continuation
#print axioms close_corrected_model
#print axioms goodPoly_entire
#print axioms badPoly_entire
#print axioms goodPoly_center_ne_zero
#print axioms badPoly_center_ne_zero
end Campaign2
