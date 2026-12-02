import FormalConjectures.WeakBSDPriv.E32Close
/- 36a1 normalization engine: the SCALED theta-product Mellin identity (E32 had alpha = beta = 1). -/
open HurwitzZeta
set_option maxHeartbeats 1000000

theorem theta_product_hasSumS (a b α β : ℝ) (hα : 0 < α) (hβ : 0 < β) {t : ℝ} (ht : 0 < t) :
    HasSum (fun mn : ℤ × ℤ => Real.exp (-Real.pi * ((mn.1 : ℝ) + a) ^ 2 * (α * t)) *
        (((mn.2 : ℝ) + b) * Real.exp (-Real.pi * ((mn.2 : ℝ) + b) ^ 2 * (β * t))))
      (evenKernel (a : UnitAddCircle) (α * t) * oddKernel (b : UnitAddCircle) (β * t)) := by
  have h1 := hasSum_int_evenKernel a (mul_pos hα ht)
  have h2 := hasSum_int_oddKernel b (mul_pos hβ ht)
  have s1 : Summable fun n : ℤ => ‖Real.exp (-Real.pi * ((n : ℝ) + a) ^ 2 * (α * t))‖ := by
    simpa [Real.norm_eq_abs] using (summable_abs_iff.2 h1.summable)
  have s2 : Summable fun n : ℤ => ‖((n : ℝ) + b) * Real.exp (-Real.pi * ((n : ℝ) + b) ^ 2 * (β * t))‖ := by
    simpa [Real.norm_eq_abs] using (summable_abs_iff.2 h2.summable)
  exact h1.mul h2 (summable_mul_of_summable_norm s1 s2)

theorem theta_product_mellinS (a b α β : ℝ) (hα : 0 < α) (hβ : 0 < β) {s : ℂ} (hs : 0 < s.re)
    (hsum : Summable fun mn : ℤ × ℤ => ‖(((mn.2 : ℝ) + b : ℝ) : ℂ)‖ /
      (Real.pi * (α * ((mn.1 : ℝ) + a) ^ 2 + β * ((mn.2 : ℝ) + b) ^ 2)) ^ s.re) :
    HasSum (fun mn : ℤ × ℤ => Complex.Gamma s * (((mn.2 : ℝ) + b : ℝ) : ℂ) /
        ((Real.pi * (α * ((mn.1 : ℝ) + a) ^ 2 + β * ((mn.2 : ℝ) + b) ^ 2) : ℝ) : ℂ) ^ s)
      (mellin (fun t => ((evenKernel (a : UnitAddCircle) (α * t) *
        oddKernel (b : UnitAddCircle) (β * t) : ℝ) : ℂ)) s) := by
  refine hasSum_mellin (a := fun mn : ℤ × ℤ => (((mn.2 : ℝ) + b : ℝ) : ℂ))
    (p := fun mn : ℤ × ℤ => Real.pi * (α * ((mn.1 : ℝ) + a) ^ 2 + β * ((mn.2 : ℝ) + b) ^ 2)) ?_ hs ?_ hsum
  · intro mn
    by_cases h : ((mn.2 : ℝ) + b) = 0
    · left; simp [h]
    · right
      have : 0 < ((mn.2 : ℝ) + b) ^ 2 := by positivity
      have : 0 ≤ ((mn.1 : ℝ) + a) ^ 2 := sq_nonneg _
      positivity
  · intro t ht
    have h := (theta_product_hasSumS a b α β hα hβ (t := t) ht)
    have h' := (Complex.ofRealCLM.hasSum h)
    convert h' using 1
    funext mn
    simp only [Complex.ofRealCLM_apply]
    push_cast
    rw [show (-((Real.pi : ℂ) * ((α : ℂ) * ((mn.1 : ℂ) + a) ^ 2 + (β : ℂ) * ((mn.2 : ℂ) + b) ^ 2)) * (t : ℂ)) =
      (-(Real.pi : ℂ) * ((mn.1 : ℂ) + a) ^ 2 * ((α : ℂ) * (t : ℂ))) +
        (-(Real.pi : ℂ) * ((mn.2 : ℂ) + b) ^ 2 * ((β : ℂ) * (t : ℂ))) by ring,
      Complex.exp_add]
    ring
    all_goals first | rfl | simp

#print axioms theta_product_mellinS
