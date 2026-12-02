import Mathlib
/-! /solve run 6 step 4 (/thinkbigger): hB link 1 - the theta product as ONE double lattice sum. -/
open HurwitzZeta

theorem theta_product_hasSum (a b : ℝ) {t : ℝ} (ht : 0 < t) :
    HasSum (fun mn : ℤ × ℤ => Real.exp (-Real.pi * ((mn.1 : ℝ) + a) ^ 2 * t) *
        (((mn.2 : ℝ) + b) * Real.exp (-Real.pi * ((mn.2 : ℝ) + b) ^ 2 * t)))
      (evenKernel (a : UnitAddCircle) t * oddKernel (b : UnitAddCircle) t) := by
  have h1 := hasSum_int_evenKernel a ht
  have h2 := hasSum_int_oddKernel b ht
  have s1 : Summable fun n : ℤ => ‖Real.exp (-Real.pi * ((n : ℝ) + a) ^ 2 * t)‖ := by
    simpa [Real.norm_eq_abs] using (summable_abs_iff.2 h1.summable)
  have s2 : Summable fun n : ℤ => ‖((n : ℝ) + b) * Real.exp (-Real.pi * ((n : ℝ) + b) ^ 2 * t)‖ := by
    simpa [Real.norm_eq_abs] using (summable_abs_iff.2 h2.summable)
  exact h1.mul h2 (summable_mul_of_summable_norm s1 s2)

/-! /solve run 6 step 5 (/jspace): hB link 2 - Mellin of the theta product is the Γ-weighted lattice sum. -/
theorem theta_product_mellin (a b : ℝ) {s : ℂ} (hs : 0 < s.re)
    (hsum : Summable fun mn : ℤ × ℤ => ‖(((mn.2 : ℝ) + b : ℝ) : ℂ)‖ /
      (Real.pi * (((mn.1 : ℝ) + a) ^ 2 + ((mn.2 : ℝ) + b) ^ 2)) ^ s.re) :
    HasSum (fun mn : ℤ × ℤ => Complex.Gamma s * (((mn.2 : ℝ) + b : ℝ) : ℂ) /
        ((Real.pi * (((mn.1 : ℝ) + a) ^ 2 + ((mn.2 : ℝ) + b) ^ 2) : ℝ) : ℂ) ^ s)
      (mellin (fun t => ((evenKernel (a : UnitAddCircle) t * oddKernel (b : UnitAddCircle) t : ℝ) : ℂ)) s) := by
  refine hasSum_mellin (a := fun mn : ℤ × ℤ => (((mn.2 : ℝ) + b : ℝ) : ℂ))
    (p := fun mn : ℤ × ℤ => Real.pi * (((mn.1 : ℝ) + a) ^ 2 + ((mn.2 : ℝ) + b) ^ 2)) ?_ hs ?_ hsum
  · intro mn
    by_cases h : ((mn.2 : ℝ) + b) = 0
    · left; simp [h]
    · right
      have : 0 < ((mn.2 : ℝ) + b) ^ 2 := by positivity
      have : 0 ≤ ((mn.1 : ℝ) + a) ^ 2 := sq_nonneg _
      positivity
  · intro t ht
    have h := (theta_product_hasSum a b (t := t) ht)
    have h' := (Complex.ofRealCLM.hasSum h)
    convert h' using 1
    funext mn
    simp only [Complex.ofRealCLM_apply]
    push_cast
    rw [show (-((Real.pi : ℂ) * (((mn.1 : ℂ) + a) ^ 2 + ((mn.2 : ℂ) + b) ^ 2)) * (t : ℂ)) =
      (-(Real.pi : ℂ) * (t : ℂ) * ((mn.1 : ℂ) + a) ^ 2) + (-(Real.pi : ℂ) * ((mn.2 : ℂ) + b) ^ 2 * (t : ℂ)) by ring,
      Complex.exp_add]
    ring
    all_goals first | rfl | simp
