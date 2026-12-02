import Mathlib
/-! GENERAL transport link of every CM-twist close: a complex kernel F that is the real kernel Fr cast into ℂ
carries its scaled FE F(1/x) = -(M x²) F(M x) down to Fr. E5's Fr5_FE is the instance M = 800. -/

theorem real_FE_of_complex_FE (F : ℝ → ℂ) (Fr : ℝ → ℝ) (M : ℝ)
    (hcast : ∀ x : ℝ, F x = ((Fr x : ℝ) : ℂ))
    (hFE : ∀ x : ℝ, 0 < x → F (1 / x) = -(M * ((x : ℂ) ^ 2)) * F (M * x)) :
    ∀ x : ℝ, 0 < x → Fr (1 / x) = -(M * x ^ 2) * Fr (M * x) := by
  intro x hx
  have h := hFE x hx
  rw [hcast, hcast] at h
  have h' : ((Fr (1 / x) : ℝ) : ℂ) = ((-(M * x ^ 2) * Fr (M * x) : ℝ) : ℂ) := by
    rw [h]; push_cast; ring
  exact Complex.ofReal_injective h'

#print axioms real_FE_of_complex_FE
