import Mathlib
/-! GENERAL shot at the close's last link (any rank-1 CM twist): a weight-2 kernel F whose dual kernel G
(F(1/x) = x²G(x)) and whose M-scaled kernel share ONE q-series Q up to constants (G = κ·Q, F(M·) = λ·Q)
satisfies the scaled FE F(1/x) = (κ/λ)·x²·F(Mx). For E5: κ = −40, λ = 1/20, M = 800 ⇒ ε = −1. -/

theorem kernel_FE_of_two_qseries (F G Q : ℝ → ℂ) (M : ℝ) (κ lam : ℂ) (hlam : lam ≠ 0)
    (hcm : ∀ x : ℝ, 0 < x → F (1 / x) = (x : ℂ) ^ 2 * G x)
    (hG : ∀ x : ℝ, 0 < x → G x = κ * Q x)
    (hF : ∀ x : ℝ, 0 < x → F (M * x) = lam * Q x) :
    ∀ x : ℝ, 0 < x → F (1 / x) = (κ / lam) * (x : ℂ) ^ 2 * F (M * x) := by
  intro x hx
  rw [hcm x hx, hG x hx, hF x hx]
  field_simp

/-- the sign/level read-off for E5's constants -/
theorem e5_constants : ((-40 : ℂ) / (1 / 20)) = -800 := by norm_num

theorem kernel_FE_E5_shape (F G Q : ℝ → ℂ)
    (hcm : ∀ x : ℝ, 0 < x → F (1 / x) = (x : ℂ) ^ 2 * G x)
    (hG : ∀ x : ℝ, 0 < x → G x = -40 * Q x)
    (hF : ∀ x : ℝ, 0 < x → F (800 * x) = (1 / 20) * Q x) :
    ∀ x : ℝ, 0 < x → F (1 / x) = -(800 * (x : ℂ) ^ 2) * F (800 * x) := by
  intro x hx
  have h := kernel_FE_of_two_qseries F G Q 800 (-40) (1 / 20) (by norm_num) hcm hG hF x hx
  rw [h, e5_constants]; ring

#print axioms kernel_FE_E5_shape
