import Mathlib

/-! /solve run 2 step 6 (/thinkbigger) shot: r, s, t vanish between two SHORT Weierstrass models.
If W and C • W both have a₁ = a₂ = a₃ = 0 over a field of characteristic 0, then C = (u, 0, 0, 0).
Covers y² = x³ - x (32a) and every y² = x³ + a x + b: their minimal models are pure scalings. -/

namespace WeierstrassCurve

variable {F : Type*} [Field F] [CharZero F] (W : WeierstrassCurve F) (C : VariableChange F)

theorem variableChange_short_rst
    (h1 : W.a₁ = 0) (h2 : W.a₂ = 0) (h3 : W.a₃ = 0)
    (h1' : (C • W).a₁ = 0) (h2' : (C • W).a₂ = 0) (h3' : (C • W).a₃ = 0) :
    C.s = 0 ∧ C.r = 0 ∧ C.t = 0 := by
  have hu : (C.u⁻¹ : Fˣ).val ≠ 0 := (C.u⁻¹).ne_zero
  rw [variableChange_a₁, h1] at h1'
  rw [variableChange_a₂, h1, h2] at h2'
  rw [variableChange_a₃, h1, h3] at h3'
  have hs : C.s = 0 := by
    rcases mul_eq_zero.1 h1' with h | h
    · exact absurd h hu
    · have : (2 : F) * C.s = 0 := by linear_combination h
      simpa using this
  have hr : C.r = 0 := by
    rcases mul_eq_zero.1 h2' with h | h
    · exact absurd h (pow_ne_zero _ hu)
    · have : (3 : F) * C.r = 0 := by rw [hs] at h; linear_combination h
      simpa using this
  have ht : C.t = 0 := by
    rcases mul_eq_zero.1 h3' with h | h
    · exact absurd h (pow_ne_zero _ hu)
    · have : (2 : F) * C.t = 0 := by rw [hr] at h; linear_combination h
      simpa using this
  exact ⟨hs, hr, ht⟩

end WeierstrassCurve
