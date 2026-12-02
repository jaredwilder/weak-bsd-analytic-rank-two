import FormalConjectures.Millennium.BSD
/-! /solve#5 step 15 (/jspace): the equation half of the point isomorphism for a GENERAL variable change
(Mathlib only has the translation case, Affine/Basic.lean:164). -/
open WeierstrassCurve

theorem equation_of_variableChange {F : Type*} [Field F] (W : WeierstrassCurve F)
    (C : VariableChange F) (x y : F) (h : (C • W).toAffine.Equation x y) :
    W.toAffine.Equation (C.u ^ 2 * x + C.r) (C.u ^ 3 * y + C.u ^ 2 * C.s * x + C.t) := by
  rw [Affine.equation_iff] at h ⊢
  simp only [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
    variableChange_a₆] at h
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  have hinv : (↑C.u⁻¹ : F) = (C.u : F)⁻¹ := by simp
  rw [hinv] at h
  field_simp at h
  linear_combination h

#print axioms equation_of_variableChange
