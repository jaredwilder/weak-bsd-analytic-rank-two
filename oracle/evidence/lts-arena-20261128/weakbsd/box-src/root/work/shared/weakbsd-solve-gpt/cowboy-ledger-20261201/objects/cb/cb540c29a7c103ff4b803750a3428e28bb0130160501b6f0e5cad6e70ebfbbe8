import FormalConjectures.Millennium.BSD
/-! /solve#5 step 16 (/thinkbigger): nonsingular half of the point isomorphism, general variable change. -/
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

theorem nonsingular_of_variableChange {F : Type*} [Field F] (W : WeierstrassCurve F)
    (C : VariableChange F) (x y : F) (h : (C • W).toAffine.Nonsingular x y) :
    W.toAffine.Nonsingular (C.u ^ 2 * x + C.r) (C.u ^ 3 * y + C.u ^ 2 * C.s * x + C.t) := by
  have he := equation_of_variableChange W C x y h.1
  rw [Affine.nonsingular_iff] at h ⊢
  refine ⟨he, ?_⟩
  obtain ⟨_, hd⟩ := h
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  have hinv : (↑C.u⁻¹ : F) = (C.u : F)⁻¹ := by simp
  simp only [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄, hinv] at hd
  set X := C.u ^ 2 * x + C.r
  set Y := C.u ^ 3 * y + C.u ^ 2 * C.s * x + C.t
  by_contra hc
  push_neg at hc
  obtain ⟨hA, hB⟩ := hc
  rcases hd with hd | hd
  · apply hd
    have key : ((C.u : F)⁻¹ * (W.a₁ + 2 * C.s) * y -
        (3 * x ^ 2 + 2 * ((C.u : F)⁻¹ ^ 2 * (W.a₂ - C.s * W.a₁ + 3 * C.r - C.s ^ 2)) * x +
          (C.u : F)⁻¹ ^ 4 * (W.a₄ - C.s * W.a₃ + 2 * C.r * W.a₂ - (C.t + C.r * C.s) * W.a₁ +
            3 * C.r ^ 2 - 2 * C.s * C.t))) * (C.u : F) ^ 4 =
        (W.a₁ * Y - (3 * X ^ 2 + 2 * W.a₂ * X + W.a₄)) + C.s * (2 * Y + W.a₁ * X + W.a₃) := by
      simp only [X, Y]; field_simp; ring
    have h4 : (C.u : F) ^ 4 ≠ 0 := pow_ne_zero _ hu
    have hz : (W.a₁ * Y - (3 * X ^ 2 + 2 * W.a₂ * X + W.a₄)) + C.s * (2 * Y + W.a₁ * X + W.a₃) = 0 := by
      linear_combination hA + C.s * hB
    rw [hz] at key
    have := (mul_eq_zero.mp key).resolve_right h4
    linear_combination this
  · apply hd
    have key : (2 * y + (C.u : F)⁻¹ * (W.a₁ + 2 * C.s) * x +
        (C.u : F)⁻¹ ^ 3 * (W.a₃ + C.r * W.a₁ + 2 * C.t)) * (C.u : F) ^ 3 =
        2 * Y + W.a₁ * X + W.a₃ := by
      simp only [X, Y]; field_simp; ring
    have h3 : (C.u : F) ^ 3 ≠ 0 := pow_ne_zero _ hu
    have hz : 2 * Y + W.a₁ * X + W.a₃ = 0 := by
      linear_combination hB
    rw [hz] at key
    have := (mul_eq_zero.mp key).resolve_right h3
    linear_combination this

/-- /solve#5 step 17: the point map of a GENERAL variable change, on the full Mordell-Weil group. -/
noncomputable def pointOfVariableChange {F : Type*} [Field F] [DecidableEq F] (W : WeierstrassCurve F)
    (C : VariableChange F) : (C • W).toAffine.Point → W.toAffine.Point
  | .zero => .zero
  | .some x y h => .some _ _ (nonsingular_of_variableChange W C x y h)

theorem pointOfVariableChange_zero {F : Type*} [Field F] [DecidableEq F] (W : WeierstrassCurve F)
    (C : VariableChange F) : pointOfVariableChange W C 0 = 0 := rfl

/-- /solve#5 step 18: the point map commutes with negation (first case of map_add). -/
theorem pointOfVariableChange_neg {F : Type*} [Field F] [DecidableEq F] (W : WeierstrassCurve F)
    (C : VariableChange F) (P : (C • W).toAffine.Point) :
    pointOfVariableChange W C (-P) = -pointOfVariableChange W C P := by
  cases P with
  | zero => rfl
  | some x y h =>
    simp only [Affine.Point.neg_some, pointOfVariableChange]
    congr 1
    simp only [Affine.negY, variableChange_a₁, variableChange_a₃]
    have hu : (C.u : F) ≠ 0 := C.u.ne_zero
    have hinv : (↑C.u⁻¹ : F) = (C.u : F)⁻¹ := by simp
    rw [hinv]
    field_simp
    ring

#print axioms pointOfVariableChange_neg


