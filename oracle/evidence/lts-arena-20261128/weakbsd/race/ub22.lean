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

/-- /solve#5 step 20: the chord slope transforms affinely under a general variable change:
slope_W = u * slope_{C.W} + s (the engine of map_add). -/
theorem slope_variableChange_of_X_ne {F : Type*} [Field F] [DecidableEq F] (W : WeierstrassCurve F)
    (C : VariableChange F) {x₁ x₂ y₁ y₂ : F} (hx : x₁ ≠ x₂) :
    W.toAffine.slope (C.u ^ 2 * x₁ + C.r) (C.u ^ 2 * x₂ + C.r)
        (C.u ^ 3 * y₁ + C.u ^ 2 * C.s * x₁ + C.t) (C.u ^ 3 * y₂ + C.u ^ 2 * C.s * x₂ + C.t) =
      C.u * (C • W).toAffine.slope x₁ x₂ y₁ y₂ + C.s := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  have hX : (C.u : F) ^ 2 * x₁ + C.r ≠ C.u ^ 2 * x₂ + C.r := by
    intro h; apply hx; have := mul_left_cancel₀ (pow_ne_zero 2 hu) (add_right_cancel h); exact this
  rw [Affine.slope_of_X_ne hX, Affine.slope_of_X_ne hx]
  have hd : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
  field_simp
  ring

/-- /solve#5 TAKE IT: map_add, generic chord case (x₁ ≠ x₂). -/
theorem pointOfVariableChange_add_of_X_ne {F : Type*} [Field F] [DecidableEq F] (W : WeierstrassCurve F)
    (C : VariableChange F) {x₁ x₂ y₁ y₂ : F} (h₁ : (C • W).toAffine.Nonsingular x₁ y₁)
    (h₂ : (C • W).toAffine.Nonsingular x₂ y₂) (hx : x₁ ≠ x₂) :
    pointOfVariableChange W C (.some _ _ h₁ + .some _ _ h₂) =
      pointOfVariableChange W C (.some _ _ h₁) + pointOfVariableChange W C (.some _ _ h₂) := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  have hX : (C.u : F) ^ 2 * x₁ + C.r ≠ C.u ^ 2 * x₂ + C.r := by
    intro h; exact hx (mul_left_cancel₀ (pow_ne_zero 2 hu) (add_right_cancel h))
  rw [Affine.Point.add_of_X_ne hx]
  simp only [pointOfVariableChange]
  rw [Affine.Point.add_of_X_ne hX]
  have hs := slope_variableChange_of_X_ne W C (y₁ := y₁) (y₂ := y₂) hx
  have hinv : (↑C.u⁻¹ : F) = (C.u : F)⁻¹ := by simp
  congr 1
  · simp only [Affine.addX, hs, variableChange_a₁, variableChange_a₂, hinv]
    field_simp
    ring
  · simp only [Affine.addY, Affine.negAddY, Affine.negY, Affine.addX, hs, variableChange_a₁,
      variableChange_a₂, variableChange_a₃, hinv]
    field_simp
    ring

/-- negY gap transforms by u^3. -/
theorem negY_gap_variableChange {F : Type*} [Field F] (W : WeierstrassCurve F)
    (C : VariableChange F) (x y₁ y₂ : F) :
    (C.u ^ 3 * y₁ + C.u ^ 2 * C.s * x + C.t) -
        W.toAffine.negY (C.u ^ 2 * x + C.r) (C.u ^ 3 * y₂ + C.u ^ 2 * C.s * x + C.t) =
      (C.u : F) ^ 3 * (y₁ - (C • W).toAffine.negY x y₂) := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  have hinv : (↑C.u⁻¹ : F) = (C.u : F)⁻¹ := by simp
  simp only [Affine.negY, variableChange_a₁, variableChange_a₃, hinv]
  field_simp
  ring

/-- tangent slope transforms affinely too. -/
theorem slope_variableChange_of_Y_ne {F : Type*} [Field F] [DecidableEq F] (W : WeierstrassCurve F)
    (C : VariableChange F) {x y : F} (hy : y ≠ (C • W).toAffine.negY x y) :
    W.toAffine.slope (C.u ^ 2 * x + C.r) (C.u ^ 2 * x + C.r)
        (C.u ^ 3 * y + C.u ^ 2 * C.s * x + C.t) (C.u ^ 3 * y + C.u ^ 2 * C.s * x + C.t) =
      C.u * (C • W).toAffine.slope x x y y + C.s := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  have hg := negY_gap_variableChange W C x y y
  have hd : y - (C • W).toAffine.negY x y ≠ 0 := sub_ne_zero.mpr hy
  have hD : (C.u ^ 3 * y + C.u ^ 2 * C.s * x + C.t) -
      W.toAffine.negY (C.u ^ 2 * x + C.r) (C.u ^ 3 * y + C.u ^ 2 * C.s * x + C.t) ≠ 0 := by
    rw [hg]; exact mul_ne_zero (pow_ne_zero 3 hu) hd
  rw [Affine.slope_of_Y_ne rfl (sub_ne_zero.mp hD), Affine.slope_of_Y_ne rfl hy]
  rw [hg]
  have hinv : (↑C.u⁻¹ : F) = (C.u : F)⁻¹ := by simp
  generalize hN : y - (C • W).toAffine.negY x y = N at hd ⊢
  have hN' : N = 2 * y + (C.u : F)⁻¹ * (W.a₁ + 2 * C.s) * x +
      (C.u : F)⁻¹ ^ 3 * (W.a₃ + C.r * W.a₁ + 2 * C.t) := by
    rw [← hN]; simp only [Affine.negY, variableChange_a₁, variableChange_a₃, hinv]; ring
  field_simp
  simp only [variableChange_a₁, variableChange_a₂, variableChange_a₄, hinv]
  rw [hN']
  field_simp
  ring

/-- the point map is ADDITIVE: all cases. -/
theorem pointOfVariableChange_add {F : Type*} [Field F] [DecidableEq F] (W : WeierstrassCurve F)
    (C : VariableChange F) (P Q : (C • W).toAffine.Point) :
    pointOfVariableChange W C (P + Q) = pointOfVariableChange W C P + pointOfVariableChange W C Q := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  have hinv : (↑C.u⁻¹ : F) = (C.u : F)⁻¹ := by simp
  cases P with
  | zero => rfl
  | some x₁ y₁ h₁ =>
    cases Q with
    | zero => rfl
    | some x₂ y₂ h₂ =>
      by_cases hx : x₁ = x₂
      · by_cases hy : y₁ = (C • W).toAffine.negY x₂ y₂
        · rw [Affine.Point.add_of_Y_eq hx hy]
          simp only [pointOfVariableChange]
          subst hx
          have hY : C.u ^ 3 * y₁ + C.u ^ 2 * C.s * x₁ + C.t =
              W.toAffine.negY (C.u ^ 2 * x₁ + C.r) (C.u ^ 3 * y₂ + C.u ^ 2 * C.s * x₁ + C.t) := by
            have := negY_gap_variableChange W C x₁ y₁ y₂
            rw [sub_eq_zero.mpr hy, mul_zero] at this
            exact sub_eq_zero.mp this
          rw [Affine.Point.add_of_Y_eq rfl hY]
          rfl
        · subst hx
          have hyy : y₁ = y₂ := Affine.Y_eq_of_Y_ne h₁.1 h₂.1 rfl hy
          subst hyy
          have hY : C.u ^ 3 * y₁ + C.u ^ 2 * C.s * x₁ + C.t ≠
              W.toAffine.negY (C.u ^ 2 * x₁ + C.r) (C.u ^ 3 * y₁ + C.u ^ 2 * C.s * x₁ + C.t) := by
            intro h
            have := negY_gap_variableChange W C x₁ y₁ y₁
            rw [sub_eq_zero.mpr h] at this
            exact hy (sub_eq_zero.mp ((mul_eq_zero.mp this.symm).resolve_left (pow_ne_zero 3 hu)))
          rw [Affine.Point.add_of_Y_ne hy]
          simp only [pointOfVariableChange]
          rw [Affine.Point.add_of_Y_ne hY]
          have hs := slope_variableChange_of_Y_ne W C hy
          congr 1
          · simp only [Affine.addX, hs, variableChange_a₁, variableChange_a₂, hinv]
            field_simp
            ring
          · simp only [Affine.addY, Affine.negAddY, Affine.negY, Affine.addX, hs, variableChange_a₁,
              variableChange_a₂, variableChange_a₃, hinv]
            field_simp
            ring
      · exact pointOfVariableChange_add_of_X_ne W C h₁ h₂ hx

theorem pointOfVariableChange_bijective {F : Type*} [Field F] [DecidableEq F] (W : WeierstrassCurve F)
    (C : VariableChange F) : Function.Bijective (pointOfVariableChange W C) := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  constructor
  · intro P Q h
    cases P with
    | zero =>
      cases Q with
      | zero => rfl
      | some x y hq => exact absurd h (by simp [pointOfVariableChange])
    | some x₁ y₁ h₁ =>
      cases Q with
      | zero => exact absurd h (by simp [pointOfVariableChange])
      | some x₂ y₂ h₂ =>
        simp only [pointOfVariableChange, Affine.Point.some.injEq] at h
        obtain ⟨hx, hy⟩ := h
        have hx' : x₁ = x₂ := mul_left_cancel₀ (pow_ne_zero 2 hu) (add_right_cancel hx)
        subst hx'
        have hy0 : (C.u : F) ^ 3 * (y₁ - y₂) = 0 := by linear_combination hy
        have hy' : y₁ = y₂ :=
          sub_eq_zero.mp ((mul_eq_zero.mp hy0).resolve_left (pow_ne_zero 3 hu))
        subst hy'
        rfl
  · intro Q
    cases Q with
    | zero => exact ⟨0, rfl⟩
    | some X Y hQ =>
      have hQ' : (C⁻¹ • (C • W)).toAffine.Nonsingular X Y := by rw [inv_smul_smul]; exact hQ
      refine ⟨.some _ _ (nonsingular_of_variableChange (C • W) C⁻¹ X Y hQ'), ?_⟩
      simp only [pointOfVariableChange, Affine.Point.some.injEq]
      simp only [VariableChange.inv_def, Units.val_inv_eq_inv_val]
      constructor
      · field_simp; ring
      · field_simp; ring

/-- THE POINT-GROUP ISOMORPHISM for a general variable change. -/
noncomputable def pointAddEquivOfVariableChange {F : Type*} [Field F] [DecidableEq F]
    (W : WeierstrassCurve F) (C : VariableChange F) : (C • W).toAffine.Point ≃+ W.toAffine.Point :=
  AddEquiv.ofBijective (AddMonoidHom.mk' (pointOfVariableChange W C) (pointOfVariableChange_add W C))
    (pointOfVariableChange_bijective W C)

/-- RANK IS AN ISOMORPHISM INVARIANT, for every curve over Q. -/
theorem finrank_point_variableChange (W : WeierstrassCurve ℚ) (C : VariableChange ℚ) :
    Module.finrank ℤ (C • W).toAffine.Point = Module.finrank ℤ W.toAffine.Point :=
  LinearEquiv.finrank_eq (pointAddEquivOfVariableChange W C).toIntLinearEquiv

#print axioms finrank_point_variableChange







