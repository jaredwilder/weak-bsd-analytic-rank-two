import Mathlib

/-! /solve run 2 step 3 (/jspace) shot. Anomaly: Mathlib's `minimal` is a `choose`, and Mathlib has NO map of
affine points under a change of variables (grep of VariableChange.lean: no `Point`). Build it at the
equation level over a field: (x, y) ↦ (u²x + r, u³y + s u² x + t) sends solutions of C • W to solutions
of W, and back. -/

namespace WeierstrassCurve

variable {F : Type*} [Field F] (W : WeierstrassCurve F) (C : VariableChange F)

theorem equation_variableChange_iff (x y : F) :
    (C • W).toAffine.Equation x y ↔
      W.toAffine.Equation (C.u ^ 2 * x + C.r)
        (C.u ^ 3 * y + C.s * C.u ^ 2 * x + C.t) := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  simp only [Affine.equation_iff, variableChange_def, Units.val_inv_eq_inv_val]
  constructor <;> intro h
  · field_simp at h
    linear_combination h
  · field_simp
    linear_combination h

/-- The affine change of coordinates behind a change of variables, as a bijection of the plane. -/
noncomputable def VariableChange.planeEquiv (C : VariableChange F) : F × F ≃ F × F where
  toFun xy := (C.u ^ 2 * xy.1 + C.r, C.u ^ 3 * xy.2 + C.s * C.u ^ 2 * xy.1 + C.t)
  invFun XY := ((XY.1 - C.r) / C.u ^ 2,
    (XY.2 - C.s * C.u ^ 2 * ((XY.1 - C.r) / C.u ^ 2) - C.t) / C.u ^ 3)
  left_inv xy := by
    have hu : (C.u : F) ≠ 0 := C.u.ne_zero
    ext <;> simp <;> field_simp <;> ring
  right_inv XY := by
    have hu : (C.u : F) ≠ 0 := C.u.ne_zero
    ext <;> simp <;> field_simp <;> ring

theorem card_solutions_variableChange :
    Nat.card {xy : F × F // (C • W).toAffine.Equation xy.1 xy.2} =
      Nat.card {xy : F × F // W.toAffine.Equation xy.1 xy.2} :=
  Nat.card_congr (Equiv.subtypeEquiv C.planeEquiv
    (fun xy => equation_variableChange_iff W C xy.1 xy.2))

end WeierstrassCurve
