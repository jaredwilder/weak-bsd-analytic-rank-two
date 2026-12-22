import Mathlib

/-- THE GLUE BLADE. `metabridge` discharges a step the speaker only had to STATE. -/
macro "metabridge" : tactic => `(tactic|
  first
    | (omega)
    | (norm_num; done)
    | (simp_all; done)
    | (ring)
    | (linarith)
    | (nlinarith)
    | (positivity)
    | (gcongr)
    | (push_cast; ring)
    | (push_cast; omega)
    | (field_simp; ring)
    | (aesop)
    | (exact?)
    | (solve_by_elim)
    | (decide))



set_option format.width 100000
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
open BigOperators Finset

def _closer_frozen_stmt : Prop :=
    WeierstrassCurve.Affine.Nonsingular (({a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -1156, a₆ := 0} : WeierstrassCurve ℚ).toAffine) (21025/144) (2964815/1728) ∧ (({a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -1156, a₆ := 0} : WeierstrassCurve ℚ).toAffine).addY (-2) (-2) 48 ((({a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -1156, a₆ := 0} : WeierstrassCurve ℚ).toAffine).slope (-2) (-2) 48 48) = 2964815/1728 ∧ WeierstrassCurve.Affine.Nonsingular (({a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -1156, a₆ := 0} : WeierstrassCurve ℚ).toAffine) (2178/49) (65472/343) ∧ (({a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -1156, a₆ := 0} : WeierstrassCurve ℚ).toAffine).addY (-16) (-2) 120 ((({a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -1156, a₆ := 0} : WeierstrassCurve ℚ).toAffine).slope (-16) (-2) 120 48) = 65472/343

-- _closer_preamble (driver-prepended: environment + sealed children)

theorem dance_cable_e34_2P2_P1P2_points :
    WeierstrassCurve.Affine.Nonsingular (({a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -1156, a₆ := 0} : WeierstrassCurve ℚ).toAffine) (21025/144) (2964815/1728) ∧ (({a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -1156, a₆ := 0} : WeierstrassCurve ℚ).toAffine).addY (-2) (-2) 48 ((({a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -1156, a₆ := 0} : WeierstrassCurve ℚ).toAffine).slope (-2) (-2) 48 48) = 2964815/1728 ∧ WeierstrassCurve.Affine.Nonsingular (({a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -1156, a₆ := 0} : WeierstrassCurve ℚ).toAffine) (2178/49) (65472/343) ∧ (({a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -1156, a₆ := 0} : WeierstrassCurve ℚ).toAffine).addY (-16) (-2) 120 ((({a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -1156, a₆ := 0} : WeierstrassCurve ℚ).toAffine).slope (-16) (-2) 120 48) = 65472/343 := by
  refine ⟨(by rw [WeierstrassCurve.Affine.nonsingular_iff']; refine ⟨by simp [WeierstrassCurve.Affine.equation_iff']; norm_num, ?_⟩; simp), ?_, (by rw [WeierstrassCurve.Affine.nonsingular_iff']; refine ⟨by simp [WeierstrassCurve.Affine.equation_iff']; norm_num, ?_⟩; simp), ?_⟩
  · rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl (by norm_num [WeierstrassCurve.Affine.negY])]
    norm_num [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.addX]
  · rw [WeierstrassCurve.Affine.slope_of_X_ne (by norm_num)]
    norm_num [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.addX]

/-- THE TRUTH GATE (driver-appended): this file closes only if the named
theorem proves exactly the frozen obligation. -/
theorem _frozen_truth_gate :
    _closer_frozen_stmt :=
  dance_cable_e34_2P2_P1P2_points

#print axioms dance_cable_e34_2P2_P1P2_points
