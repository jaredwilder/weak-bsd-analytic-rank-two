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
    (({a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -1156, a₆ := 0} : WeierstrassCurve ℚ).toAffine).addX (-16) (-16) ((({a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -1156, a₆ := 0} : WeierstrassCurve ℚ).toAffine).slope (-16) (-16) 120 120) = 124609/3600

-- _closer_preamble (driver-prepended: environment + sealed children)

theorem dance_cable_e34_double_P1_x :
    (({a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -1156, a₆ := 0} : WeierstrassCurve ℚ).toAffine).addX (-16) (-16) ((({a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -1156, a₆ := 0} : WeierstrassCurve ℚ).toAffine).slope (-16) (-16) 120 120) = 124609/3600 := by
  rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl (by norm_num [WeierstrassCurve.Affine.negY])]
  simp [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.negY]
  norm_num

/-- THE TRUTH GATE (driver-appended): this file closes only if the named
theorem proves exactly the frozen obligation. -/
theorem _frozen_truth_gate :
    _closer_frozen_stmt :=
  dance_cable_e34_double_P1_x

#print axioms dance_cable_e34_double_P1_x
