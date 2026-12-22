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
    (WeierstrassCurve.Affine.Nonsingular (({a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -1156, a₆ := 0} : WeierstrassCurve ℚ).toAffine) (0) 0 ∧ (({a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -1156, a₆ := 0} : WeierstrassCurve ℚ).toAffine).negY (0) 0 = 0) ∧ (WeierstrassCurve.Affine.Nonsingular (({a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -1156, a₆ := 0} : WeierstrassCurve ℚ).toAffine) (34) 0 ∧ (({a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -1156, a₆ := 0} : WeierstrassCurve ℚ).toAffine).negY (34) 0 = 0) ∧ (WeierstrassCurve.Affine.Nonsingular (({a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -1156, a₆ := 0} : WeierstrassCurve ℚ).toAffine) (-34) 0 ∧ (({a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -1156, a₆ := 0} : WeierstrassCurve ℚ).toAffine).negY (-34) 0 = 0)

-- _closer_preamble (driver-prepended: environment + sealed children)

theorem dance_cable_e34_two_torsion :
    (WeierstrassCurve.Affine.Nonsingular (({a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -1156, a₆ := 0} : WeierstrassCurve ℚ).toAffine) (0) 0 ∧ (({a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -1156, a₆ := 0} : WeierstrassCurve ℚ).toAffine).negY (0) 0 = 0) ∧ (WeierstrassCurve.Affine.Nonsingular (({a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -1156, a₆ := 0} : WeierstrassCurve ℚ).toAffine) (34) 0 ∧ (({a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -1156, a₆ := 0} : WeierstrassCurve ℚ).toAffine).negY (34) 0 = 0) ∧ (WeierstrassCurve.Affine.Nonsingular (({a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -1156, a₆ := 0} : WeierstrassCurve ℚ).toAffine) (-34) 0 ∧ (({a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -1156, a₆ := 0} : WeierstrassCurve ℚ).toAffine).negY (-34) 0 = 0) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> first | (simp [WeierstrassCurve.Affine.negY]) | (rw [WeierstrassCurve.Affine.nonsingular_iff']; refine ⟨by simp [WeierstrassCurve.Affine.equation_iff']; norm_num, ?_⟩; simp; norm_num)

/-- THE TRUTH GATE (driver-appended): this file closes only if the named
theorem proves exactly the frozen obligation. -/
theorem _frozen_truth_gate :
    _closer_frozen_stmt :=
  dance_cable_e34_two_torsion

#print axioms dance_cable_e34_two_torsion
