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
    ({a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -1156, a₆ := 0} : WeierstrassCurve ℚ).Δ = 2^12 * 17^6 ∧ ({a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -1156, a₆ := 0} : WeierstrassCurve ℚ).c₄ = 48 * 1156

-- _closer_preamble (driver-prepended: environment + sealed children)

theorem dance_cable_e34_disc :
    ({a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -1156, a₆ := 0} : WeierstrassCurve ℚ).Δ = 2^12 * 17^6 ∧ ({a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -1156, a₆ := 0} : WeierstrassCurve ℚ).c₄ = 48 * 1156 := by
  constructor
  · simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]; norm_num
  · simp [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]; norm_num

/-- THE TRUTH GATE (driver-appended): this file closes only if the named
theorem proves exactly the frozen obligation. -/
theorem _frozen_truth_gate :
    _closer_frozen_stmt :=
  dance_cable_e34_disc

#print axioms dance_cable_e34_disc
