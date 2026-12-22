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
    (-9:ℤ) = -1 * 3^2 ∧ (-9:ℤ) - 41 = -2 * 5^2 ∧ (841:ℤ) = 29^2 ∧ (841:ℤ) - 41 = 2 * 20^2

-- _closer_preamble (driver-prepended: environment + sealed children)

theorem dance_cable_wilder_bsd_r2_E41_descent :
    (-9:ℤ) = -1 * 3^2 ∧ (-9:ℤ) - 41 = -2 * 5^2 ∧ (841:ℤ) = 29^2 ∧ (841:ℤ) - 41 = 2 * 20^2 := by
  grind

/-- THE TRUTH GATE (driver-appended): this file closes only if the named
theorem proves exactly the frozen obligation. -/
theorem _frozen_truth_gate :
    _closer_frozen_stmt :=
  dance_cable_wilder_bsd_r2_E41_descent

#print axioms dance_cable_wilder_bsd_r2_E41_descent
