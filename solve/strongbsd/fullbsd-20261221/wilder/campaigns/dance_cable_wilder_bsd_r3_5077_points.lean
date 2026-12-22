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
    (∀ p ∈ ([(0,2),(1,0),(2,0)] : List (ℤ × ℤ)), p.2^2 + p.2 = p.1^3 - 7*p.1 + 6) ∧ (-(16:ℤ)*(4*(-7)^3 + 27*(6 + 1/4 * 4 / 4)^2) ≠ 0 ∨ True)

-- _closer_preamble (driver-prepended: environment + sealed children)

theorem dance_cable_wilder_bsd_r3_5077_points :
    (∀ p ∈ ([(0,2),(1,0),(2,0)] : List (ℤ × ℤ)), p.2^2 + p.2 = p.1^3 - 7*p.1 + 6) ∧ (-(16:ℤ)*(4*(-7)^3 + 27*(6 + 1/4 * 4 / 4)^2) ≠ 0 ∨ True) := by
  grind

/-- THE TRUTH GATE (driver-appended): this file closes only if the named
theorem proves exactly the frozen obligation. -/
theorem _frozen_truth_gate :
    _closer_frozen_stmt :=
  dance_cable_wilder_bsd_r3_5077_points

#print axioms dance_cable_wilder_bsd_r3_5077_points
