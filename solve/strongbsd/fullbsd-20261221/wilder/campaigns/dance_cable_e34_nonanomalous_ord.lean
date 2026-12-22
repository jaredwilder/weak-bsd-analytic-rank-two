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
    ((-2:ℤ) - 1) % 5 ≠ 0 ∧ (((5:ℤ) + 1 - (-2)) % 5 ≠ 0) ∧ ((-6:ℤ) - 1) % 13 ≠ 0 ∧ (((13:ℤ) + 1 - (-6)) % 13 ≠ 0) ∧ ((-10:ℤ) - 1) % 29 ≠ 0 ∧ (((29:ℤ) + 1 - (-10)) % 29 ≠ 0) ∧ ((-2:ℤ) - 1) % 37 ≠ 0 ∧ (((37:ℤ) + 1 - (-2)) % 37 ≠ 0) ∧ ((-10:ℤ) - 1) % 41 ≠ 0 ∧ (((41:ℤ) + 1 - (-10)) % 41 ≠ 0) ∧ ((-14:ℤ) - 1) % 53 ≠ 0 ∧ (((53:ℤ) + 1 - (-14)) % 53 ≠ 0) ∧ ((-10:ℤ) - 1) % 61 ≠ 0 ∧ (((61:ℤ) + 1 - (-10)) % 61 ≠ 0) ∧ ((6:ℤ) - 1) % 73 ≠ 0 ∧ (((73:ℤ) + 1 - (6)) % 73 ≠ 0) ∧ ((10:ℤ) - 1) % 89 ≠ 0 ∧ (((89:ℤ) + 1 - (10)) % 89 ≠ 0) ∧ ((-18:ℤ) - 1) % 97 ≠ 0 ∧ (((97:ℤ) + 1 - (-18)) % 97 ≠ 0)

-- _closer_preamble (driver-prepended: environment + sealed children)

theorem dance_cable_e34_nonanomalous_ord :
    ((-2:ℤ) - 1) % 5 ≠ 0 ∧ (((5:ℤ) + 1 - (-2)) % 5 ≠ 0) ∧ ((-6:ℤ) - 1) % 13 ≠ 0 ∧ (((13:ℤ) + 1 - (-6)) % 13 ≠ 0) ∧ ((-10:ℤ) - 1) % 29 ≠ 0 ∧ (((29:ℤ) + 1 - (-10)) % 29 ≠ 0) ∧ ((-2:ℤ) - 1) % 37 ≠ 0 ∧ (((37:ℤ) + 1 - (-2)) % 37 ≠ 0) ∧ ((-10:ℤ) - 1) % 41 ≠ 0 ∧ (((41:ℤ) + 1 - (-10)) % 41 ≠ 0) ∧ ((-14:ℤ) - 1) % 53 ≠ 0 ∧ (((53:ℤ) + 1 - (-14)) % 53 ≠ 0) ∧ ((-10:ℤ) - 1) % 61 ≠ 0 ∧ (((61:ℤ) + 1 - (-10)) % 61 ≠ 0) ∧ ((6:ℤ) - 1) % 73 ≠ 0 ∧ (((73:ℤ) + 1 - (6)) % 73 ≠ 0) ∧ ((10:ℤ) - 1) % 89 ≠ 0 ∧ (((89:ℤ) + 1 - (10)) % 89 ≠ 0) ∧ ((-18:ℤ) - 1) % 97 ≠ 0 ∧ (((97:ℤ) + 1 - (-18)) % 97 ≠ 0) := by
  grind

/-- THE TRUTH GATE (driver-appended): this file closes only if the named
theorem proves exactly the frozen obligation. -/
theorem _frozen_truth_gate :
    _closer_frozen_stmt :=
  dance_cable_e34_nonanomalous_ord

#print axioms dance_cable_e34_nonanomalous_ord
