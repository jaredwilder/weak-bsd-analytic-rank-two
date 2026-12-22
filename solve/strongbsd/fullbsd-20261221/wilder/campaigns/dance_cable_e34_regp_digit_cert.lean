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
    ((3*5^2 + 4*5^3 : ℕ) % 5^2 = 0 ∧ (3*5^2 + 4*5^3 : ℕ) % 5^3 ≠ 0) ∧ ((7*13^2 + 11*13^3 : ℕ) % 13^2 = 0 ∧ (7*13^2 + 11*13^3 : ℕ) % 13^3 ≠ 0) ∧ ((7*29^2 + 26*29^3 : ℕ) % 29^2 = 0 ∧ (7*29^2 + 26*29^3 : ℕ) % 29^3 ≠ 0) ∧ ((2*37^2 + 25*37^3 : ℕ) % 37^2 = 0 ∧ (2*37^2 + 25*37^3 : ℕ) % 37^3 ≠ 0) ∧ ((36*41^2 + 26*41^3 : ℕ) % 41^2 = 0 ∧ (36*41^2 + 26*41^3 : ℕ) % 41^3 ≠ 0) ∧ ((20*53^2 + 4*53^3 : ℕ) % 53^2 = 0 ∧ (20*53^2 + 4*53^3 : ℕ) % 53^3 ≠ 0) ∧ ((42*61^3 + 38*61^4 : ℕ) % 61^3 = 0 ∧ (42*61^3 + 38*61^4 : ℕ) % 61^4 ≠ 0) ∧ ((4*73^2 + 21*73^3 : ℕ) % 73^2 = 0 ∧ (4*73^2 + 21*73^3 : ℕ) % 73^3 ≠ 0) ∧ ((88*89^2 + 54*89^3 : ℕ) % 89^2 = 0 ∧ (88*89^2 + 54*89^3 : ℕ) % 89^3 ≠ 0) ∧ ((2*97^2 + 17*97^3 : ℕ) % 97^2 = 0 ∧ (2*97^2 + 17*97^3 : ℕ) % 97^3 ≠ 0)

-- _closer_preamble (driver-prepended: environment + sealed children)

theorem dance_cable_e34_regp_digit_cert :
    ((3*5^2 + 4*5^3 : ℕ) % 5^2 = 0 ∧ (3*5^2 + 4*5^3 : ℕ) % 5^3 ≠ 0) ∧ ((7*13^2 + 11*13^3 : ℕ) % 13^2 = 0 ∧ (7*13^2 + 11*13^3 : ℕ) % 13^3 ≠ 0) ∧ ((7*29^2 + 26*29^3 : ℕ) % 29^2 = 0 ∧ (7*29^2 + 26*29^3 : ℕ) % 29^3 ≠ 0) ∧ ((2*37^2 + 25*37^3 : ℕ) % 37^2 = 0 ∧ (2*37^2 + 25*37^3 : ℕ) % 37^3 ≠ 0) ∧ ((36*41^2 + 26*41^3 : ℕ) % 41^2 = 0 ∧ (36*41^2 + 26*41^3 : ℕ) % 41^3 ≠ 0) ∧ ((20*53^2 + 4*53^3 : ℕ) % 53^2 = 0 ∧ (20*53^2 + 4*53^3 : ℕ) % 53^3 ≠ 0) ∧ ((42*61^3 + 38*61^4 : ℕ) % 61^3 = 0 ∧ (42*61^3 + 38*61^4 : ℕ) % 61^4 ≠ 0) ∧ ((4*73^2 + 21*73^3 : ℕ) % 73^2 = 0 ∧ (4*73^2 + 21*73^3 : ℕ) % 73^3 ≠ 0) ∧ ((88*89^2 + 54*89^3 : ℕ) % 89^2 = 0 ∧ (88*89^2 + 54*89^3 : ℕ) % 89^3 ≠ 0) ∧ ((2*97^2 + 17*97^3 : ℕ) % 97^2 = 0 ∧ (2*97^2 + 17*97^3 : ℕ) % 97^3 ≠ 0) := by
  grind

/-- THE TRUTH GATE (driver-appended): this file closes only if the named
theorem proves exactly the frozen obligation. -/
theorem _frozen_truth_gate :
    _closer_frozen_stmt :=
  dance_cable_e34_regp_digit_cert

#print axioms dance_cable_e34_regp_digit_cert
