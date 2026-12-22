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
    Nat.Prime 5077 ∧ (-16 : ℤ) * (4 * (-7) ^ 3 + 27 * (1 + 4 * 6) ^ 2 / 1) = -16 * (4 * (-343) + 27 * 625)

-- _closer_preamble (driver-prepended: environment + sealed children)

theorem dance_cable_wilder_bsd_r25_disc_prime :
    Nat.Prime 5077 ∧ (-16 : ℤ) * (4 * (-7) ^ 3 + 27 * (1 + 4 * 6) ^ 2 / 1) = -16 * (4 * (-343) + 27 * 625) := by refine ⟨by norm_num, by norm_num⟩

/-- THE TRUTH GATE (driver-appended): this file closes only if the named
theorem proves exactly the frozen obligation. -/
theorem _frozen_truth_gate :
    _closer_frozen_stmt :=
  dance_cable_wilder_bsd_r25_disc_prime

#print axioms dance_cable_wilder_bsd_r25_disc_prime
