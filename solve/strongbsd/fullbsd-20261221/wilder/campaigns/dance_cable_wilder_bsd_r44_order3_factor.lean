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
    ∀ (L : ℂ → ℂ) (hL : AnalyticAt ℂ L 1) (h3 : analyticOrderAt L 1 = 3), ∃ g : ℂ → ℂ, AnalyticAt ℂ g 1 ∧ g 1 ≠ 0 ∧ ∀ᶠ z in nhds 1, L z = (z - 1) ^ 3 • g z

-- _closer_preamble (driver-prepended: environment + sealed children)

theorem dance_cable_wilder_bsd_r44_order3_factor :
    ∀ (L : ℂ → ℂ) (hL : AnalyticAt ℂ L 1) (h3 : analyticOrderAt L 1 = 3), ∃ g : ℂ → ℂ, AnalyticAt ℂ g 1 ∧ g 1 ≠ 0 ∧ ∀ᶠ z in nhds 1, L z = (z - 1) ^ 3 • g z := by
  intro L hL h3
  exact (hL.analyticOrderAt_eq_natCast (n := 3)).mp (by exact_mod_cast h3)

/-- THE TRUTH GATE (driver-appended): this file closes only if the named
theorem proves exactly the frozen obligation. -/
theorem _frozen_truth_gate :
    _closer_frozen_stmt :=
  dance_cable_wilder_bsd_r44_order3_factor

#print axioms dance_cable_wilder_bsd_r44_order3_factor
