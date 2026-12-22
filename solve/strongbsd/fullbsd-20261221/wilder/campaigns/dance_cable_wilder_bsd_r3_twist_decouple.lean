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
    ∀ (L LD g : ℂ → ℂ) (c Om Reg : ℂ) (hfac : ∀ z, L z = (z - 1)^3 * g z) (hbsd : g 1 = c * Om * Reg), (∀ z, L z * LD z = (z - 1)^3 * (g z * LD z)) ∧ g 1 * LD 1 = c * Om * Reg * LD 1

-- _closer_preamble (driver-prepended: environment + sealed children)

theorem dance_cable_wilder_bsd_r3_twist_decouple :
    ∀ (L LD g : ℂ → ℂ) (c Om Reg : ℂ) (hfac : ∀ z, L z = (z - 1)^3 * g z) (hbsd : g 1 = c * Om * Reg), (∀ z, L z * LD z = (z - 1)^3 * (g z * LD z)) ∧ g 1 * LD 1 = c * Om * Reg * LD 1 := by
  intro L LD g c Om Reg hfac hbsd
  grind

/-- THE TRUTH GATE (driver-appended): this file closes only if the named
theorem proves exactly the frozen obligation. -/
theorem _frozen_truth_gate :
    _closer_frozen_stmt :=
  dance_cable_wilder_bsd_r3_twist_decouple

#print axioms dance_cable_wilder_bsd_r3_twist_decouple
