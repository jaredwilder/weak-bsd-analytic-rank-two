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
    ∀ (L LD : ℂ → ℂ) (hL : AnalyticAt ℂ L 1) (h3 : analyticOrderAt L 1 = 3) (hD : AnalyticAt ℂ LD 1) (hne : LD 1 ≠ 0), ∃ g : ℂ → ℂ, AnalyticAt ℂ g 1 ∧ g 1 ≠ 0 ∧ meromorphicTrailingCoeffAt (L * LD) 1 = g 1 * LD 1

-- _closer_preamble (driver-prepended: environment + sealed children)

theorem dance_cable_wilder_bsd_r45_order3_lead :
    ∀ (L LD : ℂ → ℂ) (hL : AnalyticAt ℂ L 1) (h3 : analyticOrderAt L 1 = 3) (hD : AnalyticAt ℂ LD 1) (hne : LD 1 ≠ 0), ∃ g : ℂ → ℂ, AnalyticAt ℂ g 1 ∧ g 1 ≠ 0 ∧ meromorphicTrailingCoeffAt (L * LD) 1 = g 1 * LD 1 := by
  intro L LD hL h3 hD hne
  obtain ⟨g, hg, hg0, hev⟩ := (hL.analyticOrderAt_eq_natCast (n := 3)).mp (by exact_mod_cast h3)
  refine ⟨g, hg, hg0, ?_⟩
  rw [MeromorphicAt.meromorphicTrailingCoeffAt_mul hL.meromorphicAt hD.meromorphicAt, AnalyticAt.meromorphicTrailingCoeffAt_of_ne_zero hD hne]
  congr 1
  exact AnalyticAt.meromorphicTrailingCoeffAt_of_ne_zero_of_eq_nhdsNE (n := 3) hg hg0 (hev.filter_mono nhdsWithin_le_nhds)

/-- THE TRUTH GATE (driver-appended): this file closes only if the named
theorem proves exactly the frozen obligation. -/
theorem _frozen_truth_gate :
    _closer_frozen_stmt :=
  dance_cable_wilder_bsd_r45_order3_lead

#print axioms dance_cable_wilder_bsd_r45_order3_lead
