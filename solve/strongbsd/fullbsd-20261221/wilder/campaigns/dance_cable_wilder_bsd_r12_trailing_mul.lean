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
    ∀ (f g : ℂ → ℂ) (hf : MeromorphicAt f 1) (hg : AnalyticAt ℂ g 1) (hne : g 1 ≠ 0), meromorphicTrailingCoeffAt (f * g) 1 = meromorphicTrailingCoeffAt f 1 * g 1

-- _closer_preamble (driver-prepended: environment + sealed children)

theorem dance_cable_wilder_bsd_r12_trailing_mul :
    ∀ (f g : ℂ → ℂ) (hf : MeromorphicAt f 1) (hg : AnalyticAt ℂ g 1) (hne : g 1 ≠ 0), meromorphicTrailingCoeffAt (f * g) 1 = meromorphicTrailingCoeffAt f 1 * g 1 := by
  intro f g hf hg hne
  rw [MeromorphicAt.meromorphicTrailingCoeffAt_mul hf hg.meromorphicAt, AnalyticAt.meromorphicTrailingCoeffAt_of_ne_zero hg hne]

/-- THE TRUTH GATE (driver-appended): this file closes only if the named
theorem proves exactly the frozen obligation. -/
theorem _frozen_truth_gate :
    _closer_frozen_stmt :=
  dance_cable_wilder_bsd_r12_trailing_mul

#print axioms dance_cable_wilder_bsd_r12_trailing_mul
