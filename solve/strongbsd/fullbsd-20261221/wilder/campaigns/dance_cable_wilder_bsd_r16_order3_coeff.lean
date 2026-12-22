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
    ∀ (g LD : ℂ → ℂ) (hg : AnalyticAt ℂ g 1) (hD : AnalyticAt ℂ LD 1) (hne : LD 1 ≠ 0), meromorphicTrailingCoeffAt ((fun z => (z - 1) ^ 3 * g z) * LD) 1 = meromorphicTrailingCoeffAt (fun z => (z - 1) ^ 3 * g z) 1 * LD 1

-- _closer_preamble (driver-prepended: environment + sealed children)

theorem dance_cable_wilder_bsd_r16_order3_coeff :
    ∀ (g LD : ℂ → ℂ) (hg : AnalyticAt ℂ g 1) (hD : AnalyticAt ℂ LD 1) (hne : LD 1 ≠ 0), meromorphicTrailingCoeffAt ((fun z => (z - 1) ^ 3 * g z) * LD) 1 = meromorphicTrailingCoeffAt (fun z => (z - 1) ^ 3 * g z) 1 * LD 1 := by
  intro g LD hg hD hne
  have hf : MeromorphicAt (fun z : ℂ => (z - 1) ^ 3 * g z) 1 := by
    exact (((analyticAt_id.sub analyticAt_const).pow 3).mul hg).meromorphicAt
  rw [MeromorphicAt.meromorphicTrailingCoeffAt_mul hf hD.meromorphicAt, AnalyticAt.meromorphicTrailingCoeffAt_of_ne_zero hD hne]

/-- THE TRUTH GATE (driver-appended): this file closes only if the named
theorem proves exactly the frozen obligation. -/
theorem _frozen_truth_gate :
    _closer_frozen_stmt :=
  dance_cable_wilder_bsd_r16_order3_coeff

#print axioms dance_cable_wilder_bsd_r16_order3_coeff
