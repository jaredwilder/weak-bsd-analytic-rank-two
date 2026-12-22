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
    ∀ (g : ℂ → ℂ) (hg : AnalyticAt ℂ g 1) (hne : g 1 ≠ 0), meromorphicTrailingCoeffAt ((fun z : ℂ => z - 1) * (fun z : ℂ => z - 1) * (fun z : ℂ => z - 1) * g) 1 = g 1

-- _closer_preamble (driver-prepended: environment + sealed children)

theorem dance_cable_wilder_bsd_r17_order3_lead_b :
    ∀ (g : ℂ → ℂ) (hg : AnalyticAt ℂ g 1) (hne : g 1 ≠ 0), meromorphicTrailingCoeffAt ((fun z : ℂ => z - 1) * (fun z : ℂ => z - 1) * (fun z : ℂ => z - 1) * g) 1 = g 1 := by
  intro g hg hne
  have hl : MeromorphicAt (fun z : ℂ => z - 1) 1 := (analyticAt_id.sub analyticAt_const).meromorphicAt
  rw [MeromorphicAt.meromorphicTrailingCoeffAt_mul ((hl.mul hl).mul hl) hg.meromorphicAt, MeromorphicAt.meromorphicTrailingCoeffAt_mul (hl.mul hl) hl, MeromorphicAt.meromorphicTrailingCoeffAt_mul hl hl, AnalyticAt.meromorphicTrailingCoeffAt_of_ne_zero hg hne]
  classical
  rw [meromorphicTrailingCoeffAt_id_sub_const]
  simp

/-- THE TRUTH GATE (driver-appended): this file closes only if the named
theorem proves exactly the frozen obligation. -/
theorem _frozen_truth_gate :
    _closer_frozen_stmt :=
  dance_cable_wilder_bsd_r17_order3_lead_b

#print axioms dance_cable_wilder_bsd_r17_order3_lead_b
