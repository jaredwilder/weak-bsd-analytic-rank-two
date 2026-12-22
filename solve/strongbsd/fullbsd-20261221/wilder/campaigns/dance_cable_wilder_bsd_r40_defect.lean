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
    ∀ (c sha tam tors : ℚ) (hc : c = 1) (hsha : sha = 1) (htam : tam = 1) (htors : tors = 1), ∀ p : ℕ, p.Prime → padicValRat p (c * tors ^ 2 / (sha * tam)) = 0

-- _closer_preamble (driver-prepended: environment + sealed children)

theorem dance_cable_wilder_bsd_r40_defect :
    ∀ (c sha tam tors : ℚ) (hc : c = 1) (hsha : sha = 1) (htam : tam = 1) (htors : tors = 1), ∀ p : ℕ, p.Prime → padicValRat p (c * tors ^ 2 / (sha * tam)) = 0 := by
  intro c sha tam tors hc hsha htam htors
  aesop

/-- THE TRUTH GATE (driver-appended): this file closes only if the named
theorem proves exactly the frozen obligation. -/
theorem _frozen_truth_gate :
    _closer_frozen_stmt :=
  dance_cable_wilder_bsd_r40_defect

#print axioms dance_cable_wilder_bsd_r40_defect
