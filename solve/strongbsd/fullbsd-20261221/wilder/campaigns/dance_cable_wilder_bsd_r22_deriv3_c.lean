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
    iteratedDeriv 3 (fun z : ℂ => (z - 1) ^ 3) 1 = 6

-- _closer_preamble (driver-prepended: environment + sealed children)

theorem dance_cable_wilder_bsd_r22_deriv3_c :
    iteratedDeriv 3 (fun z : ℂ => (z - 1) ^ 3) 1 = 6 := by
  have h1 : deriv (fun z : ℂ => (z - 1) ^ 3) = fun z => 3 * (z - 1) ^ 2 := by
    funext z
    have := ((hasDerivAt_id z).sub_const (1:ℂ)).pow 3
    simpa using this.deriv
  have h2 : deriv (fun z : ℂ => 3 * (z - 1) ^ 2) = fun z => 6 * (z - 1) := by
    funext z
    have := (((hasDerivAt_id z).sub_const (1:ℂ)).pow 2).const_mul (3:ℂ)
    convert this.deriv using 1 <;> first | rfl | (simp; try ring) | ring
  have h3 : deriv (fun z : ℂ => 6 * (z - 1)) = fun _ => 6 := by
    funext z
    have := ((hasDerivAt_id z).sub_const (1:ℂ)).const_mul (6:ℂ)
    convert this.deriv using 1 <;> first | rfl | (simp; try ring) | ring
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, h1, h2, h3]

/-- THE TRUTH GATE (driver-appended): this file closes only if the named
theorem proves exactly the frozen obligation. -/
theorem _frozen_truth_gate :
    _closer_frozen_stmt :=
  dance_cable_wilder_bsd_r22_deriv3_c

#print axioms dance_cable_wilder_bsd_r22_deriv3_c
