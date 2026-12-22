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
    ((Finset.univ.filter (fun xy : ZMod 37 × ZMod 37 => xy.2^2 = xy.1^3 - 1156*xy.1)).card = 39) ∧ ((Finset.univ.filter (fun xy : ZMod 41 × ZMod 41 => xy.2^2 = xy.1^3 - 1156*xy.1)).card = 51)

-- _closer_preamble (driver-prepended: environment + sealed children)

theorem dance_cable_e34_ap_ord_37_41 :
    ((Finset.univ.filter (fun xy : ZMod 37 × ZMod 37 => xy.2^2 = xy.1^3 - 1156*xy.1)).card = 39) ∧ ((Finset.univ.filter (fun xy : ZMod 41 × ZMod 41 => xy.2^2 = xy.1^3 - 1156*xy.1)).card = 51) := by
  aesop

/-- THE TRUTH GATE (driver-appended): this file closes only if the named
theorem proves exactly the frozen obligation. -/
theorem _frozen_truth_gate :
    _closer_frozen_stmt :=
  dance_cable_e34_ap_ord_37_41

#print axioms dance_cable_e34_ap_ord_37_41
