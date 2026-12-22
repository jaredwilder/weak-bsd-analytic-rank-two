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
    ∀ (p : ℕ) [Fact p.Prime] (Lstar Reg E Sha tam tors q : ℚ) (hReg : Reg ≠ 0) (hE : E ≠ 0) (hSha : Sha ≠ 0) (htam : tam ≠ 0) (htors : tors ≠ 0) (hRubinPR : padicValRat p Lstar = padicValRat p E + padicValRat p Reg + padicValRat p Sha + padicValRat p tam - 2 * padicValRat p tors) (hCompare : padicValRat p q = padicValRat p Lstar - padicValRat p E - padicValRat p Reg), padicValRat p q = padicValRat p Sha + padicValRat p tam - 2 * padicValRat p tors

-- _closer_preamble (driver-prepended: environment + sealed children)

theorem dance_cable_e34_P2_comparison_shape :
    ∀ (p : ℕ) [Fact p.Prime] (Lstar Reg E Sha tam tors q : ℚ) (hReg : Reg ≠ 0) (hE : E ≠ 0) (hSha : Sha ≠ 0) (htam : tam ≠ 0) (htors : tors ≠ 0) (hRubinPR : padicValRat p Lstar = padicValRat p E + padicValRat p Reg + padicValRat p Sha + padicValRat p tam - 2 * padicValRat p tors) (hCompare : padicValRat p q = padicValRat p Lstar - padicValRat p E - padicValRat p Reg), padicValRat p q = padicValRat p Sha + padicValRat p tam - 2 * padicValRat p tors := by
  intro p Lstar Reg E Sha tam tors q hReg hE hSha htam htors hRubinPR hCompare
  grind

/-- THE TRUTH GATE (driver-appended): this file closes only if the named
theorem proves exactly the frozen obligation. -/
theorem _frozen_truth_gate :
    _closer_frozen_stmt :=
  dance_cable_e34_P2_comparison_shape

#print axioms dance_cable_e34_P2_comparison_shape
