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
    ∀ (LE LD LE1 LE2 LD1 : ℂ → ℂ) (LE3 Ω Reg : ℂ) (hE : ∀ s, HasDerivAt LE (LE1 s) s) (hE1 : HasDerivAt LE1 (LE2 1) 1) (hD : ∀ s, HasDerivAt LD (LD1 s) s) (hD1 : HasDerivAt LD1 LE3 1) (h0 : LE 1 = 0) (h1 : LE1 1 = 0) (H_rat : LE2 1 = 2 * Ω * Reg), ∃ c : ℚ, HasDerivAt (fun s => LE1 s * LD s + LE s * LD1 s) ((c : ℂ) * Ω * Reg * LD 1) 1 ∧ ∀ s, HasDerivAt (fun s => LE s * LD s) (LE1 s * LD s + LE s * LD1 s) s

-- _closer_preamble (driver-prepended: environment + sealed children)

theorem dance_cable_wilder_bsd_r2_E34_twisted_of_rat_c2 :
    ∀ (LE LD LE1 LE2 LD1 : ℂ → ℂ) (LE3 Ω Reg : ℂ) (hE : ∀ s, HasDerivAt LE (LE1 s) s) (hE1 : HasDerivAt LE1 (LE2 1) 1) (hD : ∀ s, HasDerivAt LD (LD1 s) s) (hD1 : HasDerivAt LD1 LE3 1) (h0 : LE 1 = 0) (h1 : LE1 1 = 0) (H_rat : LE2 1 = 2 * Ω * Reg), ∃ c : ℚ, HasDerivAt (fun s => LE1 s * LD s + LE s * LD1 s) ((c : ℂ) * Ω * Reg * LD 1) 1 ∧ ∀ s, HasDerivAt (fun s => LE s * LD s) (LE1 s * LD s + LE s * LD1 s) s := by
  intro LE LD LE1 LE2 LD1 LE3 Ω Reg hE hE1 hD hD1 h0 h1 H_rat
  refine ⟨2, ?_, fun s => (hE s).mul (hD s)⟩
  have := ((hE1).mul (hD 1)).add ((hE 1).mul hD1)
  convert this using 1
  rw [h0, h1, H_rat]; push_cast; ring

/-- THE TRUTH GATE (driver-appended): this file closes only if the named
theorem proves exactly the frozen obligation. -/
theorem _frozen_truth_gate :
    _closer_frozen_stmt :=
  dance_cable_wilder_bsd_r2_E34_twisted_of_rat_c2

#print axioms dance_cable_wilder_bsd_r2_E34_twisted_of_rat_c2
