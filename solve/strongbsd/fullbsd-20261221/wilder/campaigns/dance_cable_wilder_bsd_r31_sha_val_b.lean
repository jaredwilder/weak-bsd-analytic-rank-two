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
    padicValNat 5 25 = 2 ∧ padicValNat 11 121 = 2 ∧ padicValNat 3 81 = 4 ∧ padicValNat 2 256 = 8

-- _closer_preamble (driver-prepended: environment + sealed children)

theorem dance_cable_wilder_bsd_r31_sha_val_b :
    padicValNat 5 25 = 2 ∧ padicValNat 11 121 = 2 ∧ padicValNat 3 81 = 4 ∧ padicValNat 2 256 = 8 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show (25:ℕ) = 5 ^ 2 by norm_num, padicValNat.prime_pow]
  · rw [show (121:ℕ) = 11 ^ 2 by norm_num, padicValNat.prime_pow]
  · rw [show (81:ℕ) = 3 ^ 4 by norm_num, padicValNat.prime_pow]
  · rw [show (256:ℕ) = 2 ^ 8 by norm_num, padicValNat.prime_pow]

/-- THE TRUTH GATE (driver-appended): this file closes only if the named
theorem proves exactly the frozen obligation. -/
theorem _frozen_truth_gate :
    _closer_frozen_stmt :=
  dance_cable_wilder_bsd_r31_sha_val_b

#print axioms dance_cable_wilder_bsd_r31_sha_val_b
