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
    ∀ [Fact (Nat.Prime 5)] [Fact (Nat.Prime 13)] [Fact (Nat.Prime 29)] [Fact (Nat.Prime 37)] [Fact (Nat.Prime 41)] [Fact (Nat.Prime 53)] [Fact (Nat.Prime 61)] [Fact (Nat.Prime 73)] [Fact (Nat.Prime 89)] [Fact (Nat.Prime 97)] (R5 : ℤ_[5]) (h5 : PadicInt.toZModPow 3 R5 = ((3*5^2 : ℕ) : ZMod (5^3))) (R13 : ℤ_[13]) (h13 : PadicInt.toZModPow 3 R13 = ((7*13^2 : ℕ) : ZMod (13^3))) (R29 : ℤ_[29]) (h29 : PadicInt.toZModPow 3 R29 = ((7*29^2 : ℕ) : ZMod (29^3))) (R37 : ℤ_[37]) (h37 : PadicInt.toZModPow 3 R37 = ((2*37^2 : ℕ) : ZMod (37^3))) (R41 : ℤ_[41]) (h41 : PadicInt.toZModPow 3 R41 = ((36*41^2 : ℕ) : ZMod (41^3))) (R53 : ℤ_[53]) (h53 : PadicInt.toZModPow 3 R53 = ((20*53^2 : ℕ) : ZMod (53^3))) (R61 : ℤ_[61]) (h61 : PadicInt.toZModPow 4 R61 = ((42*61^3 : ℕ) : ZMod (61^4))) (R73 : ℤ_[73]) (h73 : PadicInt.toZModPow 3 R73 = ((4*73^2 : ℕ) : ZMod (73^3))) (R89 : ℤ_[89]) (h89 : PadicInt.toZModPow 3 R89 = ((88*89^2 : ℕ) : ZMod (89^3))) (R97 : ℤ_[97]) (h97 : PadicInt.toZModPow 3 R97 = ((2*97^2 : ℕ) : ZMod (97^3))), R5 ≠ 0 ∧ R13 ≠ 0 ∧ R29 ≠ 0 ∧ R37 ≠ 0 ∧ R41 ≠ 0 ∧ R53 ≠ 0 ∧ R61 ≠ 0 ∧ R73 ≠ 0 ∧ R89 ≠ 0 ∧ R97 ≠ 0

-- _closer_preamble (driver-prepended: environment + sealed children)

theorem dance_cable_E34_padic_regulator_ne_zero :
    ∀ [Fact (Nat.Prime 5)] [Fact (Nat.Prime 13)] [Fact (Nat.Prime 29)] [Fact (Nat.Prime 37)] [Fact (Nat.Prime 41)] [Fact (Nat.Prime 53)] [Fact (Nat.Prime 61)] [Fact (Nat.Prime 73)] [Fact (Nat.Prime 89)] [Fact (Nat.Prime 97)] (R5 : ℤ_[5]) (h5 : PadicInt.toZModPow 3 R5 = ((3*5^2 : ℕ) : ZMod (5^3))) (R13 : ℤ_[13]) (h13 : PadicInt.toZModPow 3 R13 = ((7*13^2 : ℕ) : ZMod (13^3))) (R29 : ℤ_[29]) (h29 : PadicInt.toZModPow 3 R29 = ((7*29^2 : ℕ) : ZMod (29^3))) (R37 : ℤ_[37]) (h37 : PadicInt.toZModPow 3 R37 = ((2*37^2 : ℕ) : ZMod (37^3))) (R41 : ℤ_[41]) (h41 : PadicInt.toZModPow 3 R41 = ((36*41^2 : ℕ) : ZMod (41^3))) (R53 : ℤ_[53]) (h53 : PadicInt.toZModPow 3 R53 = ((20*53^2 : ℕ) : ZMod (53^3))) (R61 : ℤ_[61]) (h61 : PadicInt.toZModPow 4 R61 = ((42*61^3 : ℕ) : ZMod (61^4))) (R73 : ℤ_[73]) (h73 : PadicInt.toZModPow 3 R73 = ((4*73^2 : ℕ) : ZMod (73^3))) (R89 : ℤ_[89]) (h89 : PadicInt.toZModPow 3 R89 = ((88*89^2 : ℕ) : ZMod (89^3))) (R97 : ℤ_[97]) (h97 : PadicInt.toZModPow 3 R97 = ((2*97^2 : ℕ) : ZMod (97^3))), R5 ≠ 0 ∧ R13 ≠ 0 ∧ R29 ≠ 0 ∧ R37 ≠ 0 ∧ R41 ≠ 0 ∧ R53 ≠ 0 ∧ R61 ≠ 0 ∧ R73 ≠ 0 ∧ R89 ≠ 0 ∧ R97 ≠ 0 := by
  grind

/-- THE TRUTH GATE (driver-appended): this file closes only if the named
theorem proves exactly the frozen obligation. -/
theorem _frozen_truth_gate :
    _closer_frozen_stmt :=
  dance_cable_E34_padic_regulator_ne_zero

#print axioms dance_cable_E34_padic_regulator_ne_zero
