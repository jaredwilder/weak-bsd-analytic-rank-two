import VariableCellSound
/-!
SOLVE campaign: 72 independently kernel-checked variable-error
signed Fourier lower cells with ε=10000 in the first 52 original
cells and ε=1/10000 in the last 20 coarse cells.
Every generated integer d is checked directly by decide, including
the RIGHT error scale; no numerical-data oracle.
-/
namespace GPT6FastHarness
open FearlessGridWitness
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

def hybridErrorInt (i:ℕ) : ℤ :=
  if i < 52 then 10000 * FearlessGridWitness.S
  else FearlessGridWitness.S / 10000

theorem hybrid_error_normalization (i:ℕ) :
    hybridTailError i =
      ((hybridErrorInt i:ℤ):ℝ)/(FearlessGridWitness.S:ℝ) := by
  by_cases h : i<52
  · norm_num [hybridTailError,hybridErrorInt,h,FearlessGridWitness.S]
  · norm_num [hybridTailError,hybridErrorInt,h,FearlessGridWitness.S]

theorem hybrid_all_72_variable_error_cells_valid
    (i:ℕ) (hi:i<72) :
    validWithError (hybridCell i) (hybridErrorInt i) := by
  interval_cases i <;> decide

#print axioms hybrid_error_normalization
#print axioms hybrid_all_72_variable_error_cells_valid
end GPT6FastHarness
