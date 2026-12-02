import Mathlib
/-! /solve run 5 step 3 (/jspace): adicCompletionIntegers is Valued.v.valuationSubring, so it is
`Valuation.Integers` for Valued.v - the two hypotheses of s5t2 for free. -/
open IsDedekindDomain WithZero

variable (v : HeightOneSpectrum ℤ)

theorem completion_integers :
    (Valued.v : Valuation (v.adicCompletion ℚ) ℤᵐ⁰).Integers (v.adicCompletionIntegers ℚ) := by
  exact HeightOneSpectrum.adicCompletionIntegers.integers ℚ v

theorem completion_unit_iff (x : v.adicCompletionIntegers ℚ) :
    IsUnit x ↔ Valued.v (x : v.adicCompletion ℚ) = 1 :=
  (completion_integers v).isUnit_iff_valuation_eq_one

theorem completion_le_one (x : v.adicCompletionIntegers ℚ) :
    Valued.v (x : v.adicCompletion ℚ) ≤ 1 :=
  (completion_integers v).2 x
