import Mathlib

/-! kbk round 1/3: transport v(2) = exp(-1) into the completion ℚ_(2) with Mathlib's
valuedAdicCompletion_eq_valuation (found this round). -/

open IsDedekindDomain WithZero

theorem completion_val_two (v : HeightOneSpectrum ℤ) (hv : v.asIdeal = Ideal.span {(2 : ℤ)}) :
    Valued.v (2 : v.adicCompletion ℚ) = exp (-1 : ℤ) := by
  have h := HeightOneSpectrum.valuedAdicCompletion_eq_valuation (K := ℚ) v (2 : ℤ)
  rw [HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.intValuation_singleton v (by norm_num) hv] at h
  simpa using h

theorem completion_val_three (v : HeightOneSpectrum ℤ) (hv : v.asIdeal = Ideal.span {(2 : ℤ)}) :
    Valued.v (3 : v.adicCompletion ℚ) = 1 := by
  have h := HeightOneSpectrum.valuedAdicCompletion_eq_valuation (K := ℚ) v (3 : ℤ)
  rw [HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.intValuation_eq_one_iff.2 (by rw [hv, Ideal.mem_span_singleton]; decide)] at h
  simpa using h
