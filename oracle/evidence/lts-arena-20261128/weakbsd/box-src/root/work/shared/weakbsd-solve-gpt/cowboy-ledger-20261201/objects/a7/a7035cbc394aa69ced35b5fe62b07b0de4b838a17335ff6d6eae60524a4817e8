import Mathlib

/-! /solve run 4 step 18 (/thinkbigger): v(2) = exp(-1), v(3) = 1 at the prime (2), in Mathlib's own
HeightOneSpectrum valuation - the last input of "E32 is additive at 2". Stated for any Dedekind R with
v = (r), so it applies over ℤ and over 𝓞 ℚ alike. -/

open IsDedekindDomain WithZero

theorem valuation_gen_eq {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type*} [Field K]
    [Algebra R K] [IsFractionRing R K] (v : HeightOneSpectrum R) {r : R} (hr : r ≠ 0)
    (hv : v.asIdeal = Ideal.span {r}) :
    HeightOneSpectrum.valuation K v (algebraMap R K r) = exp (-1 : ℤ) := by
  rw [HeightOneSpectrum.valuation_of_algebraMap]
  exact HeightOneSpectrum.intValuation_singleton v hr hv

theorem valuation_unit_eq_one {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type*} [Field K]
    [Algebra R K] [IsFractionRing R K] (v : HeightOneSpectrum R) {s : R} (hs : s ∉ v.asIdeal) :
    HeightOneSpectrum.valuation K v (algebraMap R K s) = 1 := by
  rw [HeightOneSpectrum.valuation_of_algebraMap]
  exact HeightOneSpectrum.intValuation_eq_one_iff.2 hs

/-- Over ℤ: at the prime (2), v(2) = exp(-1) and v(3) = 1, hence (s4j17) v(Δ_E32) = exp(-6),
v(c₄) = exp(-4). -/
theorem two_three_at_two (v : HeightOneSpectrum ℤ) (hv : v.asIdeal = Ideal.span {(2 : ℤ)}) :
    HeightOneSpectrum.valuation ℚ v 2 = exp (-1 : ℤ) ∧ HeightOneSpectrum.valuation ℚ v 3 = 1 := by
  refine ⟨by simpa using valuation_gen_eq (K := ℚ) v (r := 2) (by norm_num) hv, ?_⟩
  have h3 : (3 : ℤ) ∉ v.asIdeal := by
    rw [hv, Ideal.mem_span_singleton]; decide
  simpa using valuation_unit_eq_one (K := ℚ) v h3
