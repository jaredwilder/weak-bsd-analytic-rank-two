import Mathlib

/-! /solve run 2 step 14 (/thinkbigger) shot: the lifting lemma that packages C as a VariableChange over R.
An element of K with valuation ≤ 1 lifts to R; with valuation exactly 1 it lifts to a unit of R. -/

open IsDedekindDomain IsDiscreteValuationRing

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

theorem exists_lift_of_valuation_le_one (x : K)
    (hx : HeightOneSpectrum.valuation K (maximalIdeal R) x ≤ 1) :
    ∃ r : R, algebraMap R K r = x := by
  exact exists_lift_of_le_one hx

theorem exists_unit_lift_of_valuation_eq_one (x : K)
    (hx : HeightOneSpectrum.valuation K (maximalIdeal R) x = 1) :
    ∃ u : Rˣ, algebraMap R K u = x := by
  obtain ⟨r, hr⟩ := exists_lift_of_valuation_le_one R x hx.le
  have hval : HeightOneSpectrum.valuation K (maximalIdeal R) (algebraMap R K r) = 1 := by rw [hr, hx]
  have hunit : IsUnit r := by
    by_contra hnu
    have hmem : r ∈ (maximalIdeal R).asIdeal := by
      simpa [maximalIdeal] using (IsLocalRing.mem_maximalIdeal r).2 hnu
    have := (HeightOneSpectrum.valuation_lt_one_iff_mem (K := K) (maximalIdeal R) r).2 hmem
    rw [hval] at this
    exact lt_irrefl _ this
  exact ⟨hunit.unit, by simpa using hr⟩
