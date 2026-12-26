import Mathlib

/-! Divisibility by pi^e is detected after localizing at (pi): if algebraMap c lies in (pi^e) L for an
abstract localization L of R at the prime (pi), then pi^e | c in R. Stated for an abstract IsLocalization
so the instance structure of L is generic. -/

theorem dvd_of_algebraMap_mem_span {R L : Type*} [CommRing R] [IsDomain R] [CommRing L] [Algebra R L]
    {π : R} (hπ : Prime π) [(Ideal.span {π}).IsPrime]
    [IsLocalization.AtPrime L (Ideal.span {π})] (e : ℕ) (c : R)
    (hc : algebraMap R L c ∈ Ideal.span {algebraMap R L (π ^ e)}) : π ^ e ∣ c := by
  have hmap : Ideal.span {algebraMap R L (π ^ e)} = Ideal.map (algebraMap R L) (Ideal.span {π ^ e}) := by
    rw [Ideal.map_span, Set.image_singleton]
  rw [hmap, IsLocalization.mem_map_algebraMap_iff (Ideal.span {π}).primeCompl] at hc
  obtain ⟨⟨⟨a, ha⟩, ⟨s, hs⟩⟩, h⟩ := hc
  simp only at h
  rw [← map_mul] at h
  obtain ⟨u, hu⟩ := (IsLocalization.eq_iff_exists (Ideal.span {π}).primeCompl L).mp h
  have hdvd : π ^ e ∣ (u : R) * (c * s) := by
    rw [hu]; exact Dvd.dvd.mul_left (Ideal.mem_span_singleton.mp ha) _
  have hnu : ¬ π ∣ (u : R) := fun h => u.2 (Ideal.mem_span_singleton.mpr h)
  have hns : ¬ π ∣ s := fun h => hs (Ideal.mem_span_singleton.mpr h)
  have h1 := hπ.pow_dvd_of_dvd_mul_left e hnu hdvd
  exact hπ.pow_dvd_of_dvd_mul_right e hns h1

#print axioms dvd_of_algebraMap_mem_span
