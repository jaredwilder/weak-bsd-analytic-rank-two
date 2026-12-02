import Mathlib
/-! /solve run 5 step 15 (/jspace): PRIME -> PLACE. For a place v of 𝓞 ℚ with primesEquiv v = p:
v.asIdeal = (p), and an integer n is in v iff p ∣ n. Removes every ideal hypothesis from the E32 chain. -/
open IsDedekindDomain NumberField

theorem place_asIdeal_eq (v : HeightOneSpectrum (𝓞 ℚ)) :
    v.asIdeal = Ideal.span {(((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ) : 𝓞 ℚ)} := by
  set e := Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)
  have h := Rat.HeightOneSpectrum.span_natGenerator v
  have h2 : v.asIdeal = (v.asIdeal.map e).map e.symm := by
    first
      | (rw [Ideal.map_symm]; exact (Ideal.comap_map_of_bijective _ e.bijective).symm)
      | (ext x; simp [Ideal.mem_map_of_equiv])
      | (ext x; constructor
         · intro hx; exact Ideal.mem_map_of_mem _ (by simpa using Ideal.mem_map_of_mem (e : 𝓞 ℚ →+* ℤ) hx)
         · intro hx; simpa using hx)
  rw [h2, ← h, Ideal.map_span, Set.image_singleton]
  congr 2
  rw [RingEquiv.symm_apply_eq]
  simp
  rfl

theorem int_mem_place_iff (v : HeightOneSpectrum (𝓞 ℚ)) (n : ℤ) :
    (n : 𝓞 ℚ) ∈ v.asIdeal ↔ ((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ) ∣ n := by
  rw [place_asIdeal_eq, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨c, hc⟩
    have := congrArg Rat.ringOfIntegersEquiv hc
    simp only [map_mul, map_intCast] at this
    exact ⟨_, this⟩
  · rintro ⟨c, rfl⟩
    exact ⟨c, by push_cast; ring⟩
