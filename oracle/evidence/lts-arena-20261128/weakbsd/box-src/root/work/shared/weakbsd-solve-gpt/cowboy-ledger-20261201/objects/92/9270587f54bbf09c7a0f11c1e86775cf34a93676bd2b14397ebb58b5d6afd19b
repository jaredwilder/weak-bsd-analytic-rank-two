
/- /solve#2 step 17 (/jspace): THE FAMILY, good reduction + integrality + Hecke recursion + the
UNCONDITIONAL count bridge for every E_n : y² = x³ - n²x at every p ∤ 2n. -/
section EnGood
open IsDedekindDomain NumberField WeierstrassCurve IsLocalRing

instance En_isIntegral (n : ℤ) (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ)) :
    WeierstrassCurve.IsIntegral (v.adicCompletionIntegers ℚ) ((EnQ n).baseChange (v.adicCompletion ℚ)) :=
  ⟨⟨⟨0, 0, 0, ((-(n ^ 2) : ℤ) : v.adicCompletionIntegers ℚ), 0⟩, by
    ext <;> simp only [EnQ, WeierstrassCurve.baseChange, WeierstrassCurve.map, map_zero, map_intCast] <;>
      first | rfl | norm_cast | (push_cast; rfl) | simp⟩⟩

theorem En_good_at (n : ℤ) (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    (hD : ((64 * n ^ 6 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ v.asIdeal) :
    (((EnQ n).baseChange (v.adicCompletion ℚ)).minimal (v.adicCompletionIntegers ℚ)).HasGoodReduction
      (v.adicCompletionIntegers ℚ) := by
  have hΔ : HeightOneSpectrum.valuation (v.adicCompletion ℚ)
      (maximalIdeal (v.adicCompletionIntegers ℚ)) ((EnQ n).baseChange (v.adicCompletion ℚ)).Δ = 1 := by
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, EnQ_Δ, map_intCast]
    exact dvr_val_unit v hD
  have hm := WeierstrassCurve.valuation_Δ_minimal_eq_one _ _ hΔ
  exact WeierstrassCurve.hasGoodReduction_of_valuation_Δ_eq_one _ _ hm

/-- 64n⁶ is a unit at p exactly when p ∤ 2n. -/
theorem En_disc_not_mem (n : ℤ) (p : ℕ) [hpF : Fact p.Prime] (hp2 : p ≠ 2) (hpn : ¬ (p : ℤ) ∣ n) :
    ((64 * n ^ 6 : ℤ) : NumberField.RingOfIntegers ℚ) ∉
      ((Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm ⟨p, hpF.out⟩).asIdeal := by
  set w := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm ⟨p, hpF.out⟩
  have hpv : (Rat.HeightOneSpectrum.primesEquiv w : ℕ) = p :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  intro hd
  rw [int_mem_place_iff, hpv] at hd
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hpF.out
  rcases hpz.dvd_or_dvd hd with h | h
  · have : (p : ℤ) ∣ 2 ^ 6 := by norm_num; exact h
    have h2 := hpz.dvd_of_dvd_pow this
    have : p ∣ 2 := by exact_mod_cast h2
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hpF.out Nat.prime_two).1 this)
  · exact hpn (hpz.dvd_of_dvd_pow h)

/-- **THE FAMILY COUNT BRIDGE, UNCONDITIONAL**: every E_n, every prime p ∤ 2n. -/
theorem En_red_count_all (n : ℤ) (p : ℕ) [hpF : Fact p.Prime] (hp2 : p ≠ 2) (hpn : ¬ (p : ℤ) ∣ n) :
    let w := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm ⟨p, hpF.out⟩
    Nat.card ((((EnQ n).baseChange (w.adicCompletion ℚ)).minimal (w.adicCompletionIntegers ℚ)).reduction
        (w.adicCompletionIntegers ℚ)).toAffine.Point =
      (Finset.univ.filter fun xy : ZMod p × ZMod p =>
        xy.2 ^ 2 = xy.1 ^ 3 + ((-(n ^ 2) : ℤ) : ZMod p) * xy.1).card + 1 := by
  intro w
  have hD := En_disc_not_mem n p hp2 hpn
  exact En_red_count n p hp2 w rfl (En_good_at n w hD) hD
end EnGood

#print axioms En_red_count_all
