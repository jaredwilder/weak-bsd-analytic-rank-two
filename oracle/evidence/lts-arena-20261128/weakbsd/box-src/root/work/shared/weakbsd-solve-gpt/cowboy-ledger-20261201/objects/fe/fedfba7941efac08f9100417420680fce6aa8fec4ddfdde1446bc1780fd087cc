
/-! /solve#2 step 7 kbk r1: E_5 : y² = x³ - 25x, the Hecke recursion of its Mathlib LFunction at every
prime p ∤ 10 (Δ = 10⁶), cloned from the peers' E32 pattern. -/
section E5part
open IsDedekindDomain NumberField WeierstrassCurve IsLocalRing

def E5Q : WeierstrassCurve ℚ := ⟨0, 0, 0, -25, 0⟩

theorem E5Q_Δ : E5Q.Δ = 1000000 := by
  simp [E5Q, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]
  norm_num

instance E5_isIntegral (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ)) :
    WeierstrassCurve.IsIntegral (v.adicCompletionIntegers ℚ) (E5Q.baseChange (v.adicCompletion ℚ)) :=
  ⟨⟨⟨0, 0, 0, -25, 0⟩, by
    ext <;> simp [E5Q, WeierstrassCurve.baseChange, WeierstrassCurve.map] <;>
      first | rfl | norm_cast | (push_cast; rfl) | simp⟩⟩

theorem E5_good_at (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    (h2 : ((2 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ v.asIdeal)
    (h5 : ((5 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ v.asIdeal) :
    ((E5Q.baseChange (v.adicCompletion ℚ)).minimal (v.adicCompletionIntegers ℚ)).HasGoodReduction
      (v.adicCompletionIntegers ℚ) := by
  have hD : ((1000000 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ v.asIdeal := by
    intro h
    have : ((2 : ℤ) : NumberField.RingOfIntegers ℚ) ^ 6 * ((5 : ℤ) : NumberField.RingOfIntegers ℚ) ^ 6 ∈ v.asIdeal := by
      push_cast at h ⊢; norm_num at h ⊢; exact h
    rcases v.isPrime.mem_or_mem this with h' | h'
    · exact h2 (v.isPrime.mem_of_pow_mem 6 h')
    · exact h5 (v.isPrime.mem_of_pow_mem 6 h')
  have hΔ : HeightOneSpectrum.valuation (v.adicCompletion ℚ)
      (maximalIdeal (v.adicCompletionIntegers ℚ)) (E5Q.baseChange (v.adicCompletion ℚ)).Δ = 1 := by
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, E5Q_Δ, map_ofNat]
    have := dvr_val_unit v hD
    simpa using this
  have hm := WeierstrassCurve.valuation_Δ_minimal_eq_one _ _ hΔ
  exact WeierstrassCurve.hasGoodReduction_of_valuation_Δ_eq_one _ _ hm

theorem E5_LFunction_rec (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (h5 : p ≠ 5) (k : ℕ) :
    E5Q.LFunction (p ^ (k + 2)) =
      E5Q.LFunction p * E5Q.LFunction (p ^ (k + 1)) - (p : ℤ) * E5Q.LFunction (p ^ k) := by
  set v := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm (⟨p, hp⟩ : Nat.Primes)
  have hpv : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = p := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hq : ∀ q : ℕ, q.Prime → q ≠ p → ((q : ℤ) : NumberField.RingOfIntegers ℚ) ∉ v.asIdeal := by
    intro q hqp hne hd
    rw [int_mem_place_iff, hpv] at hd
    exact hne ((Nat.prime_dvd_prime_iff_eq hp hqp).1 (by exact_mod_cast hd)).symm
  have := WeierstrassCurve.LFunction_rec_of_good E5Q v
    (E5_good_at v (by exact_mod_cast hq 2 Nat.prime_two (Ne.symm h2))
      (by exact_mod_cast hq 5 (by norm_num) (Ne.symm h5))) k
  simpa only [hpv] using this
end E5part
