
/- /solve#2 step 10: E_5's a_p as Mathlib's point count, every p ∤ 10. With E32_ap_formula, E5_ap_twist reduces
to the count identity #Ẽ₅(F_p) - p - 1 = χ₅(p)·(#Ẽ₁(F_p) - p - 1) on the minimal reductions. -/
theorem E5_ap_formula (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (h5 : p ≠ 5) :
    let v := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm ⟨p, hp⟩
    E5Q.LFunction p = (p : ℤ) + 1 -
      Nat.card (((E5Q.baseChange (v.adicCompletion ℚ)).minimal (v.adicCompletionIntegers ℚ)).reduction
        (v.adicCompletionIntegers ℚ)).toAffine.Point := by
  intro v
  have hpv : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = p := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hq : ∀ q : ℕ, q.Prime → q ≠ p → ((q : ℤ) : NumberField.RingOfIntegers ℚ) ∉ v.asIdeal := by
    intro q hqp hne hd
    rw [int_mem_place_iff, hpv] at hd
    exact hne ((Nat.prime_dvd_prime_iff_eq hp hqp).1 (by exact_mod_cast hd)).symm
  have h := WeierstrassCurve.LFunction_apply_prime_of_good E5Q v
    (E5_good_at v (by exact_mod_cast hq 2 Nat.prime_two (Ne.symm h2))
      (by exact_mod_cast hq 5 (by norm_num) (Ne.symm h5)))
  rw [hpv] at h
  exact h

/-- GAP (final W2(b) input, now a pure point count on Mathlib's minimal reductions). -/
theorem E5_count_twist (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (h5 : p ≠ 5) :
    let v := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm ⟨p, hp⟩
    (p : ℤ) + 1 - Nat.card (((E5Q.baseChange (v.adicCompletion ℚ)).minimal (v.adicCompletionIntegers ℚ)).reduction
        (v.adicCompletionIntegers ℚ)).toAffine.Point =
      χ5 p * ((p : ℤ) + 1 - Nat.card (((E32Q.baseChange (v.adicCompletion ℚ)).minimal
        (v.adicCompletionIntegers ℚ)).reduction (v.adicCompletionIntegers ℚ)).toAffine.Point) := by
  sorry

/-- E5_ap_twist from the count identity (proved reduction). -/
theorem E5_ap_twist' (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (h5 : p ≠ 5) :
    E5Q.LFunction p = χ5 p * E32Q.LFunction p := by
  rw [E5_ap_formula p hp h2 h5, E32_ap_formula p hp h2]
  exact E5_count_twist p hp h2 h5
