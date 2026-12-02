import FormalConjectures.WeakBSDPriv.E32Close
/- kbk process round 4: transplant E32's local pieces to 36a1 (y^2 = x^3 + 1) against the cached close. -/
open IsDedekindDomain IsDiscreteValuationRing

def C36Q : WeierstrassCurve ℚ := ⟨0, 0, 0, 0, 1⟩

theorem C36Q_Δ : C36Q.Δ = -432 := by
  simp [C36Q, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]; norm_num

instance C36_isIntegral (w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ)) :
    WeierstrassCurve.IsIntegral (w.adicCompletionIntegers ℚ) (C36Q.baseChange (w.adicCompletion ℚ)) :=
  ⟨⟨⟨0, 0, 0, 0, 1⟩, by
    ext <;> simp [C36Q, WeierstrassCurve.baseChange, WeierstrassCurve.map]⟩⟩

theorem C36_good_away_from_6 (w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    (h432 : ((432 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ w.asIdeal) :
    ((C36Q.baseChange (w.adicCompletion ℚ)).minimal (w.adicCompletionIntegers ℚ)).HasGoodReduction
      (w.adicCompletionIntegers ℚ) := by
  have hm432 : ((-432 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ w.asIdeal := by
    intro h; apply h432; have := w.asIdeal.neg_mem h; push_cast at this ⊢; simpa using this
  have hΔ : HeightOneSpectrum.valuation (w.adicCompletion ℚ)
      (maximalIdeal (w.adicCompletionIntegers ℚ)) (C36Q.baseChange (w.adicCompletion ℚ)).Δ = 1 := by
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, C36Q_Δ]
    have := dvr_val_unit w hm432
    simpa using this
  have hm := WeierstrassCurve.valuation_Δ_minimal_eq_one _ _ hΔ
  exact WeierstrassCurve.hasGoodReduction_of_valuation_Δ_eq_one _ _ hm


/- 36a1 wall A: Mathlib's L-function coefficients = c, from multiplicativity + prime values + recursion.
   Good primes (p not 2, 3) via C36_good_away_from_6; bad primes 2, 3 carried as one named hypothesis. -/
theorem C36_LFunction_rec (hbad : ∀ p, p = 2 ∨ p = 3 → ∀ k, 1 ≤ k → C36Q.LFunction (p ^ k) = 0)
    (p : ℕ) (hp : p.Prime) (k : ℕ) :
    C36Q.LFunction (p ^ (k + 2)) =
      C36Q.LFunction p * C36Q.LFunction (p ^ (k + 1)) -
        (if p = 2 ∨ p = 3 then 0 else (p : ℤ)) * C36Q.LFunction (p ^ k) := by
  by_cases hb : p = 2 ∨ p = 3
  · rw [if_pos hb, hbad p hb (k + 2) (by omega), hbad p hb (k + 1) (by omega)]; simp
  · rw [if_neg hb]
    push_neg at hb
    set v := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm (⟨p, hp⟩ : Nat.Primes)
    have hpv : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = p := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
    have hnot : ∀ q : ℕ, q.Prime → q ≠ p → ((q : ℤ) : NumberField.RingOfIntegers ℚ) ∉ v.asIdeal := by
      intro q hq hqp hd
      rw [int_mem_place_iff, hpv] at hd
      exact hqp ((Nat.prime_dvd_prime_iff_eq hp hq).1 (by exact_mod_cast hd)).symm
    have h2 := hnot 2 Nat.prime_two (Ne.symm hb.1)
    have h3 := hnot 3 Nat.prime_three (Ne.symm hb.2)
    have h432 : ((432 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ v.asIdeal := by
      intro h
      have h' : ((2 : ℤ) : NumberField.RingOfIntegers ℚ) ^ 4 * ((3 : ℤ) : NumberField.RingOfIntegers ℚ) ^ 3
          ∈ v.asIdeal := by push_cast at h ⊢; norm_num at h ⊢; exact h
      rcases v.isPrime.mem_or_mem h' with h2' | h3'
      · exact h2 (v.isPrime.mem_of_pow_mem 4 h2')
      · exact h3 (v.isPrime.mem_of_pow_mem 3 h3')
    have := WeierstrassCurve.LFunction_rec_of_good C36Q v (C36_good_away_from_6 v h432) k
    simpa only [hpv] using this

theorem C36_wallA (hbad : ∀ p, p = 2 ∨ p = 3 → ∀ k, 1 ≤ k → C36Q.LFunction (p ^ k) = 0)
    (c : ArithmeticFunction ℤ) (hm : c.IsMultiplicative)
    (hprime : ∀ p, p.Prime → C36Q.LFunction p = c p)
    (hrec : ∀ p, p.Prime → ∀ k, c (p ^ (k + 2)) =
      c p * c (p ^ (k + 1)) - (if p = 2 ∨ p = 3 then 0 else (p : ℤ)) * c (p ^ k)) :
    ∀ n, C36Q.LFunction n = c n := by
  have h := eq_of_recursion (WeierstrassCurve.LFunction_isMultiplicative C36Q) hm
    (fun p => if p = 2 ∨ p = 3 then 0 else (p : ℤ)) hprime (fun p hp k => C36_LFunction_rec hbad p hp k) hrec
  intro n; rw [h]

#print axioms C36_wallA
