

section UnivBound
open IsDedekindDomain

/-- THE UNIVERSAL COEFFICIENT BOUND, every elliptic curve E over ℚ, every n: |E.LFunction n| ≤ n²
    (Mathlib's own L-function coefficients; no Hasse bound - good primes by point counting, bad primes by the local
    polynomial 1 - cX, glued by multiplicativity and the Hecke recursion). -/
theorem LFunction_abs_le_sq (E : WeierstrassCurve ℚ) (n : ℕ) : |E.LFunction n| ≤ (n : ℤ) ^ 2 := by
  classical
  let V : ∀ p : ℕ, p.Prime → HeightOneSpectrum (NumberField.RingOfIntegers ℚ) :=
    fun p hp => (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm ⟨p, hp⟩
  have hpv : ∀ p (hp : p.Prime), (Rat.HeightOneSpectrum.primesEquiv (V p hp) : ℕ) = p := fun p hp => by
    simp only [V]; exact congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  let good : ∀ p : ℕ, p.Prime → Prop := fun p hp =>
    ((E.baseChange ((V p hp).adicCompletion ℚ)).minimal ((V p hp).adicCompletionIntegers ℚ)).HasGoodReduction
      ((V p hp).adicCompletionIntegers ℚ)
  let e : ℕ → ℤ := fun p => if hp : p.Prime then (if good p hp then (p : ℤ) else 0) else 0
  have hq : ∀ p (hp : p.Prime), 1 < Nat.card (IsLocalRing.ResidueField ((V p hp).adicCompletionIntegers ℚ)) :=
    fun p hp => by rw [card_residueField_adicCompletionIntegers_rat, hpv]; exact hp.one_lt
  have hcardq : ∀ p (hp : p.Prime), Nat.card (IsLocalRing.ResidueField ((V p hp).adicCompletionIntegers ℚ)) = p :=
    fun p hp => by rw [card_residueField_adicCompletionIntegers_rat, hpv]
  refine hecke_abs_le_sq E.LFunction (WeierstrassCurve.LFunction_isMultiplicative E) e
    (fun p => by simp only [e]; split_ifs <;> positivity)
    (fun p => by simp only [e]; split_ifs <;> simp)
    (fun p hp => ?_) (fun p hp k => ?_) n
  · by_cases hg : good p hp
    · have := LFunction_abs_le_of_good E (V p hp) hg
      rwa [hpv] at this
    · obtain ⟨hb1, -⟩ := localEulerFactor_bad _ _ hg (hq p hp)
      have hloc := WeierstrassCurve.LFunction_ppow_eq_local E (V p hp) 1
      rw [pow_one, pow_one, hpv] at hloc
      rw [hloc]
      have : (1 : ℤ) ≤ p := by exact_mod_cast hp.one_lt.le
      linarith
  · by_cases hg : good p hp
    · have h := WeierstrassCurve.LFunction_rec_of_good E (V p hp) hg k
      simp only [hpv] at h
      simp only [e, dif_pos hp, if_pos hg]
      exact h
    · obtain ⟨-, hrec⟩ := localEulerFactor_bad _ _ hg (hq p hp)
      have h1 := WeierstrassCurve.LFunction_ppow_eq_local E (V p hp) 1
      have h2 := WeierstrassCurve.LFunction_ppow_eq_local E (V p hp) (k + 1)
      have h3 := WeierstrassCurve.LFunction_ppow_eq_local E (V p hp) (k + 2)
      have h0 := WeierstrassCurve.LFunction_ppow_eq_local E (V p hp) k
      rw [hpv] at h0 h1 h2 h3
      simp only [pow_one] at h1
      simp only [e, dif_pos hp, if_neg hg]
      rw [h3, h2, h0, h1]
      exact hrec k

end UnivBound

#print axioms LFunction_abs_le_sq
