
/-! /solve#2 step 9: E_5 ADDITIVE AT 5 and the bad-prime twist, sorry-free. -/
section E5fiveB
open IsDedekindDomain NumberField WeierstrassCurve IsLocalRing WithZero
variable (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))

theorem dvr_val_five (hv : v.asIdeal = Ideal.span {((5 : ℤ) : NumberField.RingOfIntegers ℚ)}) :
    HeightOneSpectrum.valuation (v.adicCompletion ℚ)
      (IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers ℚ)) 5 = exp (-1 : ℤ) := by
  have hm := completion_maximalIdeal_eq v (p := 5) (by norm_num) hv
  have h := HeightOneSpectrum.valuation_of_algebraMap (K := v.adicCompletion ℚ)
    (IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers ℚ))
    ((5 : ℤ) : v.adicCompletionIntegers ℚ)
  have hne : ((5 : ℤ) : v.adicCompletionIntegers ℚ) ≠ 0 := by
    intro h0
    have h1 := congrArg (fun x : v.adicCompletionIntegers ℚ => Valued.v (x : v.adicCompletion ℚ)) h0
    simp only [ZeroMemClass.coe_zero, map_zero] at h1
    rw [show (((5 : ℤ) : v.adicCompletionIntegers ℚ) : v.adicCompletion ℚ) =
      ((5 : ℤ) : v.adicCompletion ℚ) by push_cast; rfl, completion_val_gen v (by norm_num) hv] at h1
    exact exp_ne_zero h1
  rw [HeightOneSpectrum.intValuation_singleton _ hne (by exact hm)] at h
  convert h using 2
  simp
  norm_cast

theorem E5_LFunction_five_pow (hv : v.asIdeal = Ideal.span {((5 : ℤ) : NumberField.RingOfIntegers ℚ)})
    (hp5 : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = 5) (k : ℕ) (hk : 1 ≤ k) :
    E5Q.LFunction (5 ^ k) = 0 := by
  have hvals := E5_vals_at_five v hv (dvr_val_five v hv)
  have hcard := fun w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ) =>
    card_residueField_adicCompletionIntegers_rat w
  have hq : ∀ w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ),
      1 < Nat.card (IsLocalRing.ResidueField (w.adicCompletionIntegers ℚ)) := fun w => by
    rw [hcard w]; exact (Rat.HeightOneSpectrum.primesEquiv w).2.one_lt
  have hloc : (E5Q.baseChange (v.adicCompletion ℚ)).localEulerFactor (v.adicCompletionIntegers ℚ)
      (Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) ^ k) = 0 :=
    WeierstrassCurve.localEulerFactor_ppow_of_additive _ _
      (not_hasGoodReduction_minimal _ _ hvals.1)
      (not_mult_minimal_of_c4_two v _ hvals.2)
      (fun h => not_mult_minimal_of_c4_two v _ hvals.2 h.toHasMultiplicativeReduction) (hq v) k hk
  have h5p : Nat.Prime 5 := by norm_num
  unfold WeierstrassCurve.LFunction
  rw [eulerProduct_apply_ppow_single _ ?hf ?h1 h5p v ?ht k]
  · rwa [hcard v, hp5] at hloc
  · intro n
    refine WeierstrassCurve.cofinite_trivial_of_card_tendsto
      (fun w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ) => (w.adicCompletionIntegers ℚ))
      (fun w => w.adicCompletion ℚ) (fun w => E5Q.baseChange (w.adicCompletion ℚ)) hq ?_ n
    intro m
    have hfin : {q : Nat.Primes | (q : ℕ) ≤ m}.Finite :=
      ((Set.finite_Iic m).preimage (Subtype.val_injective.injOn))
    refine (hfin.preimage (Rat.HeightOneSpectrum.primesEquiv.injective.injOn)).subset ?_
    intro w hw
    simpa [hcard w] using hw
  · intro w
    exact WeierstrassCurve.localEulerFactor_apply_one _ _
  · intro w hw j hj
    apply WeierstrassCurve.localEulerFactor_apply_of_not_pow _ _ (hq w)
    rintro ⟨i, hi⟩
    rw [hcard w] at hi
    have hwp := (Rat.HeightOneSpectrum.primesEquiv w).2
    have hi0 : i ≠ 0 := by
      rintro rfl
      simp at hi
      have := Nat.one_lt_pow (Nat.one_le_iff_ne_zero.mp hj) (by norm_num : 1 < 5)
      omega
    have hdvd : (Rat.HeightOneSpectrum.primesEquiv w : ℕ) ∣ 5 ^ j := hi ▸ dvd_pow_self _ hi0
    have h2 := (Nat.prime_dvd_prime_iff_eq hwp h5p).1 (hwp.dvd_of_dvd_pow hdvd)
    exact hw (Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext (h2.trans hp5.symm)))

theorem E5_LFunction_ppow_five (k : ℕ) (hk : 1 ≤ k) : E5Q.LFunction (5 ^ k) = 0 := by
  set v := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm
    (⟨5, by norm_num⟩ : Nat.Primes)
  have hp5 : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = 5 := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hv : v.asIdeal = Ideal.span {((5 : ℤ) : NumberField.RingOfIntegers ℚ)} := by
    rw [place_asIdeal_eq, hp5]; rfl
  exact E5_LFunction_five_pow v hv hp5 k hk
end E5fiveB

/-- W2(b) BAD PRIMES, sorry-free: the twist at 2 and 5 for every power. -/
theorem E5_bad_twist_full (p k : ℕ) (hp : p.Prime) (hbad : ¬ (p ≠ 2 ∧ p ≠ 5)) :
    E5Q.LFunction (p ^ k) = χ5 p ^ k * E32Q.LFunction (p ^ k) := by
  have hp25 : p = 2 ∨ p = 5 := by tauto
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [(WeierstrassCurve.LFunction_isMultiplicative E5Q).map_one,
      (WeierstrassCurve.LFunction_isMultiplicative E32Q).map_one]
  · rcases hp25 with rfl | rfl
    · rw [E5_LFunction_ppow_two k hk, E32_LFunction_ppow_zero k hk, mul_zero]
    · have h5 : χ5 5 = 0 := by
        change quadraticChar (ZMod 5) ((5 : ℕ) : ZMod 5) = 0
        rw [show ((5 : ℕ) : ZMod 5) = 0 by decide]
        exact MulChar.map_nonunit _ not_isUnit_zero
      rw [E5_LFunction_ppow_five k hk, h5, zero_pow (by omega), zero_mul]
