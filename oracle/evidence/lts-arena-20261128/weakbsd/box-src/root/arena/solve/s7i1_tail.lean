open IsDedekindDomain in
theorem WeierstrassCurve.LFunction_apply_prime_of_good (E : WeierstrassCurve ℚ)
    (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    (hgood : ((E.baseChange (v.adicCompletion ℚ)).minimal (v.adicCompletionIntegers ℚ)).HasGoodReduction
      (v.adicCompletionIntegers ℚ)) :
    E.LFunction (Rat.HeightOneSpectrum.primesEquiv v : ℕ) =
      ((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ) + 1 -
        Nat.card (((E.baseChange (v.adicCompletion ℚ)).minimal
          (v.adicCompletionIntegers ℚ)).reduction (v.adicCompletionIntegers ℚ)).toAffine.Point := by
  have hcard := fun w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ) => card_residueField_adicCompletionIntegers_rat w
  have hq : ∀ w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ),
      1 < Nat.card (IsLocalRing.ResidueField (w.adicCompletionIntegers ℚ)) := fun w => by
    rw [hcard w]; exact (Rat.HeightOneSpectrum.primesEquiv w).2.one_lt
  set p := (Rat.HeightOneSpectrum.primesEquiv v : ℕ) with hp_def
  have hp : p.Prime := (Rat.HeightOneSpectrum.primesEquiv v).2
  unfold WeierstrassCurve.LFunction
  rw [eulerProduct_apply_prime_single _ ?hf ?h1 hp v ?h0]
  · have := WeierstrassCurve.localEulerFactor_apply_card_of_good (v.adicCompletionIntegers ℚ)
      (E.baseChange (v.adicCompletion ℚ)) hgood (hq v)
    rwa [hcard v] at this
  · intro n
    refine WeierstrassCurve.cofinite_trivial_of_card_tendsto
      (fun w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ) => (w.adicCompletionIntegers ℚ))
      (fun w => w.adicCompletion ℚ) (fun w => E.baseChange (w.adicCompletion ℚ)) hq ?_ n
    intro m
    have hfin : {q : Nat.Primes | (q : ℕ) ≤ m}.Finite :=
      ((Set.finite_Iic m).preimage (Subtype.val_injective.injOn))
    refine (hfin.preimage (Rat.HeightOneSpectrum.primesEquiv.injective.injOn)).subset ?_
    intro w hw
    simpa [hcard w] using hw
  · intro w
    exact WeierstrassCurve.localEulerFactor_apply_one _ _
  · intro w hw
    apply WeierstrassCurve.localEulerFactor_apply_of_not_pow _ _ (hq w)
    rintro ⟨k, hk⟩
    rw [hcard w] at hk
    have := (Nat.Prime.pow_eq_iff hp).1 hk
    exact hw (Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext this.1))

/- /solve run 7 step 1 (/impossible): E32's a_p at EVERY odd prime = p + 1 - #(Mathlib's reduction). -/
theorem E32_ap_formula (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) :
    let v := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm ⟨p, hp⟩
    E32Q.LFunction p = (p : ℤ) + 1 -
      Nat.card (((E32Q.baseChange (v.adicCompletion ℚ)).minimal (v.adicCompletionIntegers ℚ)).reduction
        (v.adicCompletionIntegers ℚ)).toAffine.Point := by
  intro v
  have hpv : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = p := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hodd : ((2 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ v.asIdeal := by
    rw [int_mem_place_iff, hpv]
    intro hd
    exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (by exact_mod_cast hd))
  have h := WeierstrassCurve.LFunction_apply_prime_of_good E32Q v (E32_good_at_odd v hodd)
  rw [hpv] at h
  exact h

#print axioms E32_ap_formula
