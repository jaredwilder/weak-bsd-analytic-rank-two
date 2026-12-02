
/- /solve#2 step 21 (/winner): GAP B CLOSED for every odd n. E_n is additive at 2:
v₂(Δ) = v₂(64n⁶) = 6, v₂(c₄) = v₂(48n²) = 4, so L(E_n) vanishes at 2^k, k ≥ 1. -/
section EnTwo
open IsDedekindDomain NumberField WeierstrassCurve IsLocalRing WithZero

theorem EnQ_c₄ (n : ℤ) : (EnQ n).c₄ = ((48 * n ^ 2 : ℤ) : ℚ) := by
  simp [EnQ, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]; ring

variable (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))

theorem En_vals_at_two (n : ℤ) (hn : ¬ (2 : ℤ) ∣ n)
    (hv : v.asIdeal = Ideal.span {((2 : ℤ) : NumberField.RingOfIntegers ℚ)}) :
    HeightOneSpectrum.valuation (v.adicCompletion ℚ)
        (maximalIdeal (v.adicCompletionIntegers ℚ)) ((EnQ n).baseChange (v.adicCompletion ℚ)).Δ
          = exp (-6 : ℤ) ∧
    HeightOneSpectrum.valuation (v.adicCompletion ℚ)
        (maximalIdeal (v.adicCompletionIntegers ℚ)) ((EnQ n).baseChange (v.adicCompletion ℚ)).c₄
          = exp (-4 : ℤ) := by
  have hu : ∀ s : ℤ, ¬ (2 : ℤ) ∣ s → HeightOneSpectrum.valuation (v.adicCompletion ℚ)
      (maximalIdeal (v.adicCompletionIntegers ℚ)) ((s : ℤ) : v.adicCompletion ℚ) = 1 := by
    intro s hs
    exact dvr_val_unit v (by
      rw [hv, Ideal.mem_span_singleton]; rintro ⟨c, hc⟩
      have := congrArg Rat.ringOfIntegersEquiv hc
      simp only [map_mul, map_intCast] at this
      exact hs ⟨_, by exact_mod_cast this⟩)
  have hp2 : Prime (2 : ℤ) := Int.prime_two
  have h2 := dvr_val_two v hv
  have h6 := hu (n ^ 6) (fun h => hn (hp2.dvd_of_dvd_pow h))
  have h3 := hu (3 * n ^ 2) (fun h => by
    rcases hp2.dvd_or_dvd h with h' | h'
    · exact absurd h' (by decide)
    · exact hn (hp2.dvd_of_dvd_pow h'))
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, WeierstrassCurve.map_c₄,
    EnQ_Δ, EnQ_c₄, map_intCast]
  constructor
  · rw [show ((64 * n ^ 6 : ℤ) : v.adicCompletion ℚ) = 2 ^ 6 * ((n ^ 6 : ℤ) : v.adicCompletion ℚ) by
      push_cast; ring, map_mul, map_pow, h2, h6, mul_one, ← WithZero.exp_nsmul]; norm_num
  · rw [show ((48 * n ^ 2 : ℤ) : v.adicCompletion ℚ) = 2 ^ 4 * ((3 * n ^ 2 : ℤ) : v.adicCompletion ℚ) by
      push_cast; ring, map_mul, map_pow, h2, h3, mul_one, ← WithZero.exp_nsmul]; norm_num

theorem En_LFunction_two_pow (n : ℤ) (hn : ¬ (2 : ℤ) ∣ n)
    (hv : v.asIdeal = Ideal.span {((2 : ℤ) : NumberField.RingOfIntegers ℚ)})
    (hp2 : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = 2) (k : ℕ) (hk : 1 ≤ k) :
    (EnQ n).LFunction (2 ^ k) = 0 := by
  have hcard := fun w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ) =>
    card_residueField_adicCompletionIntegers_rat w
  have hq : ∀ w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ),
      1 < Nat.card (IsLocalRing.ResidueField (w.adicCompletionIntegers ℚ)) := fun w => by
    rw [hcard w]; exact (Rat.HeightOneSpectrum.primesEquiv w).2.one_lt
  have hval := En_vals_at_two v n hn hv
  unfold WeierstrassCurve.LFunction
  rw [eulerProduct_apply_ppow_single _ ?hf ?h1 Nat.prime_two v ?ht k]
  · have := WeierstrassCurve.localEulerFactor_ppow_of_additive _ _
      (not_hasGoodReduction_minimal _ _ hval.1)
      (not_hasMultiplicativeReduction_minimal _ _ hval.1 hval.2)
      (fun h => not_hasMultiplicativeReduction_minimal _ _ hval.1 hval.2 h.toHasMultiplicativeReduction)
      (hq v) k hk
    rwa [hcard v, hp2] at this
  · intro m
    refine WeierstrassCurve.cofinite_trivial_of_card_tendsto
      (fun w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ) => (w.adicCompletionIntegers ℚ))
      (fun w => w.adicCompletion ℚ) (fun w => (EnQ n).baseChange (w.adicCompletion ℚ)) hq ?_ m
    intro m'
    have hfin : {q : Nat.Primes | (q : ℕ) ≤ m'}.Finite :=
      ((Set.finite_Iic m').preimage (Subtype.val_injective.injOn))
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
      have := Nat.one_lt_pow (Nat.one_le_iff_ne_zero.mp hj) Nat.one_lt_two
      omega
    have hdvd : (Rat.HeightOneSpectrum.primesEquiv w : ℕ) ∣ 2 ^ j := hi ▸ dvd_pow_self _ hi0
    have h2 := (Nat.prime_dvd_prime_iff_eq hwp Nat.prime_two).1 (hwp.dvd_of_dvd_pow hdvd)
    exact hw (Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext (h2.trans hp2.symm)))
end EnTwo

theorem En_LFunction_ppow_two (n : ℤ) (hn : ¬ (2 : ℤ) ∣ n) (k : ℕ) (hk : 1 ≤ k) :
    (EnQ n).LFunction (2 ^ k) = 0 := by
  set v := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm (⟨2, Nat.prime_two⟩ : Nat.Primes)
  have hp2 : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = 2 := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hv : v.asIdeal = Ideal.span {((2 : ℤ) : NumberField.RingOfIntegers ℚ)} := by
    rw [place_asIdeal_eq, hp2]; rfl
  exact En_LFunction_two_pow v n hn hv hp2 k hk

#print axioms En_LFunction_ppow_two
