
/-! /solve#2 step 8: E_5 ADDITIVE AT 2. v₂(Δ) = v₂(10⁶) = 6 and v₂(c₄) = v₂(1200) = 4, the exact E32 pattern,
so Mathlib's local factor is 1 and E5Q.LFunction (2^k) = 0 for k ≥ 1. -/
section E5two
open IsDedekindDomain NumberField WeierstrassCurve IsLocalRing WithZero

theorem E5Q_c₄ : E5Q.c₄ = 1200 := by
  simp [E5Q, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]; norm_num

variable (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))

theorem E5_vals_at_two (hv : v.asIdeal = Ideal.span {((2 : ℤ) : NumberField.RingOfIntegers ℚ)}) :
    HeightOneSpectrum.valuation (v.adicCompletion ℚ)
        (maximalIdeal (v.adicCompletionIntegers ℚ)) (E5Q.baseChange (v.adicCompletion ℚ)).Δ
          = exp (-6 : ℤ) ∧
    HeightOneSpectrum.valuation (v.adicCompletion ℚ)
        (maximalIdeal (v.adicCompletionIntegers ℚ)) (E5Q.baseChange (v.adicCompletion ℚ)).c₄
          = exp (-4 : ℤ) := by
  have hu : ∀ s : ℤ, ¬ (2 : ℤ) ∣ s → HeightOneSpectrum.valuation (v.adicCompletion ℚ)
      (maximalIdeal (v.adicCompletionIntegers ℚ)) ((s : ℤ) : v.adicCompletion ℚ) = 1 := by
    intro s hs
    exact dvr_val_unit v (by
      rw [hv, Ideal.mem_span_singleton]; rintro ⟨c, hc⟩
      have := congrArg Rat.ringOfIntegersEquiv hc
      simp only [map_mul, map_intCast] at this
      exact hs ⟨_, by exact_mod_cast this⟩)
  have h2 := dvr_val_two v hv
  have h5 := hu 15625 (by decide)
  have h75 := hu 75 (by decide)
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, WeierstrassCurve.map_c₄,
    E5Q_Δ, E5Q_c₄, map_ofNat]
  constructor
  · rw [show (1000000 : v.adicCompletion ℚ) = 2 ^ 6 * ((15625 : ℤ) : v.adicCompletion ℚ) by push_cast; norm_num,
      map_mul, map_pow, h2, h5, mul_one, ← WithZero.exp_nsmul]; norm_num
  · rw [show (1200 : v.adicCompletion ℚ) = 2 ^ 4 * ((75 : ℤ) : v.adicCompletion ℚ) by push_cast; norm_num,
      map_mul, map_pow, h2, h75, mul_one, ← WithZero.exp_nsmul]; norm_num

theorem E5_localEulerFactor_two (hv : v.asIdeal = Ideal.span {((2 : ℤ) : NumberField.RingOfIntegers ℚ)})
    (k : ℕ) (hk : 1 ≤ k) :
    (E5Q.baseChange (v.adicCompletion ℚ)).localEulerFactor (v.adicCompletionIntegers ℚ)
      (Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) ^ k) = 0 :=
  WeierstrassCurve.localEulerFactor_ppow_of_additive _ _
    (not_hasGoodReduction_minimal _ _ (E5_vals_at_two v hv).1)
    (not_hasMultiplicativeReduction_minimal _ _ (E5_vals_at_two v hv).1 (E5_vals_at_two v hv).2)
    (fun h => not_hasMultiplicativeReduction_minimal _ _ (E5_vals_at_two v hv).1 (E5_vals_at_two v hv).2
      h.toHasMultiplicativeReduction)
    (by rw [card_residueField_adicCompletionIntegers_rat]; exact (Rat.HeightOneSpectrum.primesEquiv v).2.one_lt) k hk

theorem E5_LFunction_two_pow (hv : v.asIdeal = Ideal.span {((2 : ℤ) : NumberField.RingOfIntegers ℚ)})
    (hp2 : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = 2) (k : ℕ) (hk : 1 ≤ k) :
    E5Q.LFunction (2 ^ k) = 0 := by
  have hcard := fun w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ) =>
    card_residueField_adicCompletionIntegers_rat w
  have hq : ∀ w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ),
      1 < Nat.card (IsLocalRing.ResidueField (w.adicCompletionIntegers ℚ)) := fun w => by
    rw [hcard w]; exact (Rat.HeightOneSpectrum.primesEquiv w).2.one_lt
  unfold WeierstrassCurve.LFunction
  rw [eulerProduct_apply_ppow_single _ ?hf ?h1 Nat.prime_two v ?ht k]
  · have := E5_localEulerFactor_two v hv k hk
    rwa [hcard v, hp2] at this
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
      have := Nat.one_lt_pow (Nat.one_le_iff_ne_zero.mp hj) Nat.one_lt_two
      omega
    have hdvd : (Rat.HeightOneSpectrum.primesEquiv w : ℕ) ∣ 2 ^ j := hi ▸ dvd_pow_self _ hi0
    have h2 := (Nat.prime_dvd_prime_iff_eq hwp Nat.prime_two).1 (hwp.dvd_of_dvd_pow hdvd)
    exact hw (Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext (h2.trans hp2.symm)))

theorem E5_LFunction_ppow_two (k : ℕ) (hk : 1 ≤ k) : E5Q.LFunction (2 ^ k) = 0 := by
  set v := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm (⟨2, Nat.prime_two⟩ : Nat.Primes)
  have hp2 : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = 2 := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hv : v.asIdeal = Ideal.span {((2 : ℤ) : NumberField.RingOfIntegers ℚ)} := by
    rw [place_asIdeal_eq, hp2]; rfl
  exact E5_LFunction_two_pow v hv hp2 k hk
end E5two
