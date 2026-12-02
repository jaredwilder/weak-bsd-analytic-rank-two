
/- /solve#3 step 2 (/thinkbigger): GAP A for the family. At a prime p ∥ n with p ∤ 6, E_n is additive:
v_p(Δ) = v_p(64n⁶) = 6 and v_p(c₄) = v_p(48n²) = 2, so L(E_n) vanishes at p^k, k ≥ 1. -/
section EnOdd
open IsDedekindDomain NumberField WeierstrassCurve IsLocalRing WithZero

variable (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))

theorem dvr_val_prime (p : ℕ) (hp : p.Prime)
    (hv : v.asIdeal = Ideal.span {((p : ℤ) : NumberField.RingOfIntegers ℚ)}) :
    HeightOneSpectrum.valuation (v.adicCompletion ℚ)
      (IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers ℚ)) (p : v.adicCompletion ℚ)
        = exp (-1 : ℤ) := by
  have hm := completion_maximalIdeal_eq v (p := p) (by exact_mod_cast hp.ne_zero) hv
  have h := HeightOneSpectrum.valuation_of_algebraMap (K := v.adicCompletion ℚ)
    (IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers ℚ))
    ((p : ℤ) : v.adicCompletionIntegers ℚ)
  have hne : ((p : ℤ) : v.adicCompletionIntegers ℚ) ≠ 0 := by
    intro h0
    have h1 := congrArg (fun x : v.adicCompletionIntegers ℚ => Valued.v (x : v.adicCompletion ℚ)) h0
    simp only [ZeroMemClass.coe_zero, map_zero] at h1
    rw [show (((p : ℤ) : v.adicCompletionIntegers ℚ) : v.adicCompletion ℚ) =
      ((p : ℤ) : v.adicCompletion ℚ) by push_cast; rfl, completion_val_gen v (by exact_mod_cast hp.ne_zero) hv] at h1
    exact exp_ne_zero h1
  rw [HeightOneSpectrum.intValuation_singleton _ hne (by exact hm)] at h
  convert h using 2
  simp

theorem En_vals_at_odd (p : ℕ) (hp : p.Prime) (n m : ℤ) (hnm : n = p * m) (hm : ¬ (p : ℤ) ∣ m)
    (h2 : p ≠ 2) (h3 : p ≠ 3)
    (hv : v.asIdeal = Ideal.span {((p : ℤ) : NumberField.RingOfIntegers ℚ)}) :
    HeightOneSpectrum.valuation (v.adicCompletion ℚ)
        (maximalIdeal (v.adicCompletionIntegers ℚ)) ((EnQ n).baseChange (v.adicCompletion ℚ)).Δ
          = exp (-6 : ℤ) ∧
    HeightOneSpectrum.valuation (v.adicCompletion ℚ)
        (maximalIdeal (v.adicCompletionIntegers ℚ)) ((EnQ n).baseChange (v.adicCompletion ℚ)).c₄
          = exp (-2 : ℤ) := by
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hu : ∀ s : ℤ, ¬ (p : ℤ) ∣ s → HeightOneSpectrum.valuation (v.adicCompletion ℚ)
      (maximalIdeal (v.adicCompletionIntegers ℚ)) ((s : ℤ) : v.adicCompletion ℚ) = 1 := by
    intro s hs
    exact dvr_val_unit v (by
      rw [hv, Ideal.mem_span_singleton]; rintro ⟨c, hc⟩
      have := congrArg Rat.ringOfIntegersEquiv hc
      simp only [map_mul, map_intCast] at this
      exact hs ⟨_, by exact_mod_cast this⟩)
  have hnd : ∀ q : ℕ, q.Prime → q ≠ p → ¬ (p : ℤ) ∣ (q : ℤ) := by
    intro q hq hqp hd
    have : p ∣ q := by exact_mod_cast hd
    exact hqp ((Nat.prime_dvd_prime_iff_eq hp hq).1 this).symm
  have h64 := hu (64 * m ^ 6) (fun h => by
    rcases hpz.dvd_or_dvd h with h' | h'
    · have : (p : ℤ) ∣ (2 : ℤ) ^ 6 := by norm_num; exact h'
      exact hnd 2 Nat.prime_two (Ne.symm h2) (by exact_mod_cast hpz.dvd_of_dvd_pow this)
    · exact hm (hpz.dvd_of_dvd_pow h'))
  have h48 := hu (48 * m ^ 2) (fun h => by
    rcases hpz.dvd_or_dvd h with h' | h'
    · have h48 : (48 : ℤ) = (2 : ℕ) ^ 4 * (3 : ℕ) := by norm_num
      rw [h48] at h'
      rcases hpz.dvd_or_dvd h' with h'' | h''
      · exact hnd 2 Nat.prime_two (Ne.symm h2) (hpz.dvd_of_dvd_pow h'')
      · exact hnd 3 Nat.prime_three (Ne.symm h3) h''
    · exact hm (hpz.dvd_of_dvd_pow h'))
  have hpv := dvr_val_prime v p hp hv
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, WeierstrassCurve.map_c₄,
    EnQ_Δ, EnQ_c₄, map_intCast]
  subst hnm
  constructor
  · rw [show ((64 * ((p : ℤ) * m) ^ 6 : ℤ) : v.adicCompletion ℚ) =
        (p : v.adicCompletion ℚ) ^ 6 * ((64 * m ^ 6 : ℤ) : v.adicCompletion ℚ) by push_cast; ring,
      map_mul, map_pow, hpv, h64, mul_one, ← WithZero.exp_nsmul]; norm_num
  · rw [show ((48 * ((p : ℤ) * m) ^ 2 : ℤ) : v.adicCompletion ℚ) =
        (p : v.adicCompletion ℚ) ^ 2 * ((48 * m ^ 2 : ℤ) : v.adicCompletion ℚ) by push_cast; ring,
      map_mul, map_pow, hpv, h48, mul_one, ← WithZero.exp_nsmul]; norm_num

theorem En_LFunction_odd_pow (p : ℕ) (hp : p.Prime) (n m : ℤ) (hnm : n = p * m) (hm : ¬ (p : ℤ) ∣ m)
    (h2 : p ≠ 2) (h3 : p ≠ 3)
    (hv : v.asIdeal = Ideal.span {((p : ℤ) : NumberField.RingOfIntegers ℚ)})
    (hpv : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = p) (k : ℕ) (hk : 1 ≤ k) :
    (EnQ n).LFunction (p ^ k) = 0 := by
  have hvals := En_vals_at_odd v p hp n m hnm hm h2 h3 hv
  have hcard := fun w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ) =>
    card_residueField_adicCompletionIntegers_rat w
  have hq : ∀ w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ),
      1 < Nat.card (IsLocalRing.ResidueField (w.adicCompletionIntegers ℚ)) := fun w => by
    rw [hcard w]; exact (Rat.HeightOneSpectrum.primesEquiv w).2.one_lt
  have hloc : ((EnQ n).baseChange (v.adicCompletion ℚ)).localEulerFactor (v.adicCompletionIntegers ℚ)
      (Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) ^ k) = 0 :=
    WeierstrassCurve.localEulerFactor_ppow_of_additive _ _
      (not_hasGoodReduction_minimal _ _ hvals.1)
      (not_mult_minimal_of_c4_two v _ hvals.2)
      (fun h => not_mult_minimal_of_c4_two v _ hvals.2 h.toHasMultiplicativeReduction) (hq v) k hk
  unfold WeierstrassCurve.LFunction
  rw [eulerProduct_apply_ppow_single _ ?hf ?h1 hp v ?ht k]
  · rwa [hcard v, hpv] at hloc
  · intro j
    refine WeierstrassCurve.cofinite_trivial_of_card_tendsto
      (fun w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ) => (w.adicCompletionIntegers ℚ))
      (fun w => w.adicCompletion ℚ) (fun w => (EnQ n).baseChange (w.adicCompletion ℚ)) hq ?_ j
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
      have := Nat.one_lt_pow (Nat.one_le_iff_ne_zero.mp hj) hp.one_lt
      omega
    have hdvd : (Rat.HeightOneSpectrum.primesEquiv w : ℕ) ∣ p ^ j := hi ▸ dvd_pow_self _ hi0
    have h2' := (Nat.prime_dvd_prime_iff_eq hwp hp).1 (hwp.dvd_of_dvd_pow hdvd)
    exact hw (Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext (h2'.trans hpv.symm)))
end EnOdd

#print axioms En_LFunction_odd_pow
