import E34ActualEulerGoodPrimes
import FearlessSquarefreeCoeff
/-! True actual E34 (n=34) local 2-adic additive reduction:
 valuations Δ = 2^-12 and c4 = 2^-6 under multiplicative valuation,
thus actual native local Hasse-Weil L(E34) Euler factor at p2 is trivial.
No wrong invocation of the n-odd theorem; genuinely handles even n34. -/
namespace E34ComplexPeriod
open FearlessSquarefreeCoeff IsDedekindDomain NumberField WeierstrassCurve IsLocalRing WithZero IsDiscreteValuationRing
set_option maxHeartbeats 1500000
noncomputable section

theorem E34_vals_at_two (v:HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
  (hv : v.asIdeal = Ideal.span {((2:ℤ):NumberField.RingOfIntegers ℚ)}) :
  HeightOneSpectrum.valuation (v.adicCompletion ℚ)
      (maximalIdeal (v.adicCompletionIntegers ℚ))
      ((EnQ 34).baseChange (v.adicCompletion ℚ)).Δ = exp (-12:ℤ) ∧
  HeightOneSpectrum.valuation (v.adicCompletion ℚ)
      (maximalIdeal (v.adicCompletionIntegers ℚ))
      ((EnQ 34).baseChange (v.adicCompletion ℚ)).c₄ = exp (-6:ℤ) := by
  have hu : ∀ s:ℤ, ¬ (2:ℤ) ∣ s → HeightOneSpectrum.valuation (v.adicCompletion ℚ)
    (maximalIdeal (v.adicCompletionIntegers ℚ)) ((s:ℤ):v.adicCompletion ℚ)=1 := by
    intro s hs
    exact dvr_val_unit v (by
      rw [hv, Ideal.mem_span_singleton]; rintro ⟨c,hc⟩
      have := congrArg Rat.ringOfIntegersEquiv hc
      simp only [map_mul, map_intCast] at this
      exact hs ⟨_, by exact_mod_cast this⟩)
  have h2 := dvr_val_two v hv
  have h6 := hu (17^6) (by norm_num)
  have h3 := hu (3*17^2) (by norm_num)
  simp only [WeierstrassCurve.baseChange,WeierstrassCurve.map_Δ,
    WeierstrassCurve.map_c₄, EnQ_Δ,EnQ_c₄,map_intCast]
  constructor
  · rw [show ((64*(34:ℤ)^6:ℤ):v.adicCompletion ℚ)=
       (2:v.adicCompletion ℚ)^12 * ((17^6:ℤ):v.adicCompletion ℚ) by norm_num,
      map_mul,map_pow,h2,h6,mul_one,←WithZero.exp_nsmul]
    norm_num
  · rw [show ((48*(34:ℤ)^2:ℤ):v.adicCompletion ℚ)=
       (2:v.adicCompletion ℚ)^6 * ((3*17^2:ℤ):v.adicCompletion ℚ) by norm_num,
      map_mul,map_pow,h2,h3,mul_one,←WithZero.exp_nsmul]
    norm_num

theorem E34_LFunction_two_pow
    (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    (hv : v.asIdeal = Ideal.span {((2 : ℤ) : NumberField.RingOfIntegers ℚ)})
    (hp2 : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = 2) (k : ℕ) (hk : 1 ≤ k) :
    (EnQ 34).LFunction (2 ^ k) = 0 := by
  have hcard := fun w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ) =>
    card_residueField_adicCompletionIntegers_rat w
  have hq : ∀ w : HeightOneSpectrum (NumberField.RingOfIntegers ℚ),
      1 < Nat.card (IsLocalRing.ResidueField (w.adicCompletionIntegers ℚ)) := fun w => by
    rw [hcard w]; exact (Rat.HeightOneSpectrum.primesEquiv w).2.one_lt
  have hval := E34_vals_at_two v hv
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
      (fun w => w.adicCompletion ℚ) (fun w => (EnQ 34).baseChange (w.adicCompletion ℚ)) hq ?_ m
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
#print axioms E34_vals_at_two
#print axioms E34_LFunction_two_pow
end
end E34ComplexPeriod
