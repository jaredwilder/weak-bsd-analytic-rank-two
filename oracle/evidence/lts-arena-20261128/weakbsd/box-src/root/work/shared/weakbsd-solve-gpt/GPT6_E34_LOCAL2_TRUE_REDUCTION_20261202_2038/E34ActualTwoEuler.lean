import E34ActualTwoAdicPlace
import E34ActualBad17
import FearlessSquarefreeCoeff
import Mathlib
/-!
This theorem targets the LITERAL native Hasse-Weil L-function
of E34, at actual rational p=2, all positive prime powers:
(EnQ 34).LFunction (2^k)=0, without any `sorry`.
Obtains the actual local Euler polynomial 1 via the genuine
minimal-model additive reduction fully kernel-proved upstream.
-/
namespace E34Local2
open WithZero IsDiscreteValuationRing WeierstrassCurve IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField IsLocalRing
set_option maxHeartbeats 1500000
noncomputable section

variable (v:HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
  (hv:v.asIdeal = Ideal.span {((2:ℤ):NumberField.RingOfIntegers ℚ)})

private theorem actual_E34_localEulerFactor_two_pow_zero (hv:v.asIdeal = Ideal.span {((2:ℤ):NumberField.RingOfIntegers ℚ)})
  (k:ℕ)(hk:1≤k) :
  ((FearlessSquarefreeCoeff.EnQ 34).baseChange (v.adicCompletion ℚ)).localEulerFactor
      (v.adicCompletionIntegers ℚ)
      (Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))^k)=0 := by
  have ha := actual_E34_at_rational_prime_two_is_additive v hv
  have hg := ha.not_hasGoodReduction
  have hm := ha.not_hasMultiplicativeReduction
  exact WeierstrassCurve.localEulerFactor_ppow_of_additive _ _
    hg hm (fun h => hm h.toHasMultiplicativeReduction)
    (by rw [card_residueField_adicCompletionIntegers_rat]
        exact (Rat.HeightOneSpectrum.primesEquiv v).2.one_lt) k hk

/-- Actual original E34 Hasse-Weil local Euler coefficients vanish
for ALL positive powers of the wild bad prime 2. -/
theorem true_E34_actual_bad2_ppow_zero (k:ℕ)(hk:1≤k):
  (FearlessSquarefreeCoeff.EnQ 34).LFunction (2^k)=0 := by
  set v := (Rat.HeightOneSpectrum.primesEquiv (R:=NumberField.RingOfIntegers ℚ)).symm
      (⟨2,Nat.prime_two⟩:Nat.Primes)
  have hp2:(Rat.HeightOneSpectrum.primesEquiv v:ℕ)=2 :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hv:v.asIdeal=Ideal.span {((2:ℤ):NumberField.RingOfIntegers ℚ)} := by
    rw [place_asIdeal_eq,hp2]
    rfl
  have hcard := fun w:HeightOneSpectrum (NumberField.RingOfIntegers ℚ) =>
    card_residueField_adicCompletionIntegers_rat w
  have hq: ∀w:HeightOneSpectrum (NumberField.RingOfIntegers ℚ),
    1<Nat.card (IsLocalRing.ResidueField (w.adicCompletionIntegers ℚ)) := by
    intro w
    rw [hcard]
    exact (Rat.HeightOneSpectrum.primesEquiv w).2.one_lt
  have hloc := actual_E34_localEulerFactor_two_pow_zero v hv k hk
  unfold WeierstrassCurve.LFunction
  rw [eulerProduct_apply_ppow_single _ ?hf ?h1 Nat.prime_two v ?ht k]
  · rwa [hcard v,hp2] at hloc
  · intro n
    refine WeierstrassCurve.cofinite_trivial_of_card_tendsto
      (fun w:HeightOneSpectrum (NumberField.RingOfIntegers ℚ) =>
        (w.adicCompletionIntegers ℚ))
      (fun w=>w.adicCompletion ℚ)
      (fun w=>(FearlessSquarefreeCoeff.EnQ 34).baseChange (w.adicCompletion ℚ)) hq ?_ n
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
    rintro ⟨i,hi⟩
    rw [hcard w] at hi
    have hwp := (Rat.HeightOneSpectrum.primesEquiv w).2
    have hi0:i≠0 := by
      rintro rfl
      simp at hi
      have := Nat.one_lt_pow (Nat.one_le_iff_ne_zero.mp hj) Nat.one_lt_two
      omega
    have hdvd:(Rat.HeightOneSpectrum.primesEquiv w:ℕ) ∣ 2^j :=
      hi ▸ dvd_pow_self _ hi0
    have h2 := (Nat.prime_dvd_prime_iff_eq hwp Nat.prime_two).1
      (hwp.dvd_of_dvd_pow hdvd)
    exact hw (Rat.HeightOneSpectrum.primesEquiv.injective
      (Subtype.ext (h2.trans hp2.symm)))

#print axioms true_E34_actual_bad2_ppow_zero
end
end E34Local2
