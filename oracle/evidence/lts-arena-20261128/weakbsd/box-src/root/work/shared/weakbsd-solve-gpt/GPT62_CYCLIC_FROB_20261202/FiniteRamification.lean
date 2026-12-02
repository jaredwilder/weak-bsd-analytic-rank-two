import GaloisSplit
namespace GPT62Cyclic
open NumberField Ideal Filter Set IsDedekindDomain
noncomputable section
set_option maxHeartbeats 600000
variable (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L]
variable [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
def underPrime (q : P L) : P K :=
  ⟨q.asIdeal.under (O K), by letI := q.isPrime; infer_instance,
    Ideal.under_ne_bot _ q.ne_bot⟩
theorem finite_ramified :
    {p : P K | p.asIdeal.ramificationIdxIn (O L) ≠ 1}.Finite := by
  letI := FractionRing.liftAlgebra (O K) (FractionRing (O L))
  haveI : Algebra.IsAlgebraic (FractionRing (O K)) (FractionRing (O L)) :=
    isAlgebraic_of_isFractionRing (O K) (O L) (FractionRing (O K)) (FractionRing (O L))
  haveI : Algebra.IsSeparable (FractionRing (O K)) (FractionRing (O L)) := inferInstance
  let D := differentIdeal (O K) (O L)
  have hD : D ≠ ⊥ := differentIdeal_ne_bot
  have hn : 0 < absNorm D := Nat.pos_of_ne_zero (fun h => hD (absNorm_eq_zero_iff.mp h))
  have hf : {q : P L | absNorm q.asIdeal ≤ absNorm D}.Finite := by
    apply Set.Finite.preimage (f := HeightOneSpectrum.asIdeal) _ (Ideal.finite_setOfPred_absNorm_le (absNorm D))
    exact fun _ _ _ _ h => HeightOneSpectrum.ext h
  apply (hf.image (underPrime K L)).subset
  intro p hp
  letI : p.asIdeal.IsPrime := p.isPrime
  obtain ⟨q⟩ := (inferInstance : Nonempty (p.asIdeal.primesOver (O L)))
  letI : q.val.IsPrime := q.property.1
  letI : q.val.LiesOver p.asIdeal := q.property.2
  have hq : q.val ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot p.ne_bot _
  let Q : P L := ⟨q.val,q.property.1,hq⟩
  have hu : ¬ Algebra.IsUnramifiedAt (O K) q.val := by
    intro h
    letI := h
    apply hp
    rw [Ideal.ramificationIdxIn_eq_ramificationIdx p.asIdeal q.val (L ≃ₐ[K] L)]
    exact Ideal.ramificationIdx_eq_one_of_isUnramifiedAt
  have hdvd : q.val ∣ D := dvd_differentIdeal_iff.mpr hu
  refine ⟨Q, Nat.le_of_dvd hn (Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp hdvd)), ?_⟩
  apply HeightOneSpectrum.ext
  exact (Ideal.liesOver_iff _ _ |>.mp q.property.2).symm
end
#print axioms finite_ramified
end GPT62Cyclic
