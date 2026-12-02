import NormalThreeSubgroupPrime
import DegreeOneSixFrobenius
/-! Genuine arithmetic prime selection for a two-step 3 by 6 Galois
tower: find infinitely many degree-one rational-base primes splitting
in the first cubic field, with order-six Frobenius in the final sextic
field over the cubic field. Does not use general Chebotarev. -/
namespace CrossCloseCubic
open NumberField Ideal Filter Set IsDedekindDomain GPT62Cyclic BSDDegreeOne
noncomputable section
set_option maxHeartbeats 1500000
variable (F K L M N : Type*)
  [Field F] [NumberField F] [Field K] [NumberField K]
  [Field L] [NumberField L] [Field M] [NumberField M]
  [Field N] [NumberField N]
  [Algebra F K] [Algebra K L] [Algebra K M] [Algebra K N]
  [Algebra L N] [Algebra M N] [Algebra F N]
  [IsScalarTower K L N] [IsScalarTower K M N] [IsScalarTower F K N]
  [FiniteDimensional F K] [FiniteDimensional K L]
  [FiniteDimensional K M] [FiniteDimensional K N]
  [IsGalois F K] [IsGalois K L] [IsGalois K M]
  [IsGalois K N] [IsGalois F N]

def degreeEighteenPrime : Set (P K) :=
  {q | q.asIdeal.inertiaDeg (O F)=1 ∧
       q.asIdeal.ramificationIdxIn (O N)=1 ∧
       (below F K q).asIdeal.ramificationIdxIn (O K)=1 ∧
       below F K q ∈ splitSet F K 3 ∧
       ∃ (Q:P N) (g:N≃ₐ[F]N) (gK:N≃ₐ[K]N),
         Q.asIdeal.under (O K)=q.asIdeal ∧
         Q.asIdeal.under (O F)=(below F K q).asIdeal ∧
         IsArithFrobAt (O F) g Q.asIdeal ∧
         g=AlgEquiv.restrictScalars F gK ∧ orderOf g=6}

/-- Special but unconditional degree-eighteen arithmetic Frobenius
selection: a prime splits in a specified cubic subfield while carrying
a genuine order-six Frobenius in its sextic complement. -/
theorem infinitely_degree_eighteen_frobenius
    (hFK : Module.finrank F K=3)
    (hKL: Module.finrank K L=2) (hKM:Module.finrank K M=3)
    (hKN:Module.finrank K N=6) :
    ¬ (degreeEighteenPrime F K N).Finite := by
  intro hf
  have hold := infinitely_degree_one_order_six_frob F K L M N hKL hKM hKN
  apply hold
  apply (hf.union (finite_overBad F K
    {p|p.asIdeal.ramificationIdxIn (O K)≠1} (finite_ramified F K))).subset
  intro q hq
  by_cases hr : (below F K q).asIdeal.ramificationIdxIn (O K)=1
  · obtain ⟨Q,gK,hQg,hfrob,hord⟩:=hq.2.2
    have hsplit : below F K q∈splitSet F K 3 :=
      complete_split_of_degree_one F K q hFK hq.1 hr
    have hbase : Q.asIdeal.under (O F)=(below F K q).asIdeal := by
      rw [←Ideal.under_under (A:=O F) (B:=O K) Q.asIdeal,hQg]
      rfl
    have hF : IsArithFrobAt (O F) (AlgEquiv.restrictScalars F gK) Q.asIdeal :=
      arith_frob_tower_degree_one F K N Q gK hfrob (by rw [hQg]; exact hq.1)
    have horder : orderOf (AlgEquiv.restrictScalars F gK)=6 := by
      have hh := orderOf_injective (AlgEquiv.restrictScalarsHom F)
        (AlgEquiv.restrictScalars_injective F) gK
      simpa using hh.trans hord
    exact Or.inl ⟨hq.1,hq.2.1,hr,hsplit,Q,AlgEquiv.restrictScalars F gK,gK,
      hQg,hbase,hF,rfl,horder⟩
  · exact Or.inr hr

#print axioms infinitely_degree_eighteen_frobenius
end
end CrossCloseCubic
