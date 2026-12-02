import TowerFrobenius
/-! Genuine specified normal-subgroup Frobenius line over the base
number field, without Chebotarev. Primes of K split in L, but their
arithmetic Frobenius in N/K is a nonidentity member of Gal(N/L).
Works for any Galois tower of degrees 3 and 3. -/
namespace CrossCloseCubic
open NumberField Ideal Filter Set IsDedekindDomain GPT62Cyclic BSDDegreeOne
noncomputable section
set_option maxHeartbeats 1500000
variable (K L : Type*) [Field K] [NumberField K]
  [Field L] [NumberField L] [Algebra K L] [FiniteDimensional K L]
  [IsGalois K L]
variable (N:Type*) [Field N] [NumberField N]
  [Algebra L N] [Algebra K N] [IsScalarTower K L N]
  [FiniteDimensional L N] [FiniteDimensional K N]
  [IsGalois L N] [IsGalois K N]

def selectedBaseCubicFrobenius : Set (P L) :=
  {q | q∈selectedCubicLinePrime K L N ∧
       ∃ (Q:P N) (g:N≃ₐ[K] N) (gL:N≃ₐ[L] N),
         Q.asIdeal.under (O L)=q.asIdeal ∧
         Q.asIdeal.under (O K)=(below K L q).asIdeal ∧
         IsArithFrobAt (O K) g Q.asIdeal ∧
         g=AlgEquiv.restrictScalars K gL ∧
         g≠1 ∧ orderOf g=3}

theorem infinitely_specified_cubic_line_frobenius
    (hL:Module.finrank K L=3) (hN:Module.finrank L N=3) :
    ¬ (selectedBaseCubicFrobenius K L N).Finite := by
  intro hf
  apply infinitely_selected_cubic_frobenius K L N hL hN
  apply hf.subset
  intro q hq
  obtain ⟨Q,gL,hQg,hfrob,hord⟩:=hq.2
  have hbase : Q.asIdeal.under (O K)=(below K L q).asIdeal := by
    rw [←Ideal.under_under (A:=O K) (B:=O L) Q.asIdeal,hQg]
    rfl
  have hgen : IsArithFrobAt (O K) (AlgEquiv.restrictScalars K gL) Q.asIdeal := by
    apply arith_frob_tower_degree_one K L N Q gL hfrob
    rw [hQg]
    exact hq.1.1.1
  have hnon : gL≠1 := by
    intro hg
    rw [hg,orderOf_one] at hord
    norm_num at hord
  have hgK : AlgEquiv.restrictScalars K gL≠1 := by
    intro hz
    have hone : AlgEquiv.restrictScalars K (1:N≃ₐ[L]N) = 1 :=
      by
        ext x
        rfl
    have he : AlgEquiv.restrictScalars K gL =
        AlgEquiv.restrictScalars K (1:N≃ₐ[L]N) := by
      rw [hone]
      exact hz
    exact hnon (AlgEquiv.restrictScalars_injective K he)
  have hgorder : orderOf (AlgEquiv.restrictScalars K gL)=3 := by
    have hh := orderOf_injective (AlgEquiv.restrictScalarsHom K)
      (AlgEquiv.restrictScalars_injective K) gL
    simpa using hh.trans hord
  exact ⟨hq.1,Q,AlgEquiv.restrictScalars K gL,gL,
    hQg,hbase,hgen,rfl,hgK,hgorder⟩

#print axioms infinitely_specified_cubic_line_frobenius
end
end CrossCloseCubic
