import ExactCubicLineFrobenius
/-! Genuine prime selection over K with a selected nonzero order-three
Galois character of Gal(N/L) and fixed cubic subfield L.
The character value on the actual arithmetic Frobenius is proved nonzero.
No general Chebotarev premise. -/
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

def selectedCharacterPrime (χ:(N≃ₐ[L]N)→*Multiplicative (ZMod 3)) :
    Set (P L) :=
  {q | q∈selectedCubicLinePrime K L N ∧
       ∃ (Q:P N) (g:N≃ₐ[K]N) (gL:N≃ₐ[L]N),
         Q.asIdeal.under (O L)=q.asIdeal ∧
         Q.asIdeal.under (O K)=(below K L q).asIdeal ∧
         IsArithFrobAt (O K) g Q.asIdeal ∧
         g=AlgEquiv.restrictScalars K gL ∧
         orderOf g=3 ∧ χ gL ≠1}

theorem infinitely_specified_cubic_character
    (hL:Module.finrank K L=3) (hN:Module.finrank L N=3)
    (χ:(N≃ₐ[L]N)→*Multiplicative (ZMod 3))
    (hχ:∃ g:N≃ₐ[L]N,χ g≠1) :
    ¬ (selectedCharacterPrime K L N χ).Finite := by
  intro hf
  apply infinitely_cubic_detected_scalar K L N hL hN χ hχ
  apply hf.subset
  intro q hq
  obtain ⟨Q,gL,hQg,hfrob,hχg⟩:=hq.2
  have hbase : Q.asIdeal.under (O K)=(below K L q).asIdeal := by
    rw [←Ideal.under_under (A:=O K) (B:=O L) Q.asIdeal,hQg]
    rfl
  have hgen : IsArithFrobAt (O K) (AlgEquiv.restrictScalars K gL) Q.asIdeal := by
    apply arith_frob_tower_degree_one K L N Q gL hfrob
    rw [hQg]
    exact hq.1.1.1
  have hcard : Nat.card (N≃ₐ[L]N)=3 :=
    (IsGalois.card_aut_eq_finrank L N).trans hN
  have hinj : Function.Injective χ :=
    hom_injective_of_prime_card_nontrivial hcard χ hχ
  have hnon : gL ≠1 := by
    intro hg
    apply hχg
    rw [hg,map_one]
  have horder : orderOf gL=3 := by
    have hh : orderOf gL ∣ 3 := by
      have h := orderOf_dvd_card (x:=gL)
      rw [←Nat.card_eq_fintype_card,hcard] at h
      exact h
    exact orderOf_eq_prime (orderOf_dvd_iff_pow_eq_one.mp hh) hnon
  have ho : orderOf (AlgEquiv.restrictScalars K gL)=3 := by
    have hh := orderOf_injective (AlgEquiv.restrictScalarsHom K)
      (AlgEquiv.restrictScalars_injective K) gL
    simpa using hh.trans horder
  exact ⟨hq.1,Q,AlgEquiv.restrictScalars K gL,gL,
    hQg,hbase,hgen,rfl,ho,hχg⟩

#print axioms infinitely_specified_cubic_character
end
end CrossCloseCubic
