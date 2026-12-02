import CubicAvoidRamified
/-! Genuine prime p of K split completely in cyclic cubic L/K,
with a selected prime q above p inert in cyclic cubic N/L.
No Chebotarev premise, no arbitrary-degree Frobenius assertion. -/
namespace CrossCloseCubic
open NumberField Ideal Filter Set IsDedekindDomain GPT62Cyclic BSDDegreeOne
noncomputable section
set_option maxHeartbeats 1500000
variable (K L : Type*) [Field K] [NumberField K]
  [Field L] [NumberField L] [Algebra K L] [FiniteDimensional K L]
  [IsGalois K L]

theorem complete_split_of_degree_one (q : P L)
    (hdeg : Module.finrank K L = 3)
    (hf : q.asIdeal.inertiaDeg (O K) = 1)
    (hr : (below K L q).asIdeal.ramificationIdxIn (O L) = 1) :
    below K L q ∈ splitSet K L 3 := by
  classical
  let p:=below K L q
  letI : p.asIdeal.IsPrime := p.isPrime
  letI : q.asIdeal.IsPrime := q.isPrime
  letI : q.asIdeal.LiesOver p.asIdeal := ⟨rfl⟩
  have hfAll : p.asIdeal.inertiaDegIn (O L) = 1 := by
    rw [Ideal.inertiaDegIn_eq_inertiaDeg p.asIdeal q.asIdeal (L ≃ₐ[K] L)]
    exact hf
  have hc := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn
    p.asIdeal (O L) (L ≃ₐ[K] L)
  rw [hr,hfAll,one_mul,mul_one,IsGalois.card_aut_eq_finrank,hdeg] at hc
  let S:=p.asIdeal.primesOver (O L)
  letI : Fintype S := Fintype.ofFinite S
  have hcard : Fintype.card S = 3 := by
    rw [←Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    exact hc
  let e : Fin 3 → S := fun i =>
    (Fintype.equivFin S).symm (Fin.cast hcard.symm i)
  have he : Function.Injective e := by
    intro i j h
    apply Fin.ext
    simpa using congrArg Fin.val ((Fintype.equivFin S).symm.injective h)
  let e' : Fin 3 → P L := fun i =>
    ⟨(e i).val,(e i).property.1,
      Ideal.ne_bot_of_liesOver_of_ne_bot p.ne_bot (e i).val⟩
  have hi : Function.Injective e' := by
    intro i j h
    apply he
    apply Subtype.ext
    exact congrArg HeightOneSpectrum.asIdeal h
  refine ⟨e',hi,?_⟩
  intro i
  have hp : (e i).val.LiesOver p.asIdeal := (e i).property.2
  letI : (e i).val.IsPrime := (e i).property.1
  letI : (e i).val.LiesOver p.asIdeal := hp
  have hfi : (e i).val.inertiaDeg (O K)=1 := by
    rw [←Ideal.inertiaDegIn_eq_inertiaDeg p.asIdeal (e i).val (L ≃ₐ[K] L)]
    exact hfAll
  have hnorm := Ideal.absNorm_pow_inertiaDeg p.asIdeal (e i).val
  change (e' i).asIdeal.under (O K) = p.asIdeal ∧
    absNorm (e' i).asIdeal=absNorm p.asIdeal
  exact ⟨hp.over.symm, by simpa [hfi] using hnorm.symm⟩

variable (N:Type*) [Field N] [NumberField N]
  [Algebra L N] [FiniteDimensional L N] [IsGalois L N]

def selectedCubicLinePrime : Set (P L) :=
  {q | q∈goodCubicPrime K L N ∧
      (below K L q).asIdeal.ramificationIdxIn (O L) = 1 ∧
      below K L q ∈ splitSet K L 3}

/-- An infinite supply of primes splitting entirely in L/K while
one actual prime above them is inert in N/L. This is the exact
arithmetic line requirement for a cyclic cubic residual quotient. -/
theorem infinitely_selected_cubic_line
    (hL:Module.finrank K L=3) (hN:Module.finrank L N=3) :
    ¬ (selectedCubicLinePrime K L N).Finite := by
  intro hf
  apply infinitely_degree_one_cubic_unramified_base K L N hN
  apply hf.subset
  intro q hq
  exact ⟨hq.1,hq.2,complete_split_of_degree_one K L q hL hq.1.1 hq.2⟩

#print axioms complete_split_of_degree_one
#print axioms infinitely_selected_cubic_line
end
end CrossCloseCubic
