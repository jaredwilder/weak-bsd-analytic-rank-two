import DoubleInert
namespace GPT62Cyclic
open NumberField Ideal Filter Set IsDedekindDomain
noncomputable section
set_option maxHeartbeats 600000
variable (K L M N : Type*) [Field K] [NumberField K] [Field L] [NumberField L]
variable [Field M] [NumberField M] [Field N] [NumberField N]
variable [Algebra K L] [Algebra K M] [Algebra K N] [Algebra L N] [Algebra M N]
variable [IsScalarTower K L N] [IsScalarTower K M N]
variable [FiniteDimensional K L] [FiniteDimensional K M] [FiniteDimensional K N]
variable [IsGalois K L] [IsGalois K M] [IsGalois K N]
theorem six_inertia (p : P K) (hN : Module.finrank K N = 6)
    (hr : p.asIdeal.ramificationIdxIn (O N) = 1)
    (h2 : p.asIdeal.inertiaDegIn (O L) = 2)
    (h3 : p.asIdeal.inertiaDegIn (O M) = 3) :
    p.asIdeal.inertiaDegIn (O N) = 6 := by
  letI : p.asIdeal.IsPrime := p.isPrime
  obtain ⟨q⟩ := (inferInstance : Nonempty (p.asIdeal.primesOver (O N)))
  letI : q.val.IsPrime := q.property.1
  letI : q.val.LiesOver p.asIdeal := q.property.2
  let a := q.val.under (O L)
  let b := q.val.under (O M)
  letI : a.IsPrime := Ideal.IsPrime.under _ _
  letI : b.IsPrime := Ideal.IsPrime.under _ _
  letI : q.val.LiesOver a := ⟨rfl⟩
  letI : q.val.LiesOver b := ⟨rfl⟩
  have ha : a.LiesOver p.asIdeal := by
    constructor
    change p.asIdeal = (q.val.comap (algebraMap (O L) (O N))).comap (algebraMap (O K) (O L))
    rw [Ideal.comap_comap, ← IsScalarTower.algebraMap_eq]
    exact q.property.2.over
  have hb : b.LiesOver p.asIdeal := by
    constructor
    change p.asIdeal = (q.val.comap (algebraMap (O M) (O N))).comap (algebraMap (O K) (O M))
    rw [Ideal.comap_comap, ← IsScalarTower.algebraMap_eq]
    exact q.property.2.over
  letI := ha
  letI := hb
  have hqN := Ideal.inertiaDegIn_eq_inertiaDeg p.asIdeal q.val (N ≃ₐ[K] N)
  have hqL := Ideal.inertiaDegIn_eq_inertiaDeg p.asIdeal a (L ≃ₐ[K] L)
  have hqM := Ideal.inertiaDegIn_eq_inertiaDeg p.asIdeal b (M ≃ₐ[K] M)
  have ht2 := Ideal.inertiaDeg_tower (R := O K) a q.val
  have ht3 := Ideal.inertiaDeg_tower (R := O K) b q.val
  rw [← hqN, ← hqL, h2] at ht2
  rw [← hqN, ← hqM, h3] at ht3
  have hd2 : 2 ∣ p.asIdeal.inertiaDegIn (O N) := ⟨_, ht2⟩
  have hd3 : 3 ∣ p.asIdeal.inertiaDegIn (O N) := ⟨_, ht3⟩
  have hd6 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 2 3) hd2 hd3
  have hc := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn
    p.asIdeal (O N) (N ≃ₐ[K] N)
  rw [hr, one_mul, IsGalois.card_aut_eq_finrank,hN] at hc
  have hd : p.asIdeal.inertiaDegIn (O N) ∣ 6 := ⟨_,hc.symm.trans (mul_comm _ _)⟩
  exact Nat.dvd_antisymm hd hd6
theorem infinitely_six_inert (hL : Module.finrank K L = 2)
    (hM : Module.finrank K M = 3) (hN : Module.finrank K N = 6) :
    ¬ ({p : P K | p.asIdeal.ramificationIdxIn (O N) = 1 ∧
        p.asIdeal.inertiaDegIn (O N) = 6}).Finite := by
  intro hf
  apply infinitely_double_inert K L M hL hM
  apply (hf.union (finite_ramified K N)).subset
  intro p hp
  by_cases hr : p.asIdeal.ramificationIdxIn (O N) = 1
  · exact Or.inl ⟨hr, six_inertia K L M N p hN hr hp.2.2.1 hp.2.2.2⟩
  · exact Or.inr hr
end
#print axioms six_inertia
#print axioms infinitely_six_inert
end GPT62Cyclic
