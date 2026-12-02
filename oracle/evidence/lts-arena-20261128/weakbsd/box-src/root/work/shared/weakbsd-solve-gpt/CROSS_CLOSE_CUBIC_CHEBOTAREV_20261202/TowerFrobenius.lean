import CubicCharacterDetection
/-! An actual arithmetic Frobenius of a prime of N/L is an arithmetic
Frobenius for the prime downstairs in K when its residue degree over K
is one. This is the naturality needed to turn a cubic test over L into
a prescribed line of Gal(N/K). -/
namespace CrossCloseCubic
open NumberField Ideal Filter Set IsDedekindDomain GPT62Cyclic BSDDegreeOne
noncomputable section
set_option maxHeartbeats 1500000
variable (K L N : Type*) [Field K] [NumberField K]
  [Field L] [NumberField L] [Field N] [NumberField N]
  [Algebra K L] [Algebra L N] [Algebra K N] [IsScalarTower K L N]
  [FiniteDimensional K L] [FiniteDimensional L N] [IsGalois K N] [IsGalois L N]

theorem arith_frob_tower_degree_one
    (Q:P N) (g:N≃ₐ[L] N)
    (hf:IsArithFrobAt (O L) g Q.asIdeal)
    (hdeg:(Q.asIdeal.under (O L)).inertiaDeg (O K)=1) :
    IsArithFrobAt (O K) (AlgEquiv.restrictScalars K g) Q.asIdeal := by
  let q:=Q.asIdeal.under (O L)
  let p:=q.under (O K)
  letI : Q.asIdeal.IsPrime := Q.isPrime
  letI : q.IsPrime := Ideal.IsPrime.under (O L) Q.asIdeal
  letI : q.LiesOver p := ⟨rfl⟩
  have hn := Ideal.absNorm_pow_inertiaDeg p q
  rw [hdeg,pow_one] at hn
  have he : Q.asIdeal.under (O K)=p := by
    exact (Ideal.under_under (A:=O K) (B:=O L) Q.asIdeal).symm
  intro x
  have hh:=hf x
  change (AlgEquiv.restrictScalars K g) • x -
    x ^ Nat.card (O K ⧸ Q.asIdeal.under (O K)) ∈ Q.asIdeal
  change g • x - x ^ Nat.card (O L ⧸ Q.asIdeal.under (O L)) ∈ Q.asIdeal at hh
  rw [he]
  have heq : (AlgEquiv.restrictScalars K g) • x = g • x := by
    apply Subtype.ext
    rfl
  rw [heq]
  simpa only [show Nat.card (O K ⧸ p) = Nat.card (O L ⧸ q) from hn] using hh

#print axioms arith_frob_tower_degree_one
end
end CrossCloseCubic
