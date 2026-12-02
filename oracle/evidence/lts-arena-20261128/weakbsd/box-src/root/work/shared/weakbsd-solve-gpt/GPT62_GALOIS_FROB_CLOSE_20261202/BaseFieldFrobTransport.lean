import RationalFrobTransport
import Mathlib
/-! True Frobenius transport across a tower F/K/E at primes of
relative residue degree one over F, without identifying O(Q) with Z. -/
namespace GPT62GeneralFrob
open NumberField Ideal GPT62Cyclic
noncomputable section
set_option maxHeartbeats 1500000
variable (F K E : Type*) [Field F] [NumberField F] [Field K] [NumberField K]
variable [Field E] [NumberField E] [Algebra F K] [Algebra K E] [Algebra F E]
variable [IsScalarTower F K E] [FiniteDimensional K E] [IsGalois K E] [IsGalois F E]

theorem lower_residue_card_F (p : P K) (hdeg : p.asIdeal.inertiaDeg (O F) = 1) :
  Nat.card (O K ⧸ p.asIdeal) = Nat.card (O F ⧸ p.asIdeal.under (O F)) := by
  letI : p.asIdeal.IsPrime := p.isPrime
  letI : p.asIdeal.LiesOver (p.asIdeal.under (O F)) := ⟨rfl⟩
  have he := Ideal.absNorm_pow_inertiaDeg (p.asIdeal.under (O F)) p.asIdeal
  rw [hdeg,pow_one] at he
  simpa only [Ideal.absNorm_apply, Submodule.cardQuot_apply] using he.symm

theorem tower_residue_card_F (p : P K) (q : P E)
  (hbelow : q.asIdeal.under (O K) = p.asIdeal)
  (hdeg : p.asIdeal.inertiaDeg (O F) = 1) :
  Nat.card (O K ⧸ q.asIdeal.under (O K)) =
  Nat.card (O F ⧸ q.asIdeal.under (O F)) := by
  have hun : q.asIdeal.under (O F) = p.asIdeal.under (O F) := by
    rw [←Ideal.under_under (A:=O F) (B:=O K) q.asIdeal,hbelow]
  rw [hbelow,hun]
  exact lower_residue_card_F F K p hdeg

theorem true_base_field_frobenius_of_degree_one (p : P K) (q : P E)
    (hbelow : q.asIdeal.under (O K) = p.asIdeal)
    (hdeg : p.asIdeal.inertiaDeg (O F) = 1)
    (σ : E ≃ₐ[K] E)
    (hf : IsArithFrobAt (O K) σ q.asIdeal) :
    IsArithFrobAt (O F) (σ.restrictScalars F) q.asIdeal := by
  have hcard := tower_residue_card_F F K E p q hbelow hdeg
  intro x
  have h := hf x
  change (σ.restrictScalars F) • x -
    x ^ Nat.card (O F ⧸ q.asIdeal.under (O F)) ∈ q.asIdeal
  change σ • x - x ^ Nat.card (O K ⧸ q.asIdeal.under (O K)) ∈ q.asIdeal at h
  rw [← hcard]
  convert h using 1
  apply Subtype.ext
  change (AlgEquiv.restrictScalars F σ) (x : E) - (x : E) ^ _ = σ (x : E) - (x : E) ^ _
  rw [AlgEquiv.restrictScalars_apply]

#print axioms lower_residue_card_F
#print axioms true_base_field_frobenius_of_degree_one
end
end GPT62GeneralFrob
