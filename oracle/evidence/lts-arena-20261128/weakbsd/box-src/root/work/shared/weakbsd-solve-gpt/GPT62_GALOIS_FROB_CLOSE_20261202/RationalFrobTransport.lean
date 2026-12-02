import RationalFrobExponent
import Mathlib
/-! True arithmetic Frobenius transport from a relative number-field
prime of residue degree one over Q to the same arithmetic automorphism
over the rational integers. -/
namespace GPT62GeneralFrob
open NumberField Ideal GPT62Cyclic
noncomputable section
set_option maxHeartbeats 1500000
variable (K E : Type*) [Field K] [NumberField K] [Field E] [NumberField E]
variable [Algebra K E] [FiniteDimensional K E] [IsGalois K E]

theorem true_rational_frobenius_of_degree_one (p : P K) (q : P E)
    (hbelow : q.asIdeal.under (O K) = p.asIdeal)
    (hdeg : p.asIdeal.inertiaDeg ℤ = 1)
    (σ : E ≃ₐ[K] E)
    (hf : IsArithFrobAt (O K) σ q.asIdeal) :
    IsArithFrobAt ℤ (σ.restrictScalars ℚ) q.asIdeal := by
  have hcard := tower_residue_card K E p q hbelow hdeg
  intro x
  have h := hf x
  change (σ.restrictScalars ℚ) • x -
    x ^ Nat.card (ℤ ⧸ q.asIdeal.under ℤ) ∈ q.asIdeal
  change σ • x - x ^ Nat.card (O K ⧸ q.asIdeal.under (O K)) ∈ q.asIdeal at h
  rw [← hcard]
  convert h using 1
  apply Subtype.ext
  change (AlgEquiv.restrictScalars ℚ σ) (x : E) - (x : E) ^ _ = σ (x : E) - (x : E) ^ _
  rw [AlgEquiv.restrictScalars_apply]

#print axioms true_rational_frobenius_of_degree_one
end
end GPT62GeneralFrob
