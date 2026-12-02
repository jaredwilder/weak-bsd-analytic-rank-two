import GaloisSixExactUpToInverse
import Mathlib
/-! Transfer the actual Frobenius exponent for rational-degree-one
base prime ideals: the base residue cardinalities agree. -/
namespace GPT62GeneralFrob
open NumberField Ideal GPT62Cyclic
noncomputable section
set_option maxHeartbeats 1500000
variable (K E : Type*) [Field K] [NumberField K] [Field E] [NumberField E]
variable [Algebra K E] [FiniteDimensional K E]

theorem lower_residue_card (p : P K) (hdeg : p.asIdeal.inertiaDeg ℤ = 1) :
  Nat.card (O K ⧸ p.asIdeal) = Nat.card (ℤ ⧸ p.asIdeal.under ℤ) := by
  letI : p.asIdeal.IsPrime := p.isPrime
  letI : p.asIdeal.LiesOver (p.asIdeal.under ℤ) := ⟨rfl⟩
  have he := Ideal.absNorm_pow_inertiaDeg (p.asIdeal.under ℤ) p.asIdeal
  rw [hdeg,pow_one] at he
  simpa only [Ideal.absNorm_apply, Submodule.cardQuot_apply] using he.symm

theorem tower_residue_card (p : P K) (q : P E)
  (hbelow : q.asIdeal.under (O K) = p.asIdeal)
  (hdeg : p.asIdeal.inertiaDeg ℤ = 1) :
  Nat.card (O K ⧸ q.asIdeal.under (O K)) =
  Nat.card (ℤ ⧸ q.asIdeal.under ℤ) := by
  have hun : q.asIdeal.under ℤ = p.asIdeal.under ℤ := by
    rw [←Ideal.under_under (A:=ℤ) (B:=O K) q.asIdeal,hbelow]
  rw [hbelow,hun]
  exact lower_residue_card K p hdeg

#print axioms lower_residue_card
#print axioms tower_residue_card
end
end GPT62GeneralFrob
