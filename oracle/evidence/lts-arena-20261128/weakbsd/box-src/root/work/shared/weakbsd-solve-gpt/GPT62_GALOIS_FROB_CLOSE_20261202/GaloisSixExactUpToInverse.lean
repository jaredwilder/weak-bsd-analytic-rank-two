import GaloisSixFrobenius
import CyclicSixGenerator
/-! Real order-six arithmetic Frobenius in a finite Galois extension,
with the actual generator restricted to g or its inverse. -/
namespace GPT62GeneralFrob
open NumberField IntermediateField GPT62Cyclic
noncomputable section
set_option maxHeartbeats 1500000
variable (E : Type*) [Field E] [NumberField E] [Algebra ℚ E] [FiniteDimensional ℚ E] [IsGalois ℚ E]
variable (g : E ≃ₐ[ℚ] E) (ho : orderOf g = 6)
include ho

theorem infinitely_degree_one_exact_up_to_inverse :
  ¬ ({p : P (K E g) | p.asIdeal.inertiaDeg (O ℚ) = 1 ∧
          p.asIdeal.ramificationIdxIn (O E) = 1 ∧
          ∃ (q : P E) (σ : E ≃ₐ[K E g] E),
              q.asIdeal.under (O (K E g)) = p.asIdeal ∧
              IsArithFrobAt (O (K E g)) σ q.asIdeal ∧
              (σ = gen E g ∨ σ = (gen E g)⁻¹)}).Finite := by
  intro hf
  apply infinitely_degree_one_generator_frobenius E g ho
  apply hf.subset
  intro p hp
  rcases hp with ⟨hdeg,hunram,q,σ,hq,hfrob,horder⟩
  exact ⟨hdeg,hunram,q,σ,hq,hfrob,
     actual_relative_generator_or_inverse E g ho σ horder⟩

#print axioms infinitely_degree_one_exact_up_to_inverse
end
end GPT62GeneralFrob
