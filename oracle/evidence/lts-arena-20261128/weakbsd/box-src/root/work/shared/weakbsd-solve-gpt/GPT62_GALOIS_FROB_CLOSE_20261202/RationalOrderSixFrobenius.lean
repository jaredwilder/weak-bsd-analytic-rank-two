import GaloisSixExactUpToInverse
import GaloisSixRestriction
import RationalFrobTransport
/-! True rational arithmetic Frobenius in arbitrary finite Galois E/Q:
infinitely many residue-degree-one primes of the cyclic fixed subfield
realize a chosen order-six element or its inverse at primes above them.
No Chebotarev assumption. -/
namespace GPT62GeneralFrob
open NumberField IntermediateField Ideal GPT62Cyclic
noncomputable section
set_option maxHeartbeats 1500000
variable (E : Type*) [Field E] [NumberField E] [Algebra ℚ E] [FiniteDimensional ℚ E] [IsGalois ℚ E]
variable (g : E ≃ₐ[ℚ] E) (ho : orderOf g = 6)
include ho

theorem infinitely_actual_rational_order_six_frobenius :
  ¬ ({p : P (K E g) | p.asIdeal.inertiaDeg (O ℚ) = 1 ∧
          p.asIdeal.ramificationIdxIn (O E) = 1 ∧
          ∃ (q : P E),
              q.asIdeal.under (O (K E g)) = p.asIdeal ∧
              (IsArithFrobAt ℤ g q.asIdeal ∨
               IsArithFrobAt ℤ g⁻¹ q.asIdeal)}).Finite := by
  intro hf
  apply infinitely_degree_one_exact_up_to_inverse E g ho
  apply hf.subset
  intro p hp
  rcases hp with ⟨hdeg,hunram,q,σ,hbelow,hσ,hor⟩
  have hrat := true_rational_frobenius_of_degree_one
      (K E g) E p q hbelow hdeg σ hσ
  rcases hor with he | hi
  · rw [he,gen_restrict E g] at hrat
    exact ⟨hdeg,hunram,q,hbelow,Or.inl hrat⟩
  · rw [hi,gen_inverse_restrict E g] at hrat
    exact ⟨hdeg,hunram,q,hbelow,Or.inr hrat⟩

#print axioms infinitely_actual_rational_order_six_frobenius
end
end GPT62GeneralFrob
