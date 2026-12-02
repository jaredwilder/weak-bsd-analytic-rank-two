import CyclicSixFields
/-! A Chebotarev-free order-six arithmetic Frobenius theorem for
an arbitrary finite Galois extension of Q with an order-six element.
At infinitely many primes of its cyclic fixed base, the residue degree
is one over Q and actual relative arithmetic Frobenius has order six.
-/
namespace GPT62GeneralFrob
open NumberField IntermediateField GPT62Cyclic
noncomputable section
set_option maxHeartbeats 1500000
variable (E : Type*) [Field E] [NumberField E] [Algebra ℚ E] [FiniteDimensional ℚ E] [IsGalois ℚ E]
variable (g : E ≃ₐ[ℚ] E) (ho : orderOf g = 6)
include ho

theorem infinitely_degree_one_generator_frobenius :
  ¬ ({p : P (K E g) | p.asIdeal.inertiaDeg (O ℚ) = 1 ∧
          p.asIdeal.ramificationIdxIn (O E) = 1 ∧
          ∃ (q : P E) (σ : E ≃ₐ[K E g] E),
              q.asIdeal.under (O (K E g)) = p.asIdeal ∧
              IsArithFrobAt (O (K E g)) σ q.asIdeal ∧
              orderOf σ = 6}).Finite := by
  letI : IsGalois (K E g) (L E g) := L_isGalois E g ho
  letI : IsGalois (K E g) (M E g) := M_isGalois E g ho
  exact BSDDegreeOne.infinitely_degree_one_order_six_frob
    ℚ (K E g) (L E g) (M E g) E
    (L_degree_two E g ho) (M_degree_three E g ho) (degree_six E g ho)

#print axioms infinitely_degree_one_generator_frobenius
end
end GPT62GeneralFrob
