import ArbitraryLargeOrderSix
import Mathlib
/-! True integer-ring arithmetic Frobenius transport: O(Q)=Z is
implemented by the actual Mathlib ring equivalence, not claimed by rfl. -/
namespace GPT62GeneralFrob
open NumberField Ideal GPT62Cyclic
noncomputable section
set_option maxHeartbeats 1500000
variable (E : Type*) [Field E] [NumberField E] [Algebra ℚ E]

private theorem ringMap_int_to_E :
  (algebraMap (O ℚ) (O E)).comp Rat.ringOfIntegersEquiv.symm.toRingHom =
  (Int.castRingHom (O E)) := by
  ext n
  simp

theorem int_and_rational_ideal_eq (Q:Ideal (O E)) :
  Ideal.map Rat.ringOfIntegersEquiv (Q.under (O ℚ)) = Q.under ℤ := by
  have hcomp := ringMap_int_to_E E
  have hm (z:O ℚ) :
      algebraMap (O ℚ) (O E) z =
      ((Rat.ringOfIntegersEquiv z : ℤ) : O E) := by
    have hh := RingHom.congr_fun hcomp (Rat.ringOfIntegersEquiv z)
    change (algebraMap (O ℚ) (O E)) (Rat.ringOfIntegersEquiv.symm (Rat.ringOfIntegersEquiv z)) =
      ((Rat.ringOfIntegersEquiv z:ℤ):O E) at hh
    simpa only [RingEquiv.symm_apply_apply] using hh
  have hEQ : Q.under (O ℚ) =
      Ideal.comap Rat.ringOfIntegersEquiv (Q.under ℤ) := by
    apply Ideal.ext
    intro z
    change (algebraMap (O ℚ) (O E)) z ∈ Q ↔
        ((Rat.ringOfIntegersEquiv z:ℤ):O E) ∈ Q
    rw [hm z]
  rw [hEQ]
  exact Ideal.map_comap_eq_self_of_equiv Rat.ringOfIntegersEquiv (Q.under ℤ)


theorem int_and_rational_quotient_card (Q:Ideal (O E)) :
  Nat.card ((O ℚ) ⧸ Q.under (O ℚ)) = Nat.card (ℤ ⧸ Q.under ℤ) := by
  let e := (Q.under (O ℚ)).quotientEquiv (Q.under ℤ)
      Rat.ringOfIntegersEquiv (int_and_rational_ideal_eq E Q).symm
  exact Nat.card_congr e.toEquiv

theorem true_integer_frobenius_of_rational [IsGalois ℚ E] (Q:Ideal (O E))
  (g:E ≃ₐ[ℚ] E) (hf:IsArithFrobAt (O ℚ) g Q) :
  IsArithFrobAt ℤ g Q := by
  intro x
  have h := hf x
  change g • x - x ^ Nat.card (ℤ ⧸ Q.under ℤ) ∈ Q
  change g • x - x ^ Nat.card ((O ℚ) ⧸ Q.under (O ℚ)) ∈ Q at h
  rw [←int_and_rational_quotient_card E Q]
  exact h

#print axioms int_and_rational_ideal_eq
#print axioms int_and_rational_quotient_card
#print axioms true_integer_frobenius_of_rational
end
end GPT62GeneralFrob
