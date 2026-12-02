import DegreeOneSixFrobenius
import Mathlib
/-! From a genuine order-six element of a finite rational Galois group,
construct the actual fixed base field and quadratic/cubic cyclic subfields.
No Chebotarev premise. -/
namespace GPT62GeneralFrob
open NumberField IntermediateField
noncomputable section
set_option maxHeartbeats 1500000
variable (E : Type*) [Field E] [NumberField E] [Algebra ℚ E] [FiniteDimensional ℚ E] [IsGalois ℚ E]
variable (g : E ≃ₐ[ℚ] E) (ho : orderOf g = 6)
def H : Subgroup (E ≃ₐ[ℚ] E) := Subgroup.zpowers g
def K : IntermediateField ℚ E := IntermediateField.fixedField (H E g)
def gen : E ≃ₐ[K E g] E :=
  IntermediateField.subgroupEquivAlgEquiv (H E g) ⟨g, by simp [H]⟩

include ho

theorem degree_six : Module.finrank (K E g) E = 6 := by
  rw [K, IntermediateField.finrank_fixedField_eq_card, H, Nat.card_zpowers, ho]

theorem gen_order : orderOf (gen E g) = 6 := by
  have h := (IntermediateField.subgroupEquivAlgEquiv (H E g)).orderOf_eq
      (⟨g, by simp [H]⟩ : H E g)
  have he : orderOf (⟨g, by simp [H]⟩ : H E g) = orderOf g := by
    exact (orderOf_injective (H E g).subtype Subtype.val_injective
      (⟨g, by simp [H]⟩ : H E g)).symm
  exact h.trans (he.trans ho)

theorem cyclic_galois : IsCyclic (E ≃ₐ[K E g] E) := by
  apply isCyclic_of_orderOf_eq_card (gen E g)
  rw [gen_order E g ho, IsGalois.card_aut_eq_finrank, degree_six E g ho]


def L : IntermediateField (K E g) E :=
   IntermediateField.fixedField (Subgroup.zpowers ((gen E g)^2))
def M : IntermediateField (K E g) E :=
   IntermediateField.fixedField (Subgroup.zpowers ((gen E g)^3))

theorem L_isGalois : IsGalois (K E g) (L E g) := by
  letI : IsCyclic (E ≃ₐ[K E g] E) := cyclic_galois E g ho
  letI : (Subgroup.zpowers ((gen E g)^2)).Normal := Subgroup.normal_of_comm _
  change IsGalois (K E g) (IntermediateField.fixedField (Subgroup.zpowers ((gen E g)^2)))
  exact IsGalois.of_fixedField_normal_subgroup _

theorem M_isGalois : IsGalois (K E g) (M E g) := by
  letI : IsCyclic (E ≃ₐ[K E g] E) := cyclic_galois E g ho
  letI : (Subgroup.zpowers ((gen E g)^3)).Normal := Subgroup.normal_of_comm _
  change IsGalois (K E g) (IntermediateField.fixedField (Subgroup.zpowers ((gen E g)^3)))
  exact IsGalois.of_fixedField_normal_subgroup _

theorem L_degree_two : Module.finrank (K E g) (L E g) = 2 := by
  have h : Module.finrank (L E g) E = 3 := by
    rw [L,IntermediateField.finrank_fixedField_eq_card,Nat.card_zpowers,
      orderOf_pow,gen_order E g ho]
    decide
  have hm := Module.finrank_mul_finrank (K E g) (L E g) E
  rw [h,degree_six E g ho] at hm
  omega

theorem M_degree_three : Module.finrank (K E g) (M E g) = 3 := by
  have h : Module.finrank (M E g) E = 2 := by
    rw [M,IntermediateField.finrank_fixedField_eq_card,Nat.card_zpowers,
      orderOf_pow,gen_order E g ho]
    decide
  have hm := Module.finrank_mul_finrank (K E g) (M E g) E
  rw [h,degree_six E g ho] at hm
  omega

#print axioms degree_six
#print axioms gen_order
#print axioms cyclic_galois
#print axioms L_degree_two
#print axioms M_degree_three
end
end GPT62GeneralFrob
