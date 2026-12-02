import Mathlib
import DegreeOneSixFrobenius
open NumberField IntermediateField
variable (E : Type*) [Field E] [NumberField E] [Algebra ℚ E] [FiniteDimensional ℚ E] [IsGalois ℚ E]
variable (g : E ≃ₐ[ℚ] E) (ho : orderOf g = 6)
abbrev H : Subgroup (E ≃ₐ[ℚ] E) := Subgroup.zpowers g
abbrev K : IntermediateField ℚ E := IntermediateField.fixedField (H E g)
#synth Field (K E g)
#synth NumberField (K E g)
#synth Algebra (K E g) E
#synth FiniteDimensional (K E g) E
#synth IsGalois (K E g) E
#check Nat.card_zpowers
#check IntermediateField.finrank_fixedField_eq_card
#check IntermediateField.fixedField_le
#check IntermediateField.fixedField_le_iff
#check IsGalois.card_aut_eq_finrank
#check IntermediateField.subgroupEquivAlgEquiv
#check Subgroup.zpowers_pow_le_zpowers
#check Subgroup.zpowers_le
#check orderOf_pow
#check orderOf_pow_of_coprime
#check Subgroup.zpowers_pow
#check IsCyclic.normal_of_subgroup
#check Subgroup.Normal
#check Subgroup.normal_of_comm
#check IsCyclic.normal
#check IsCyclic.normal_subgroup
#check Subgroup.normal_of_normalizer_eq_top
#check IsGalois.of_fixedField_normal_subgroup
#check Subgroup.normal_of_normal
#check IntermediateField.finrank_mul_finrank
#check IntermediateField.finrank_eq
#check finrank_mul_finrank
#check IntermediateField.finrank_eq_card_fixingSubgroup
