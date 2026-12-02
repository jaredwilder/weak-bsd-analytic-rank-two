import SpecifiedCharacterFrobenius
open NumberField
variable (K N : Type*) [Field K] [NumberField K]
  [Field N] [NumberField N]
  [Algebra K N] [FiniteDimensional K N] [IsGalois K N]
  (H:Subgroup (N≃ₐ[K]N))
#synth Field ↥(IntermediateField.fixedField H)
#synth NumberField ↥(IntermediateField.fixedField H)
#synth Algebra K ↥(IntermediateField.fixedField H)
#synth Algebra ↥(IntermediateField.fixedField H) N
#synth IsScalarTower K ↥(IntermediateField.fixedField H) N
#synth FiniteDimensional K ↥(IntermediateField.fixedField H)
#synth FiniteDimensional ↥(IntermediateField.fixedField H) N
#synth IsGalois ↥(IntermediateField.fixedField H) N
#synth Normal ↥(IntermediateField.fixedField H) N
#synth Algebra.IsSeparable ↥(IntermediateField.fixedField H) N
#check IsGalois.of_fixedField_normal_subgroup H
#check IntermediateField.finrank_fixedField_eq_card H
#check Module.finrank_mul_finrank K ↥(IntermediateField.fixedField H) N
