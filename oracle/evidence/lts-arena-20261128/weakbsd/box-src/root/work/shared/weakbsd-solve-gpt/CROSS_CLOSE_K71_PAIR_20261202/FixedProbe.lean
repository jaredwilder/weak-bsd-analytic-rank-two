import ActualK71PairContinuous
import ResidualFiniteLevel
import Mathlib.FieldTheory.Galois.Infinite
open CrossCloseMorning CrossCloseOdd CrossCloseSah CrossCloseFiniteLevel
#check ResidualFiniteLevel
#check CrossCloseFiniteLevel.residual_kernel_open
#check Subgroup.isClosed_of_isOpen
#check InfiniteGalois.fixingSubgroup_fixedField
#check InfiniteGalois.isOpen_iff_finite
#check IntermediateField.fixingSubgroupEquiv
#check IntermediateField.fixedField
#check IntermediateField.restrict
#check IntermediateField.restrictNormalHom
#check IntermediateField.restrictNormalHom_ker
#check IntermediateField.finrank_eq_fixingSubgroup_index
#check NumberField.of_module_finite
#check IsGalois.tower_top_intermediateField
#check Subgroup.Normal
#check Subgroup.normal_iff
#check Subgroup.Normal.conj_mem
#check Subgroup.Normal.conj_mem'
#check Subgroup.Normal.conj_mem
#check AlgEquiv.restrictScalars
#check AlgEquiv.restrictScalarsHom
#check AlgEquiv.restrictScalars_injective
#check Subgroup.subtype
#check MonoidHom.codRestrict
#check MulEquiv.ofBijective
#check IsGalois.of_fixedField_normal_subgroup
#synth NumberField K71
#synth IsGalois K71 L71
