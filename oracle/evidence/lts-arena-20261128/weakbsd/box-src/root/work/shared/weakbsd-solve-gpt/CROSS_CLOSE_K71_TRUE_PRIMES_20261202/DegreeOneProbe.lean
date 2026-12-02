import ActualE2605K71ArithmeticPrimes
open CrossClosePair CrossCloseNine CrossCloseCubic CrossCloseMorning
open CrossCloseKummerFp CrossCloseKrull CrossCloseSah CrossCloseOdd GPT62Morning groupCohomology
open MorningKummerClose GPT62Cyclic
noncomputable section
local instance : Fact (∀ r:ℚ,r^2 ≠ (-71:ℚ)+0*r) :=
  ⟨fun r h => by nlinarith [sq_nonneg r]⟩
local instance (priority := 2000) : Algebra K71 L71 := AlgebraicClosure.instAlgebra K71
local instance : DecidableEq K71 := Classical.decEq _
local instance : DecidableEq L71 := Classical.decEq _
local instance : IsGalois K71 L71 := IsAlgClosure.isGalois _ _
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance : FiniteDimensional K71 residualField71 := residualField71_finite
local instance : NumberField residualField71 := residualField71_numberField
local instance : IsGalois residualField71 L71 :=
  IsGalois.tower_top_intermediateField residualField71
abbrev E := CrossCloseCubic.normalThreeField residualField71 actualNineField actualNineLine
#synth NumberField K71
#synth NumberField E
#synth NumberField actualNineField
#synth Algebra K71 E
#synth Algebra E actualNineField
#synth Algebra K71 actualNineField
#synth IsScalarTower K71 E actualNineField
#synth FiniteDimensional K71 E
#synth FiniteDimensional E actualNineField
#synth IsGalois E actualNineField
#synth FiniteDimensional K71 actualNineField
#check CrossCloseCubic.infinitely_degree_one_cubic_inert
#check CrossCloseCubic.normalThreeField_degrees
#check CrossCloseCubic.normalThreeField_frobenius_mem
#check GPT62Cyclic.frob_order_full
#check IntermediateField.fixingSubgroupEquiv
#check IntermediateField.subgroupEquivAlgEquiv
#check IntermediateField.fixingSubgroup_fixedField
#check IsGalois.tower_top_intermediateField
#check IsGalois.tower_top
#check IsGalois.of_fixedField_normal_subgroup
