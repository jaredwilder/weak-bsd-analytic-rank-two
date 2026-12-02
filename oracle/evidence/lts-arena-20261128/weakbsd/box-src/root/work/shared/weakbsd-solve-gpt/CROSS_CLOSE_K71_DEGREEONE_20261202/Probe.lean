import ActualE2605K71ArithmeticPrimes
import CubicArithmeticFrobenius
open CrossClosePair CrossCloseNine CrossCloseCubic CrossCloseMorning
open CrossCloseKummerFp CrossCloseKrull CrossCloseSah CrossCloseOdd GPT62Morning groupCohomology
open MorningKummerClose GPT62Cyclic NumberField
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
local instance : FiniteDimensional residualField71 actualNineField :=
  quotientField_finite actualE2605Pair actualE2605Pair_cont
local instance : NumberField actualNineField :=
  NumberField.of_module_finite residualField71 actualNineField
local instance : IsGalois residualField71 actualNineField :=
  quotientField_galois actualE2605Pair
abbrev E := CrossCloseCubic.normalThreeField residualField71 actualNineField actualNineLine
local instance : IsGalois E actualNineField :=
  IsGalois.tower_top_intermediateField (IntermediateField.fixedField actualNineLine)
local instance : IsScalarTower K71 E actualNineField := IsScalarTower.of_algebraMap_eq' rfl
local instance : FiniteDimensional K71 actualNineField :=
  FiniteDimensional.trans K71 residualField71 actualNineField
local instance : FiniteDimensional K71 E :=
  FiniteDimensional.left K71 E actualNineField
local instance : NumberField E :=
  NumberField.of_module_finite K71 E
local instance : FiniteDimensional E actualNineField :=
  FiniteDimensional.right K71 E actualNineField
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
#check CrossCloseCubic.goodCubicPrime
#check CrossCloseCubic.normalThreeField_degrees
#check CrossCloseCubic.normalThreeField_frobenius_mem
#check GPT62Cyclic.frob_order_full
#check Ideal.inertiaDeg_tower
#check Ideal.inertiaDeg_pos
#check Ideal.inertiaDegIn_eq_inertiaDeg
#check CrossCloseCubic.arith_frob_tower_degree_one
