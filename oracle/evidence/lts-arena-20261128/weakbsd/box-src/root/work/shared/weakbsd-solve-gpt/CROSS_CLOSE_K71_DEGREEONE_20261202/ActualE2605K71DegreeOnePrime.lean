import ActualE2605K71ArithmeticPrimes
import CubicArithmeticFrobenius
/-! Genuine E2605 rational Kummer prime selection with inertia-degree
ONE over the original K71=Q(sqrt(-71)), rather than merely over the
residual three-division field. This is a true number-field arithmetic
upgrade, not an assumed Chebotarev theorem. -/
namespace CrossClosePair
open CrossCloseMorning CrossCloseKummerFp CrossCloseKrull
open CrossCloseSah CrossCloseOdd GPT62Morning groupCohomology
open MorningKummerClose GPT62Cyclic NumberField
open CrossCloseNine CrossCloseCubic
noncomputable section
set_option maxHeartbeats 1500000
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
local instance : FiniteDimensional K71 actualNineField :=
  FiniteDimensional.trans K71 residualField71 actualNineField
abbrev E := CrossCloseCubic.normalThreeField residualField71 actualNineField actualNineLine
local instance : IsScalarTower K71 E actualNineField := IsScalarTower.of_algebraMap_eq' rfl
local instance : FiniteDimensional K71 E :=
  FiniteDimensional.left K71 E actualNineField
local instance : NumberField E := NumberField.of_module_finite K71 E
local instance : FiniteDimensional E actualNineField :=
  FiniteDimensional.right K71 E actualNineField
local instance : IsGalois E actualNineField :=
  IsGalois.tower_top_intermediateField (IntermediateField.fixedField actualNineLine)
local instance : actualNineLine.Normal :=
  firstNineLine_normal actualE2605Pair actualE2605Pair_cont actualE2605Pair_surj

theorem actualE2605_cubic_step_degree :
    Module.finrank E actualNineField=3 := by
  have h9 := quotientField_degree_nine actualE2605Pair
    actualE2605Pair_cont actualE2605Pair_surj
  have h3 := firstNineLine_card actualE2605Pair
    actualE2605Pair_cont actualE2605Pair_surj
  exact (normalThreeField_degrees residualField71 actualNineField
    actualNineLine h9 h3).2

/-- An ACTUAL infinite supply of degree-ONE primes over K71,
unramified and of inertia degree THREE in the true cubic extension
associated to independent rational E2605 Kummer cocycles. -/
theorem actual_E2605_K71_infinite_degree_one_separating_primes :
    ¬ (goodCubicPrime K71 E actualNineField).Finite :=
  infinitely_degree_one_cubic_inert K71 E actualNineField
    actualE2605_cubic_step_degree

#print axioms actualE2605_cubic_step_degree
#print axioms actual_E2605_K71_infinite_degree_one_separating_primes
end
end CrossClosePair
