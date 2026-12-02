import ActualK71PairContinuous
import ResidualFiniteLevel
import Mathlib.FieldTheory.Galois.Infinite
/-! Genuine finite splitting field of E2605[3] over the alternate
Heegner field K71, and exact identification of its absolute Galois
group with the actual residual action kernel. -/
namespace CrossClosePair
open CrossCloseMorning CrossCloseKummerFp CrossCloseKrull
open CrossCloseSah CrossCloseOdd GPT62Morning groupCohomology
open CrossCloseFiniteLevel
noncomputable section
set_option maxHeartbeats 1500000
local instance : Fact (∀ r:ℚ,r^2 ≠ (-71:ℚ)+0*r) :=
  ⟨fun r h => by nlinarith [sq_nonneg r]⟩
local instance (priority := 2000) : Algebra K71 L71 := AlgebraicClosure.instAlgebra K71
local instance : DecidableEq K71 := Classical.decEq _
local instance : DecidableEq L71 := Classical.decEq _
local instance : IsGalois K71 L71 := IsAlgClosure.isGalois _ _
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

abbrev residualKernel71 := actionKernel G71 T71
def residualField71 : IntermediateField K71 L71 :=
  IntermediateField.fixedField residualKernel71

theorem residualKernel71_normal : residualKernel71.Normal := by
  constructor
  intro n hn g
  intro t
  change (g*n*g⁻¹) • t=t
  rw [mul_smul,mul_smul,hn (g⁻¹ • t),smul_inv_smul]

theorem residualKernel71_open : IsOpen (residualKernel71:Set G71) :=
  residual_kernel_open (L:=L71) B71 (by norm_num)

theorem residualField71_fixed :
    residualField71.fixingSubgroup=residualKernel71 := by
  let J : ClosedSubgroup G71 :=
    ⟨residualKernel71,Subgroup.isClosed_of_isOpen _ residualKernel71_open⟩
  exact InfiniteGalois.fixingSubgroup_fixedField J

theorem residualField71_finite : FiniteDimensional K71 residualField71 := by
  apply (InfiniteGalois.isOpen_iff_finite residualField71).mp
  rw [residualField71_fixed]
  exact residualKernel71_open

theorem residualField71_galois : IsGalois K71 residualField71 := by
  letI : residualKernel71.Normal := residualKernel71_normal
  exact IsGalois.of_fixedField_normal_subgroup residualKernel71

theorem residualField71_numberField : NumberField residualField71 := by
  letI : FiniteDimensional K71 residualField71 := residualField71_finite
  exact NumberField.of_module_finite K71 residualField71

def residualGaloisEquiv :
    (L71≃ₐ[residualField71]L71) ≃* residualKernel71 :=
  (IntermediateField.fixingSubgroupEquiv residualField71).symm.trans
    (MulEquiv.subgroupCongr residualField71_fixed)

theorem residualGaloisEquiv_apply (g:L71≃ₐ[residualField71]L71) :
    (residualGaloisEquiv g).val=AlgEquiv.restrictScalars K71 g := by
  rfl

#print axioms residualKernel71_normal
#print axioms residualKernel71_open
#print axioms residualField71_fixed
#print axioms residualField71_finite
#print axioms residualField71_galois
#print axioms residualField71_numberField
#print axioms residualGaloisEquiv
#print axioms residualGaloisEquiv_apply
end
end CrossClosePair
