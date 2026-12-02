import K71TrueAffineOpen
/-! Actual finite Galois field cut out by the simultaneous torsion
representation plus two continuous mod-3 Kummer cocycles. This is a
real IntermediateField of the algebraic closure, not an abstract type. -/
namespace GPT62GeneralFrob
open GPT62Morning CrossCloseKrull CrossCloseSah groupCohomology IntermediateField
noncomputable section
set_option maxHeartbeats 1500000
local instance : Fact (∀ r:ℚ,r^2 ≠ (-71:ℚ)+0*r) :=
  ⟨fun r h => by nlinarith [sq_nonneg r]⟩
local instance (priority := 2000) : Algebra K71 L71 := AlgebraicClosure.instAlgebra K71
local instance : Algebra.IsAlgebraic ℚ L71 := Algebra.IsAlgebraic.trans ℚ K71 L71
local instance : IsAlgClosure ℚ L71 := ⟨inferInstance,inferInstance⟩
local instance : IsGalois ℚ L71 := IsAlgClosure.isGalois _ _
local instance : DecidableEq K71 := Classical.decEq _
local instance : DecidableEq L71 := Classical.decEq _
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- The actual number field of the affine normal Galois core. -/
def K71AffineField (c d:CH71) : IntermediateField ℚ L71 :=
  fixedField (rationalAffineCore H71 c d)

theorem K71AffineField_fixes_exactly
    (c d:CH71)
    (hcc:LocallyConstantMap H71 VQ71 (evalFun c))
    (hdd:LocallyConstantMap H71 VQ71 (evalFun d)) :
    (K71AffineField c d).fixingSubgroup = rationalAffineCore H71 c d := by
  let N := rationalAffineCore H71 c d
  have hclosed : IsClosed (N:Set GQ71) :=
    N.isClosed_of_isOpen (actual_K71_affine_normal_core_open c d hcc hdd)
  let C : ClosedSubgroup GQ71 := ⟨N,hclosed⟩
  exact InfiniteGalois.fixingSubgroup_fixedField C

theorem K71AffineField_finite
    (c d:CH71)
    (hcc:LocallyConstantMap H71 VQ71 (evalFun c))
    (hdd:LocallyConstantMap H71 VQ71 (evalFun d)) :
    FiniteDimensional ℚ (K71AffineField c d) := by
  have he := K71AffineField_fixes_exactly c d hcc hdd
  apply (InfiniteGalois.isOpen_iff_finite (K71AffineField c d)).mp
  rw [he]
  exact actual_K71_affine_normal_core_open c d hcc hdd

theorem K71AffineField_galois
    (c d:CH71)
    (hcc:LocallyConstantMap H71 VQ71 (evalFun c))
    (hdd:LocallyConstantMap H71 VQ71 (evalFun d)) :
    IsGalois ℚ (K71AffineField c d) := by
  have he := K71AffineField_fixes_exactly c d hcc hdd
  apply (InfiniteGalois.normal_iff_isGalois (K71AffineField c d)).mp
  rw [he]
  exact inferInstance

#print axioms K71AffineField_fixes_exactly
#print axioms K71AffineField_finite
#print axioms K71AffineField_galois
end
end GPT62GeneralFrob
