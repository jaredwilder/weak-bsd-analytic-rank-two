import K71TrueAffineOrderSix
import K71RationalFiniteLevel
open GPT62Morning CrossCloseKrull
noncomputable section
local instance : Fact (∀ r:ℚ,r^2 ≠ (-71:ℚ)+0*r) :=
  ⟨fun r h => by nlinarith [sq_nonneg r]⟩
local instance (priority := 2000) : Algebra K71 L71 := AlgebraicClosure.instAlgebra K71
local instance : Algebra.IsAlgebraic ℚ L71 := Algebra.IsAlgebraic.trans ℚ K71 L71
local instance : IsAlgClosure ℚ L71 := ⟨inferInstance,inferInstance⟩
local instance : IsGalois ℚ L71 := IsAlgClosure.isGalois _ _
example (E:IntermediateField ℚ L71) [FiniteDimensional ℚ E] [Normal ℚ E] :
  E.fixingSubgroup.Normal := by
  letI : Algebra.IsSeparable ℚ E := (Algebra.IsAlgebraic.of_finite ℚ E).isSeparable_of_perfectField
  letI : IsGalois ℚ E := IsGalois.mk
  haveI : IsGalois ℚ E := IsGalois.mk
  have hw : IsGalois ℚ (E:Type) := inferInstance
  have hx : IsGalois ℚ E := inferInstance
  exact @IsGalois.fixingSubgroup_normal_of_isGalois ℚ L71 _ _ _ E (inferInstance : IsGalois ℚ L71) hw
end
#check @IsGalois.fixingSubgroup_normal_of_isGalois
#check @IsGalois.mk
