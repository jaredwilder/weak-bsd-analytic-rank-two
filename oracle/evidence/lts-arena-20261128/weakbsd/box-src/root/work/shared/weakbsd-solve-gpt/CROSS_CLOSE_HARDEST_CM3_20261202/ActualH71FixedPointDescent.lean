import ActualRationalCurveEq
import ActualInertPrimeEigenClosed
/-! Genuine fixed-point Galois descent for actual E2605 over K71 from
rational absolute Galois subgroup H71, with zero surrogate assumptions.
Transport actual H71 action through torsion curve equivalence, then
use actual Mathlib infinite Galois fixed-coordinate descent. -/
namespace CrossCloseCM3
open GPT62Morning CrossCloseHardParity
open CrossCloseKummerFp CrossCloseSah CrossCloseElliptic CrossCloseOdd
open WeierstrassCurve WeierstrassCurve.Affine
noncomputable section
set_option maxHeartbeats 1500000
local instance : Fact (∀ r:ℚ,r^2 ≠ (-71:ℚ)+0*r) :=
  ⟨fun r h => by nlinarith [sq_nonneg r]⟩
local instance (priority := 2000) : Algebra K71 L71 := AlgebraicClosure.instAlgebra K71
local instance : Algebra.IsAlgebraic ℚ L71 := Algebra.IsAlgebraic.trans ℚ K71 L71
local instance : IsAlgClosure ℚ L71 := ⟨inferInstance,inferInstance⟩
local instance : IsGalois ℚ L71 := IsAlgClosure.isGalois _ _
local instance : IsGalois K71 L71 := IsAlgClosure.isGalois _ _
local instance : DecidableEq K71 := Classical.decEq _
local instance : DecidableEq L71 := Classical.decEq _
local instance : DecidableEq ℚ := Classical.decEq _
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

theorem actual_H71_fixed_point_descent
    (U:AQ71) (hU:∀ g:H71,g•U=U) :
    ∃ V:(EK71.baseChange K71).Point,
      (rationalFixedHom (K:=L71) EK71 V).val=pointEquiv71 U := by
  have he : pointEquiv71 U ∈ fixed G71 AK71 := by
    intro g
    have hh := hU (H71Equiv g)
    have hcomp:=action_point_compat g U
    have hcoe : (H71Equiv g).val = restrictQ71 g := rfl
    have hh' : restrictQ71 g • U=U := by
      rw [←hcoe]
      exact hh
    rw [hh'] at hcomp
    exact hcomp.symm
  obtain ⟨V,hV⟩ := rationalFixed_surjective EK71
    (⟨pointEquiv71 U,he⟩:fixed G71 AK71)
  refine ⟨V,?_⟩
  exact congrArg Subtype.val hV

#print axioms actual_H71_fixed_point_descent
end
end CrossCloseCM3
