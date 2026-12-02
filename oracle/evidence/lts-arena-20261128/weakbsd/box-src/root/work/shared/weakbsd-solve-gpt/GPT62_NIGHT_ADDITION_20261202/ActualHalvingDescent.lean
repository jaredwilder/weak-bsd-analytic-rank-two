import AlgebraicHalving
/-! Remove the geometric divisibility premise from the actual p=2 descent
interface. The Euler-system/local-data implication remains a premise. -/
namespace GPT62Night
open WeierstrassCurve WeierstrassCurve.Affine CrossCloseE2605 CrossCloseKummerFp CrossCloseElliptic CrossCloseDescent
noncomputable section
local instance (priority := 2000) : Algebra ℚ K := AlgebraicClosure.instAlgebra ℚ
local instance : DecidableEq K := Classical.decEq _
local instance : IsGalois ℚ K := IsAlgClosure.isGalois _ _
theorem actual_geo_halving (P:Geo) : ∃ Q:Geo, 2 • Q=P := by
  apply congruent_algclosed_halving (2605:K) (by norm_num) (E.baseChange K)
  ext <;> norm_num [E,FearlessSquarefreeAnalytic.W,FearlessSquarefreeCoeff.EnQ,
    WeierstrassCurve.baseChange]
theorem actual_fixed_halving (P:fixed G Geo) : ∃ Q:Geo, 2 • Q=P.val :=
  actual_geo_halving P.val
theorem actual_descent_at_two (U P:Type) [AddCommGroup U] [Module (ZMod 2) U]
    (hsystem : FearlessExplicitClose.H 1 ≠ 0 →
      ∃ D : DescentData (ZMod 2) (H G Geo 2) U P,
        ∀ x, rationalKummer E 2 actual_fixed_halving x ∈ D.S) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E := by
  exact weakBSD_of_actual_descent 2 U P actual_fixed_halving hsystem
#print axioms actual_geo_halving
#print axioms actual_fixed_halving
#print axioms actual_descent_at_two
end
end GPT62Night
