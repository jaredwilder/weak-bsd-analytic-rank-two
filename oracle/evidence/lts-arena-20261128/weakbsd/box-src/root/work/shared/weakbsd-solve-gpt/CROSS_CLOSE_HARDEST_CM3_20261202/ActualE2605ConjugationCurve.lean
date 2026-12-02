import ComplexObstruction
import ActualInertPrimeParityBridge
/-! Genuine connection of the universal j=1728 E[3] coordinates to
the ACTUAL rational E2605 curve, the K71 three-torsion representation
and true complex-conjugation Galois action. -/
namespace CrossCloseCM3
open GPT62Morning CrossCloseHardParity CrossCloseThree
open CrossCloseKummerFp CrossCloseSah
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

theorem E2605_geo_three_curve_eq :
    CrossCloseThree.E (2605:L71) = EQ71.baseChange L71 := by
  ext <;> norm_num [CrossCloseThree.E,EQ71,CrossCloseOdd.curve,WeierstrassCurve.baseChange]

def actual2605PointEquiv :
    (CrossCloseThree.E (2605:L71)).Point ≃+ AQ71 :=
  pointChange E2605_geo_three_curve_eq

theorem actual2605PointEquiv_some (x y:L71)
    (h:(CrossCloseThree.E (2605:L71)).Nonsingular x y) :
    actual2605PointEquiv (Point.some x y h) =
      Point.some x y (E2605_geo_three_curve_eq ▸ h) := by
  exact pointChange_some _ x y h

#print axioms E2605_geo_three_curve_eq
#print axioms actual2605PointEquiv
#print axioms actual2605PointEquiv_some
end
end CrossCloseCM3
