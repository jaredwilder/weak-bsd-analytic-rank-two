import TriplingGroup
import E2605Descent
/-! Remove geometric divisibility at the odd prime 3 from actual E2605
Kummer and descent; the seed and arithmetic descent conditions remain. -/
namespace CrossCloseOdd
open WeierstrassCurve WeierstrassCurve.Affine CrossCloseE2605 CrossCloseKummerFp CrossCloseElliptic CrossCloseDescent
noncomputable section
local instance (priority := 2000) : Algebra ℚ K := AlgebraicClosure.instAlgebra ℚ
local instance : DecidableEq K := Classical.decEq _
local instance : IsGalois ℚ K := IsAlgClosure.isGalois _ _
theorem actual_geo_tripling (P : Geo) : ∃ Q : Geo, 3 • Q=P := by
  have he : E.baseChange K = (curve (6786025:K)).toAffine := by
    ext <;> norm_num [E,FearlessSquarefreeAnalytic.W,FearlessSquarefreeCoeff.EnQ,
      WeierstrassCurve.baseChange,curve]
  revert P
  change ∀ P : (E.baseChange K).Point, ∃ Q : (E.baseChange K).Point, 3 • Q=P
  rw [he]
  exact congruent_triple_surjective _ (by norm_num)
theorem actual_fixed_tripling (P : fixed G Geo) : ∃ Q : Geo, 3 • Q=P.val :=
  actual_geo_tripling P.val

theorem actual_kummer3_injective :
    Function.Injective (rationalKummer E 3 actual_fixed_tripling) :=
  rationalKummer_injective E 3 actual_fixed_tripling

theorem actual_descent_at_three (U P : Type) [AddCommGroup U] [Module (ZMod 3) U]
    (hsystem : FearlessExplicitClose.H 1 ≠ 0 →
      ∃ D : DescentData (ZMod 3) (H G Geo 3) U P,
        ∀ x, rationalKummer E 3 actual_fixed_tripling x ∈ D.S) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E := by
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact weakBSD_of_actual_descent 3 U P actual_fixed_tripling hsystem

#print axioms actual_geo_tripling
#print axioms actual_kummer3_injective
#print axioms actual_descent_at_three
end
end CrossCloseOdd
