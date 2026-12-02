import ActualH71KummerInjection
/-! Genuine equality of ACTUAL canonical rational 3-division Kummer
cocycle class with the certified injective rational E2605(Q)/3 -> H^1(H71).
No assumed cohomology class identification or assumed class independence. -/
namespace CrossCloseCM3
open GPT62Morning CrossCloseHardParity CrossCloseElliptic
open CrossCloseKummerFp CrossCloseSah groupCohomology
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
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

theorem actualH71Kummer_eq_trueCanonical (P:RP71) (Q:AQ71)
    (hQ:3 • Q=actualRationalPoint P) :
    actualH71Kummer (QuotientAddGroup.mk P) =
      (H1π (Rep.ofDistribMulAction (ZMod 3) H71 VQ71)).hom
        (trueCanonical P Q hQ) := by
  change fixedClass H71 AQ71 3 actual_H71_fixed_three_division
      (actualRationalFixedH P) =
    klass 3 Q (actual_rational_lift_fixed P Q hQ)
  unfold fixedClass
  apply (klass_eq_iff 3
    (chooseLift H71 AQ71 3 actual_H71_fixed_three_division
       (actualRationalFixedH P)) Q _ _).mpr
  refine ⟨0,by simp,?_⟩
  rw [chooseLift_spec,hQ]
  change 3 • (0:AQ71) = actualRationalPoint P - actualRationalPoint P
  simp

#print axioms actualH71Kummer_eq_trueCanonical
end
end CrossCloseCM3
