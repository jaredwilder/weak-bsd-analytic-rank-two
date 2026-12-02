import ActualH71CanonicalClassCompat
import ActualInertPrimeEigenClosed
import KummerTwoIndependentFromRank3
/-! Unconditional existence of TWO genuinely independent canonical
rational 3-division Kummer cocycle classes on actual H71. This removes
the last hypothesized independence condition on canonical rational
points in the order-six inert rational Frobenius prime theorem. -/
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

theorem actual_E2605_rational_mod3_card_ge27 :
    27 ≤ Nat.card (CrossCloseMorning.mod3 RP71) := by
  have hh:=CrossCloseMorning.K71_rational_card_lower
  change 27 ≤ Nat.card
      (CrossCloseMorning.mod3 (CrossCloseMorning.A CrossCloseMorning.E0)) at hh
  rw [actual_rational_curve_equals_old] at hh
  exact hh

theorem actual_E2605_two_independent_canonical_H71_classes :
    ∃ (P R:RP71) (Q W:AQ71)
      (hQ:3 • Q=actualRationalPoint P)
      (hW:3 • W=actualRationalPoint R),
        (H1π (Rep.ofDistribMulAction (ZMod 3) H71 VQ71)).hom
           (trueCanonical P Q hQ) ∉
          Submodule.span (ZMod 3)
             ({(H1π (Rep.ofDistribMulAction (ZMod 3) H71 VQ71)).hom
                 (trueCanonical R W hW)}:Set _) ∧
        (H1π (Rep.ofDistribMulAction (ZMod 3) H71 VQ71)).hom
          (trueCanonical R W hW)≠0 := by
  obtain ⟨x,y,hx,hy⟩ :=
    MorningKummerClose.independent_pair_of_card_four
      (CrossCloseMorning.mod3 RP71)
      (H1 (Rep.ofDistribMulAction (ZMod 3) H71 VQ71))
      actualH71Kummer actualH71Kummer_injective
      (by have hc:=actual_E2605_rational_mod3_card_ge27; omega)
  obtain ⟨R,rfl⟩:=QuotientAddGroup.mk_surjective x
  obtain ⟨P,rfl⟩:=QuotientAddGroup.mk_surjective y
  obtain ⟨Q,hQ⟩:=actualRationalPoint_has_third P
  obtain ⟨W,hW⟩:=actualRationalPoint_has_third R
  refine ⟨P,R,Q,W,hQ,hW,?_,?_⟩
  · rw [←actualH71Kummer_eq_trueCanonical P Q hQ,
        ←actualH71Kummer_eq_trueCanonical R W hW]
    exact hy
  · rw [←actualH71Kummer_eq_trueCanonical R W hW]
    exact hx

#print axioms actual_E2605_rational_mod3_card_ge27
#print axioms actual_E2605_two_independent_canonical_H71_classes
end
end CrossCloseCM3
