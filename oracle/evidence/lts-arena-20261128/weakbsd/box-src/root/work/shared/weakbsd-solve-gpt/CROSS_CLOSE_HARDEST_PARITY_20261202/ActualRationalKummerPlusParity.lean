import KummerParity
import ActualK71PairContinuous
import K71RationalAction
import CM71Kummer
/-! Remove the assumed parity of canonical rational-point Kummer cocycles
for the actual E2605/Q, true rational Galois complex conjugation and
K71=Q(sqrt(-71)), by constructing true algebraic three-division lifts. -/
namespace CrossCloseHardParity
open GPT62Morning CrossCloseElliptic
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
local instance : DecidableEq ℚ := Classical.decEq _
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

abbrev RP71 := (EQ71.baseChange ℚ).Point
def actualRationalPoint (P:RP71) : AQ71 :=
  (rationalFixedHom (K:=L71) EQ71 P).val

theorem actualRationalPoint_fixed (P:RP71) (g:GQ71) :
    g • actualRationalPoint P=actualRationalPoint P :=
  (rationalFixedHom (K:=L71) EQ71 P).property g

theorem actualRationalPoint_has_third (P:RP71) :
    ∃ Q:AQ71,3 • Q=actualRationalPoint P := by
  obtain ⟨Q,hQ⟩ := CrossCloseMorning.geo71_divisible (pointEquiv71 (actualRationalPoint P))
  refine ⟨pointEquiv71.symm Q,?_⟩
  apply pointEquiv71.injective
  rw [map_nsmul,pointEquiv71.apply_symm_apply]
  exact hQ

theorem actual_rational_Kummer_plus_parity
    (P:RP71) (Q:AQ71) (hQ:3 • Q=actualRationalPoint P)
    (n:H71) (hn:n∈actionKernel H71 VQ71) :
    let hc : 3 • Q ∈ fixed H71 AQ71 := by
      intro g
      change g.val • (3 • Q)=3 • Q
      rw [hQ]
      exact actualRationalPoint_fixed P g.val
    evalFun (cocycle 3 Q hc) (conjElt H71 complexConj71 conj_normalizes_H71 n) =
      complexConj71 • evalFun (cocycle 3 Q hc) n := by
  intro hc
  apply plus_kummer_parity H71 complexConj71 conj_order_two
    conj_normalizes_H71 Q hc
  · rw [hQ]
    exact actualRationalPoint_fixed P complexConj71
  · exact hn

theorem actual_rational_Kummer_any_representative_plus_parity
    (P:RP71) (Q:AQ71) (hQ:3 • Q=actualRationalPoint P)
    (c:CH71)
    (he : (H1π (Rep.ofDistribMulAction (ZMod 3) H71 VQ71)).hom c =
      (H1π (Rep.ofDistribMulAction (ZMod 3) H71 VQ71)).hom
        (cocycle 3 Q (by
          intro g
          change g.val • (3 • Q)=3 • Q
          rw [hQ]
          exact actualRationalPoint_fixed P g.val))) :
    ∀ n:H71,n∈actionKernel H71 VQ71 →
      evalFun c (conjElt H71 complexConj71 conj_normalizes_H71 n) =
        complexConj71 • evalFun c n := by
  have hc : 3 • Q ∈ fixed H71 AQ71 := by
    intro g
    change g.val • (3 • Q)=3 • Q
    rw [hQ]
    exact actualRationalPoint_fixed P g.val
  intro n hn
  apply plus_parity_class H71 complexConj71 conj_order_two
    conj_normalizes_H71 Q hc
  · rw [hQ]
    exact actualRationalPoint_fixed P complexConj71
  · simpa only using he
  · exact hn

#print axioms actualRationalPoint_has_third
#print axioms actual_rational_Kummer_plus_parity
#print axioms actual_rational_Kummer_any_representative_plus_parity
end
end CrossCloseHardParity
