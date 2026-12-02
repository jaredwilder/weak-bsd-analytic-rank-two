import ActualQuadraticSplitting
/-! Lift each anti-invariant mod-three class to an EXACT anti-invariant
point of E over K31, not just an anti-invariant class. The lift uses
2(P−σP) and therefore depends on the characteristic-three quotient.
-/
namespace BSDQuadraticFixed
open WeierstrassCurve WeierstrassCurve.Affine GPT6ActualAuxProduct
set_option maxHeartbeats 10000000
local instance : Fact (∀ r:ℚ,r^2 ≠ (-31:ℚ)+0*r) := ⟨fun r h => by nlinarith [sq_nonneg r]⟩
noncomputable section
local instance : DecidableEq K31 := Classical.decEq _
variable (E:Affine ℚ)

/-- Genuine geometric anti-invariant point representing each class in
minus eigenspace; no 3-divisibility or arithmetic-point existence is
assumed. -/
theorem sigmaQuot_anti_class_has_anti_point (x:BQ E)
    (hx:sigmaQuot E x= -x) :
    ∃ P:B31 E,conjPoint31 E P= -P ∧ (QuotientAddGroup.mk P:BQ E)=x := by
  obtain ⟨Q,hQ⟩:=QuotientAddGroup.mk_surjective x
  let P:B31 E := 2 • (Q-conjPoint31 E Q)
  refine ⟨P,?_,?_⟩
  · dsimp [P]
    rw [map_nsmul,map_sub,conjPoint31_involutive,
      show conjPoint31 E Q-Q=-(Q-conjPoint31 E Q) by abel, neg_nsmul]
  · have hq : (QuotientAddGroup.mk Q:BQ E)=x := hQ
    have hs : (QuotientAddGroup.mk (conjPoint31 E Q):BQ E)= -x := by
      rw [←sigmaQuot_mk, hq,hx]
    change (QuotientAddGroup.mk (2 • (Q-conjPoint31 E Q)):BQ E)=x
    change 2 • ((QuotientAddGroup.mk (Q-conjPoint31 E Q)):BQ E)=x
    rw [QuotientAddGroup.mk_sub,hq,hs,sub_neg_eq_add,←two_nsmul,←mul_nsmul]
    exact quotient_four_eq_one E x

/-- The anti-invariant subgroup of E(K31)/3 is exactly the image of
actual anti-invariant field points: a point-level Galois descent. -/
theorem anti_subgroup_pointwise_surjective (x:BMinus E) :
    ∃ P:B31 E,conjPoint31 E P= -P ∧ (QuotientAddGroup.mk P:BQ E)=x.val :=
  sigmaQuot_anti_class_has_anti_point E x.val x.property

#print axioms sigmaQuot_anti_class_has_anti_point
#print axioms anti_subgroup_pointwise_surjective
end
end BSDQuadraticFixed
