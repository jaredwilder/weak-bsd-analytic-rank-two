import DiagonalAddSubMap
/-! True equal-x opposite sign case Q=-P for Weierstrass
addSubMap vs actual elliptic point +/−, including real 2-torsion. -/
namespace FullBSDDiagonal
open WeierstrassCurve WeierstrassCurve.Affine CrossCloseOdd FullBSDHeight
noncomputable section
set_option maxHeartbeats 1500000
variable {K:Type} [Field K] [CharZero K] [DecidableEq K]

theorem true_diag_negative_point_scalar
  (b x y:K) (hb:b≠0) (h:(curve b).toAffine.Nonsingular x y) :
  let P:(curve b).toAffine.Point := Point.some x y h
  ∃ c:K,c≠0 ∧
    (fun i:Fin 3=>((curve b).addSubMap i).eval (P.sym2x (-P))) =
      (fun i:Fin 3=>c*((P+(-P)).sym2x (P-(-P))) i) := by
  dsimp only
  let P:(curve b).toAffine.Point := Point.some x y h
  obtain ⟨c,hc,hd⟩:=true_diag_same_point_scalar b x y hb h
  refine ⟨c,hc,?_⟩
  have heq : P.sym2x (-P) = P.sym2x P := Point.sym2x_neg_right P P
  have hr : (P+(-P)).sym2x (P-(-P))=(P+P).sym2x (P-P) := by
    rw [add_neg_cancel,sub_neg_eq_add,sub_self,Point.sym2x_comm]
  rw [heq,hr]
  exact hd

#print axioms true_diag_negative_point_scalar
end
end FullBSDDiagonal
