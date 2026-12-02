import DiagonalNegGroupMap
/-! Native j1728 Weierstrass addSubMap on the actual point at
infinity, no exceptions, necessary to close all pairwise P,Q. -/
namespace FullBSDDiagonal
open WeierstrassCurve WeierstrassCurve.Affine CrossCloseOdd FullBSDHeight
noncomputable section
set_option maxHeartbeats 1500000
variable {K:Type} [Field K] [CharZero K] [DecidableEq K]

theorem true_zero_one_short_map (b x:K) :
  (fun i:Fin 3=> ((curve b).addSubMap i).eval ![x,(1:K),0]) =
    ![x^2,2*x,(1:K)] := by
  funext i
  fin_cases i <;> simp [WeierstrassCurve.addSubMap,curve,
      WeierstrassCurve.b₂,WeierstrassCurve.b₄,
      WeierstrassCurve.b₆,WeierstrassCurve.b₈] <;> ring

theorem true_zero_zero_short_map (b:K) :
  (fun i:Fin 3=> ((curve b).addSubMap i).eval ![(1:K),0,0]) =
    ![(1:K),0,0] := by
  funext i
  fin_cases i <;> simp [WeierstrassCurve.addSubMap,curve,
      WeierstrassCurve.b₂,WeierstrassCurve.b₄,
      WeierstrassCurve.b₆,WeierstrassCurve.b₈]

theorem true_short_point_zero_left_map (b:K) (Q:(curve b).toAffine.Point) :
 (fun i:Fin 3=>((curve b).addSubMap i).eval ((0:(curve b).toAffine.Point).sym2x Q)) =
 (fun i:Fin 3=>(((0:(curve b).toAffine.Point)+Q).sym2x ((0:(curve b).toAffine.Point)-Q)) i) := by
  cases Q with
  | zero =>
      change (fun i:Fin 3=> ((curve b).addSubMap i).eval
         ((0:(curve b).toAffine.Point).sym2x (0:(curve b).toAffine.Point))) =
        (fun i:Fin 3=> ((0:(curve b).toAffine.Point).sym2x
          (0:(curve b).toAffine.Point)) i)
      simpa only [Point.sym2x_zero_zero] using true_zero_zero_short_map b
  | some x y h =>
      funext i
      simpa [Point.sym2x_zero_some,Point.sym2x_some_some,
          Point.sym2x_neg_right,pow_two,two_mul] using
        congrFun (true_zero_one_short_map b x) i

theorem true_short_point_zero_right_map (b:K) (P:(curve b).toAffine.Point) :
 (fun i:Fin 3=>((curve b).addSubMap i).eval (P.sym2x (0:(curve b).toAffine.Point))) =
 (fun i:Fin 3=>((P+(0:(curve b).toAffine.Point)).sym2x (P-(0:(curve b).toAffine.Point))) i) := by
  cases P with
  | zero =>
      funext i
      simpa [Point.sym2x,Point.xRep,Point.neg_zero] using congrFun (true_zero_zero_short_map b) i
  | some x y h =>
      funext i
      simpa [Point.sym2x_some_zero,Point.sym2x_some_some,pow_two,two_mul] using
        congrFun (true_zero_one_short_map b x) i

#print axioms true_zero_one_short_map
#print axioms true_zero_zero_short_map
#print axioms true_short_point_zero_left_map
#print axioms true_short_point_zero_right_map
end
end FullBSDDiagonal
