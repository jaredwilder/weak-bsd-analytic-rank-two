import ActualAddSubGroupLaw
/-! Exact evaluation of Stoll's genuine homogeneous degree-two
Weierstrass addition/subtraction map on the symmetric coordinates
of two ACTUAL j1728 elliptic points. Not an approximation. -/
namespace FullBSDHeight
open WeierstrassCurve WeierstrassCurve.Affine CrossCloseOdd MvPolynomial
noncomputable section
set_option maxHeartbeats 1500000
variable {K:Type} [Field K] [CharZero K] [DecidableEq K]

theorem actual_short_addSubMap_eval (b x1 x2:K) :
  (fun i:Fin 3 => ((curve b).addSubMap i).eval ![x1*x2,x1+x2,1]) =
   ![(x1*x2+b)^2,2*(x1+x2)*(x1*x2-b),(x1-x2)^2] := by
  funext i
  fin_cases i <;>
    simp [WeierstrassCurve.addSubMap,curve,WeierstrassCurve.b₂,
      WeierstrassCurve.b₄,WeierstrassCurve.b₆,WeierstrassCurve.b₈] <;> ring

#print axioms actual_short_addSubMap_eval
end
end FullBSDHeight
