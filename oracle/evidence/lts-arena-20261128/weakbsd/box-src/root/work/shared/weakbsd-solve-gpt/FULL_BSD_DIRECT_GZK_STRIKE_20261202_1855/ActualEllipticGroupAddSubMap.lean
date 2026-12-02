import ShortAddSubMapEvaluation
/-! True group-theoretic identity missing from Mathlib:
  addSubMap(W)(sym2x(P,Q)) = (x_P-x_Q)^2 • sym2x(P+Q,P−Q)
for real actual nonsingular elliptic points P,Q with distinct x;
not a formal/assumed addition law. This connects the ACTUAL height
polynomial to the genuine elliptic group addition and subtraction. -/
namespace FullBSDHeight
open WeierstrassCurve WeierstrassCurve.Affine CrossCloseOdd
noncomputable section
set_option maxHeartbeats 1500000
variable {K:Type} [Field K] [CharZero K] [DecidableEq K]

theorem actual_short_group_addsubmap_of_x_ne
    (b x1 y1 x2 y2:K)
    (h1:(curve b).toAffine.Nonsingular x1 y1)
    (h2:(curve b).toAffine.Nonsingular x2 y2)
    (hx:x1≠x2) :
  let P:(curve b).toAffine.Point := Point.some x1 y1 h1
  let Q:(curve b).toAffine.Point := Point.some x2 y2 h2
  (fun i:Fin 3 => ((curve b).addSubMap i).eval (P.sym2x Q)) =
   (fun i:Fin 3 => (x1-x2)^2*((P+Q).sym2x (P-Q)) i) := by
  dsimp only
  obtain ⟨yp,hyp,hplus⟩:=actual_short_point_add_plus b x1 y1 x2 y2 h1 h2 hx
  obtain ⟨ym,hym,hminus⟩:=actual_short_point_sub_minus b x1 y1 x2 y2 h1 h2 hx
  have he1 : y1^2=x1^3-b*x1 := (equation_f b x1 y1).mp h1.1
  have he2 : y2^2=x2^3-b*x2 := (equation_f b x2 y2).mp h2.1
  have hpSum:=actual_elliptic_sum_identity b x1 x2 y1 y2 he1 he2 hx
  have hpProd:=actual_elliptic_product_identity b x1 x2 y1 y2 he1 he2 hx
  calc
   (fun i:Fin 3 => ((curve b).addSubMap i).eval
      ((Point.some x1 y1 h1).sym2x (Point.some x2 y2 h2))) =
      ![(x1*x2+b)^2,2*(x1+x2)*(x1*x2-b),(x1-x2)^2] := by
        simpa only [Point.sym2x_some_some] using actual_short_addSubMap_eval b x1 x2
   _ = (fun i:Fin 3 => (x1-x2)^2 *
      (![(plusx x1 x2 y1 y2)*(minusx x1 x2 y1 y2),
         (plusx x1 x2 y1 y2)+(minusx x1 x2 y1 y2), (1:K)] i)) := by
        funext i
        fin_cases i
        · simpa using hpProd.symm
        · simpa using hpSum.symm
        · simp
   _ = (fun i:Fin 3 => (x1-x2)^2*
     (((Point.some x1 y1 h1)+(Point.some x2 y2 h2)).sym2x
       ((Point.some x1 y1 h1)-(Point.some x2 y2 h2))) i) := by
        rw [hplus,hminus,Point.sym2x_some_some]

#print axioms actual_short_group_addsubmap_of_x_ne
end
end FullBSDHeight
