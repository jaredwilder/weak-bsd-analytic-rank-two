import ZeroGroupAddSubMap
/-! Full true group-theoretic Stoll addSubMap identity for ALL nonsingular
short Weierstrass curve points P,Q (including zero, Q=±P,
2-torsion). No missing diagonal or exceptional cases. Actual native
elliptic group and true homogeneous projective scalar, not a surrogate. -/
namespace FullBSDDiagonal
open WeierstrassCurve WeierstrassCurve.Affine CrossCloseOdd FullBSDHeight
noncomputable section
set_option maxHeartbeats 1500000
variable {K:Type} [Field K] [CharZero K] [DecidableEq K]

theorem true_short_all_points_addsubmap_scalar
 (b:K) (hb:b≠0) (P Q:(curve b).toAffine.Point) :
  ∃ c:K,c≠0 ∧
   (fun i:Fin 3=> ((curve b).addSubMap i).eval (P.sym2x Q)) =
   (fun i:Fin 3=> c*((P+Q).sym2x (P-Q)) i) := by
  cases P with
  | zero =>
      refine ⟨1,by norm_num,?_⟩
      change (fun i:Fin 3=> ((curve b).addSubMap i).eval
        ((0:(curve b).toAffine.Point).sym2x Q)) =
        (fun i:Fin 3=>(1:K)*(((0:(curve b).toAffine.Point)+Q).sym2x
          ((0:(curve b).toAffine.Point)-Q)) i)
      simpa only [one_mul] using true_short_point_zero_left_map b Q
  | some x1 y1 h1 =>
      cases Q with
      | zero =>
          refine ⟨1,by norm_num,?_⟩
          change (fun i:Fin 3=> ((curve b).addSubMap i).eval
            ((Point.some x1 y1 h1).sym2x (0:(curve b).toAffine.Point))) =
            (fun i:Fin 3=>(1:K)*(((Point.some x1 y1 h1)+(0:(curve b).toAffine.Point)).sym2x
                ((Point.some x1 y1 h1)-(0:(curve b).toAffine.Point))) i)
          simpa only [one_mul] using
            true_short_point_zero_right_map b (Point.some x1 y1 h1)
      | some x2 y2 h2 =>
          by_cases hx:x1≠x2
          · refine ⟨(x1-x2)^2,pow_ne_zero 2 (sub_ne_zero.mpr hx),?_⟩
            exact actual_short_group_addsubmap_of_x_ne b x1 y1 x2 y2 h1 h2 hx
          · have hxeq:x1=x2 := not_ne_iff.mp hx
            have hor : (Point.some x1 y1 h1 :(curve b).toAffine.Point) =
                Point.some x2 y2 h2 ∨
                (Point.some x1 y1 h1 :(curve b).toAffine.Point) =
                   -Point.some x2 y2 h2 :=
              (Point.X_eq_iff).mp hxeq
            rcases hor with heq|heq
            · obtain ⟨c,hc,hm⟩ := true_diag_same_point_scalar b x1 y1 hb h1
              refine ⟨c,hc,?_⟩
              rw [←heq]
              exact hm
            · obtain ⟨c,hc,hm⟩ := true_diag_negative_point_scalar b x1 y1 hb h1
              refine ⟨c,hc,?_⟩
              have hQ : (Point.some x2 y2 h2 :(curve b).toAffine.Point) =
                  -Point.some x1 y1 h1 := by
                calc
                  Point.some x2 y2 h2 = -(-Point.some x2 y2 h2) := (neg_neg _).symm
                  _ = -Point.some x1 y1 h1 := congrArg Neg.neg heq.symm
              rw [hQ]
              exact hm

#print axioms true_short_all_points_addsubmap_scalar
end
end FullBSDDiagonal
