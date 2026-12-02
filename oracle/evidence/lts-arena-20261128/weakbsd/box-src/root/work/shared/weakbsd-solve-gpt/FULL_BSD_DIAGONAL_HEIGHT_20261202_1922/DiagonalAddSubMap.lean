import DiagonalDoubleGroupLaw
/-! Native Mathlib elliptic group 2P and Stoll's homogeneous
addSubMap on the equal-x diagonal P=Q; genuine nonzero proportionality
including the 2-torsion subcase y=0. -/
namespace FullBSDDiagonal
open WeierstrassCurve WeierstrassCurve.Affine CrossCloseOdd FullBSDHeight
noncomputable section
set_option maxHeartbeats 1500000
variable {K:Type} [Field K] [CharZero K] [DecidableEq K]

theorem true_diag_addSubMap_eval (b x y:K)
  (h:(curve b).toAffine.Nonsingular x y) :
  (fun i:Fin 3=> ((curve b).addSubMap i).eval
    ((Point.some x y h).sym2x (Point.some x y h))) =
    ![(x^2+b)^2,4*x*(x^2-b),0] := by
  have hh:=actual_short_addSubMap_eval b x x
  simp only [Point.sym2x_some_some]
  calc
    (fun i:Fin 3 => ((curve b).addSubMap i).eval ![x*x,x+x,1]) =
       ![(x*x+b)^2,2*(x+x)*(x*x-b),(x-x)^2] := hh
    _ = ![(x^2+b)^2,4*x*(x^2-b),0] := by
      ext i; fin_cases i <;> simp <;> ring

theorem true_diag_same_point_scalar
  (b x y:K) (hb:b≠0) (h:(curve b).toAffine.Nonsingular x y) :
  let P:(curve b).toAffine.Point := Point.some x y h
  ∃ c:K,c≠0 ∧
    (fun i:Fin 3=>((curve b).addSubMap i).eval (P.sym2x P)) =
      (fun i:Fin 3=>c*((P+P).sym2x (P-P)) i) := by
  dsimp only
  let P:(curve b).toAffine.Point := Point.some x y h
  have hEval:=true_diag_addSubMap_eval b x y h
  have hE:y^2=x^3-b*x := (equation_f b x y).mp h.1
  by_cases hy:y=0
  · have hneg:y=(curve b).toAffine.negY x y := by
      simp [curve,Affine.negY,hy]
    have hDouble:P+P=0 := Point.add_self_of_Y_eq hneg
    have hD:4*x*(x^2-b)=0 := by
      rw [true_double_root_denominator b x y hE,hy]
      ring
    have hzero:x^3-b*x=0 := by simpa [hy] using hE.symm
    have hC : (x^2+b)^2≠0 := true_double_projective_num_ne_zero b x hb hzero
    refine ⟨(x^2+b)^2,hC,?_⟩
    rw [hEval]
    have hR:(P+P).sym2x (P-P) = ![(1:K),0,0] := by
      rw [hDouble,sub_self]
      exact Point.sym2x_zero_zero
    rw [hR]
    funext i; fin_cases i <;> simp [hD]
  · obtain ⟨z,w,hz,hDouble,hZ⟩:=true_short_double_point_x_coordinates b x y h hy
    have hC : 4*y^2≠0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hy)
    have hD : 4*x*(x^2-b)=4*y^2 := true_double_root_denominator b x y hE
    refine ⟨4*y^2,hC,?_⟩
    rw [hEval]
    have hR:(P+P).sym2x (P-P)=![z,(1:K),0] := by
      rw [hDouble,sub_self]
      exact Point.sym2x_some_zero hz
    rw [hR]
    funext i; fin_cases i <;> simp [hZ,hD]

#print axioms true_diag_addSubMap_eval
#print axioms true_diag_same_point_scalar
end
end FullBSDDiagonal
