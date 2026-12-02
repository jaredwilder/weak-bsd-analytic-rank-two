import ShortDoubleCoordinates
/-! True group-theoretic doubling of the actual j1728 elliptic point:
Genuine Mathlib Weierstrass addition, exact projective x2 formula
and nonzero denominator when y≠0. -/
namespace FullBSDDiagonal
open WeierstrassCurve WeierstrassCurve.Affine CrossCloseOdd FullBSDHeight
noncomputable section
set_option maxHeartbeats 1500000
variable {K:Type} [Field K] [CharZero K] [DecidableEq K]

theorem true_short_double_point_x_coordinates
  (b x y:K) (h:(curve b).toAffine.Nonsingular x y) (hy:y≠0) :
  ∃ (z w:K) (hz:(curve b).toAffine.Nonsingular z w),
    Point.some x y h + Point.some x y h = Point.some z w hz ∧
    (4*y^2)*z=(x^2+b)^2 := by
  let E := (curve b).toAffine
  have hy' : y ≠ E.negY x y := by
    intro hneg
    have hh:y=-y := by simpa [E,curve,Affine.negY] using hneg
    have h2:(2:K)*y=0 := by linear_combination hh
    exact hy ((mul_eq_zero.mp h2).resolve_left (by norm_num))
  let m:K:=(3*x^2-b)/(2*y)
  have hslp : E.slope x x y y=m := by
    rw [Affine.slope_of_Y_ne rfl hy']
    simp [E,curve,Affine.negY,m]
    ring_nf
  have haddX : E.addX x x (E.slope x x y y)=m^2-2*x := by
    rw [hslp]
    simp [E,curve,Affine.addX]
    ring
  let z:K:=E.addX x x (E.slope x x y y)
  let w:K:=E.addY x x y (E.slope x x y y)
  have hz : E.Nonsingular z w :=
    Affine.nonsingular_add h h (fun xy => hy' xy.2)
  have hdouble : Point.some x y h+Point.some x y h=Point.some z w hz := by
    rw [Point.add_self_of_Y_ne hy']
  have he : y^2=x^3-b*x := (equation_f b x y).mp h.1
  have hcoord : (4*y^2)*z=(x^2+b)^2 := by
    change (4*y^2)*E.addX x x (E.slope x x y y) = (x^2+b)^2
    rw [haddX]
    have hp := true_double_projective_coord b x y hy he
    linear_combination hp
  exact ⟨z,w,hz,hdouble,hcoord⟩

#print axioms true_short_double_point_x_coordinates
end
end FullBSDDiagonal
