import ThreeTorsion
/-! Genuine reverse direction of the j=1728 E[3] division polynomial:
prove any nonzero affine point satisfying 3(x²−n²)²=4n⁴ is 3-torsion
using the ACTUAL elliptic group addition law. -/
namespace CrossCloseCM3
open WeierstrassCurve WeierstrassCurve.Affine CrossCloseThree
noncomputable section
set_option maxHeartbeats 1500000
variable {K:Type} [Field K] [CharZero K] [DecidableEq K]
variable (n:K) (x y:K) (h:(E n).Nonsingular x y)
variable (hn:n≠0) (hy:y≠0)
variable (hp:3*(x^2-n^2)^2=4*n^4)

private theorem eq_of_elliptic (h:(E n).Nonsingular x y) : y^2=x^3-n^2*x := by
  simpa [E,Affine.equation_iff,sub_eq_add_neg] using h.1

private theorem correct_tangent_slope (h:(E n).Nonsingular x y) (hy:y≠0) (hp:3*(x^2-n^2)^2=4*n^4) :
    ((3*x^2-n^2)/(2*y))^2 = 3*x := by
  have he:=eq_of_elliptic n x y h
  field_simp [hy]
  linear_combination -hp-12*x*he

private theorem no_vertical_tangent (hy:y≠0) : y ≠ (E n).negY x y := by
  intro he
  have hh: y= -y := by simpa [E,Affine.negY] using he
  have hz: y=0 := by
    have h2:(2:K)*y=0 := by linear_combination hh
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  exact hy hz

theorem three_torsion_from_exact_division_poly
    (hy:y≠0) (hp:3*(x^2-n^2)^2=4*n^4) :
    3 • (Point.some x y h : (E n).Point) = 0 := by
  have hy' := no_vertical_tangent n x y hy
  have hs := correct_tangent_slope n x y h hy hp
  have hslp : (E n).slope x x y y=(3*x^2-n^2)/(2*y) := by
    rw [Affine.slope_of_Y_ne rfl hy']
    simp only [E,Affine.negY]
    congr 1 <;> ring
  have h2 : (Point.some x y h : (E n).Point) +
      (Point.some x y h : (E n).Point) = -Point.some x y h := by
    rw [Point.add_some (fun hh => hy' hh.2),Point.neg_some,Point.some.injEq]
    constructor
    · change (E n).addX x x ((E n).slope x x y y) = x
      rw [hslp]
      dsimp [Affine.addX,E]
      simp only [zero_mul,add_zero,sub_zero]
      change ((3*x^2-n^2)/(2*y))^2-x-x=x
      rw [hs]
      ring
    · change (E n).addY x x y ((E n).slope x x y y) = (E n).negY x y
      rw [hslp]
      dsimp [Affine.addY,Affine.negAddY,Affine.addX,Affine.negY,E]
      simp only [zero_mul,add_zero,sub_zero]
      change -(((3*x^2-n^2)/(2*y))*
         (((3*x^2-n^2)/(2*y))^2-x-x-x)+y)=-y
      rw [hs]
      ring
  rw [three_nsmul,h2,add_neg_cancel]

#print axioms three_torsion_from_exact_division_poly
end
end CrossCloseCM3
