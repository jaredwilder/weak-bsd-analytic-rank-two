import TrueEllipticApproxParallelogram
/-! True x(2P) projective duplication, and exactly how the native
j1728 Weierstrass addition/subtraction polynomial treats the
P=Q diagonal. No generic assumed Neron height. -/
namespace FullBSDDiagonal
open WeierstrassCurve WeierstrassCurve.Affine CrossCloseOdd FullBSDHeight
noncomputable section
set_option maxHeartbeats 1500000
variable {K:Type} [Field K] [CharZero K] [DecidableEq K]

theorem true_double_projective_coord (b x y:K)
  (hy:y≠0) (he:y^2=x^3-b*x) :
  4*y^2*((3*x^2-b)/(2*y))^2-8*x*y^2=(x^2+b)^2 := by
  field_simp
  linear_combination -32*x*he

theorem true_double_root_denominator (b x y:K)
  (he:y^2=x^3-b*x) :
  4*x*(x^2-b)=4*y^2 := by
  linear_combination -4*he

theorem true_double_projective_num_ne_zero (b x:K) (hb:b≠0)
  (he:x^3-b*x=0) : (x^2+b)^2≠0 := by
  have ht:x*(x^2-b)=0 := by linear_combination he
  have hnon:x^2+b≠0 := by
    intro h
    rcases mul_eq_zero.mp ht with hx|hx
    · rw [hx] at h
      simp [hb] at h
    · have hxb:x^2=b := sub_eq_zero.mp hx
      rw [hxb] at h
      have hm:(2:K)*b=0 := by linear_combination h
      exact hb ((mul_eq_zero.mp hm).resolve_left (by norm_num))
  exact pow_ne_zero 2 hnon

#print axioms true_double_projective_coord
#print axioms true_double_root_denominator
#print axioms true_double_projective_num_ne_zero
end
end FullBSDDiagonal
