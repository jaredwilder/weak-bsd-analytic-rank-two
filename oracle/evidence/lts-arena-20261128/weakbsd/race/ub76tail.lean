

/- /solve#6 step 21 (/winner) push: δ_add with the 2-torsion point T0 = (0,0) as a summand
(P generic, y ≠ 0): P + T0 = (-25/x, ·) and δ(P + T0) = δP + δT0. -/
namespace E5D
open WeierstrassCurve WeierstrassCurve.Affine

theorem δ_add_origin (x y : ℚ) (h : E5R.E.Nonsingular x y) (h0 : E5R.E.Nonsingular 0 0)
    (hy : y ≠ 0) (a0 : x ≠ 0) (a5 : x ≠ 5) :
    δfun (.some x y h + .some 0 0 h0) = δfun (.some x y h) + δfun (.some 0 0 h0) := by
  have he := E5R.eqn h
  have am5 : x ≠ -5 := by
    intro hx; apply hy; rw [hx] at he; nlinarith [sq_nonneg y]
  have hxy : ¬(x = 0 ∧ y = E5R.E.negY 0 0) := fun h' => a0 h'.1
  rw [Point.add_some hxy, δfun_some, δfun_some, δfun_some]
  have hl : E5R.E.slope x 0 y 0 = (y - 0) / (x - 0) := Affine.slope_of_X_ne a0
  have hX : E5R.E.addX x 0 (E5R.E.slope x 0 y 0) = -25 / x := by
    rw [Affine.addX, hl]; simp [E5R.E]; field_simp; linear_combination he
  rw [hX]
  have c0 : (-25 / x : ℚ) ≠ 0 := div_ne_zero (by norm_num) a0
  have c5 : (-25 / x : ℚ) ≠ 5 := by
    intro hc; apply am5; field_simp at hc; linarith
  have c5' : (-25 / x : ℚ) - 5 ≠ 0 := sub_ne_zero.2 c5
  rw [if_neg c0, if_neg c5, if_neg a0, if_neg a5, if_pos rfl, if_neg (by norm_num : (0 : ℚ) ≠ 5),
    Prod.mk_add_mk]
  refine Prod.ext (sq_chord x (-25) _ 25 a0 (by norm_num) c0 ?_) ?_
  · show x * (-25) * (-25 / x) = 25 ^ 2
    field_simp
  · show sq (-25 / x - 5) = sq (x - 5) + sq (0 - 5)
    rw [show (0 : ℚ) - 5 = -5 by norm_num]
    refine sq_chord (x - 5) (-5) _ (5 * y / x) (sub_ne_zero.2 a5) (by norm_num) c5' ?_
    field_simp
    linear_combination (-5) * he

end E5D

#print axioms E5D.δ_add_origin
