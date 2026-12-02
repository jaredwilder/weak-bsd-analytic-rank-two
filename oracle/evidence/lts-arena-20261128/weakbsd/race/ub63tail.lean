

/- /solve#6 step 15 (/jspace) shot at GAP B2.1b: δ on the EQUAL-x case - doubling and inverse pairs. -/
namespace E5D
open WeierstrassCurve WeierstrassCurve.Affine

theorem five_not_square (r : ℚ) : r ^ 2 ≠ 5 := by
  intro h
  have : IsSquare (5 : ℚ) := ⟨r, by rw [← h]; ring⟩
  revert this
  first
  | (rw [Rat.isSquare_iff]; decide)
  | (rw [Rat.isSquare_iff]; norm_num)
  | (intro hs
     have hirr := Nat.prime_five.irrational_sqrt
     obtain ⟨q, hq⟩ := hs
     apply hirr
     refine ⟨|q|, ?_⟩
     rw [Rat.cast_abs, ← Real.sqrt_sq_eq_abs]
     congr 1
     have : ((5 : ℚ) : ℝ) = ((q * q : ℚ) : ℝ) := by rw [hq]
     push_cast at this ⊢; rw [this]; ring)
  | sorry

theorem δ_self (x y : ℚ) (h : E5R.E.Nonsingular x y) (hx0 : x ≠ 0) (hx5 : x ≠ 5) :
    δfun (.some x y h) + δfun (.some x y h) = 0 := by
  simp only [δfun, if_neg hx0, if_neg hx5, Prod.mk_add_mk]
  exact Prod.ext (sq_self_add x hx0) (sq_self_add _ (sub_ne_zero.2 hx5))

/-- doubling: δ(2P) = 0 = δP + δP (generic x). -/
theorem δ_double (x y : ℚ) (h : E5R.E.Nonsingular x y) (hy : y ≠ 0) (hx0 : x ≠ 0) (hx5 : x ≠ 5) :
    δfun (.some x y h + .some x y h) = δfun (.some x y h) + δfun (.some x y h) := by
  rw [δ_self x y h hx0 hx5]
  obtain ⟨x3, y3, h3, hsum, e0, e5, -⟩ := E5R.double_squares x y h hy
  rw [hsum]
  have h2y : 2 * y ≠ 0 := mul_ne_zero two_ne_zero hy
  have n0 : x3 ≠ 0 := by
    rw [e0]; apply pow_ne_zero; apply div_ne_zero _ h2y; nlinarith [sq_nonneg x]
  have n5 : x3 ≠ 5 := by
    intro h5; rw [e0] at h5; exact five_not_square _ h5
  have n5' : x3 - 5 ≠ 0 := sub_ne_zero.2 n5
  simp only [δfun, if_neg n0, if_neg n5]
  have z0 : (x ^ 2 + 25) / (2 * y) ≠ 0 := div_ne_zero (by nlinarith [sq_nonneg x]) h2y
  have z5 : (x ^ 2 - 10 * x - 25) / (2 * y) ≠ 0 := by
    intro hz; rw [hz] at e5; simp at e5; exact n5' e5
  rw [e5, e0, sq_pow_two _ z0, sq_pow_two _ z5]; rfl

/-- inverse pair: δ(P + (-P)) = δ 0 = 0 = δP + δ(-P) (generic x). -/
theorem δ_neg_pair (x y : ℚ) (h : E5R.E.Nonsingular x y) (hx0 : x ≠ 0) (hx5 : x ≠ 5) :
    δfun (.some x y h + -(.some x y h)) = δfun (.some x y h) + δfun (-(.some x y h)) := by
  rw [add_neg_cancel, show δfun 0 = 0 from rfl, Point.neg_some]
  simp only [δfun, if_neg hx0, if_neg hx5, Prod.mk_add_mk]
  exact (Prod.ext (sq_self_add x hx0) (sq_self_add _ (sub_ne_zero.2 hx5))).symm

end E5D

#print axioms E5D.δ_double
#print axioms E5D.δ_neg_pair

#print axioms E5D.five_not_square
