

/- /solve#6 step 10 (/thinkbigger) shot at GAP B2, the converse kernel direction: 2E ⊆ ker δ.
Doubling any E5 point with y ≠ 0 lands on x3 with x3, x3 - 5, x3 + 5 ALL rational squares. -/
namespace E5R
open WeierstrassCurve WeierstrassCurve.Affine

theorem double_squares (x y : ℚ) (h : E.Nonsingular x y) (hy : y ≠ 0) :
    ∃ x3 y3 : ℚ, ∃ h3 : E.Nonsingular x3 y3,
      Point.some x y h + Point.some x y h = Point.some x3 y3 h3 ∧
      x3 = ((x ^ 2 + 25) / (2 * y)) ^ 2 ∧
      x3 - 5 = ((x ^ 2 - 10 * x - 25) / (2 * y)) ^ 2 ∧
      x3 + 5 = ((x ^ 2 + 10 * x - 25) / (2 * y)) ^ 2 := by
  have he := eqn h
  have hny : y ≠ E.negY x y := by
    simp only [E, Affine.negY]; intro h'; apply hy; linarith
  refine ⟨_, _, _, Point.add_self_of_Y_ne hny, ?_⟩
  have hl : E.slope x x y y = (3 * x ^ 2 - 25) / (2 * y) := by
    rw [Affine.slope_of_Y_ne rfl hny]
    simp only [E, Affine.negY]
    congr 1 <;> ring
  have hX : E.addX x x (E.slope x x y y) = ((3 * x ^ 2 - 25) / (2 * y)) ^ 2 - 2 * x := by
    rw [Affine.addX, hl]; simp [E]; ring
  rw [hX]
  have h2y : (2 * y) ≠ 0 := mul_ne_zero two_ne_zero hy
  have gen : ∀ a b c : ℚ, a ^ 2 - 8 * x * y ^ 2 + 4 * c * y ^ 2 = b ^ 2 →
      (a / (2 * y)) ^ 2 - 2 * x + c = (b / (2 * y)) ^ 2 := by
    intro a b c hab
    rw [div_pow, div_pow, eq_div_iff (pow_ne_zero 2 h2y)]
    rw [add_mul, sub_mul, div_mul_cancel₀ _ (pow_ne_zero 2 h2y)]
    linear_combination hab
  refine ⟨?_, ?_, ?_⟩
  · have := gen (3 * x ^ 2 - 25) (x ^ 2 + 25) 0 (by linear_combination (-8 * x) * he)
    simpa using this
  · have := gen (3 * x ^ 2 - 25) (x ^ 2 - 10 * x - 25) (-5)
      (by linear_combination (-(8 * x + 20)) * he)
    linear_combination this
  · have := gen (3 * x ^ 2 - 25) (x ^ 2 + 10 * x - 25) 5
      (by linear_combination (-(8 * x - 20)) * he)
    linear_combination this

end E5R

#print axioms E5R.double_squares
