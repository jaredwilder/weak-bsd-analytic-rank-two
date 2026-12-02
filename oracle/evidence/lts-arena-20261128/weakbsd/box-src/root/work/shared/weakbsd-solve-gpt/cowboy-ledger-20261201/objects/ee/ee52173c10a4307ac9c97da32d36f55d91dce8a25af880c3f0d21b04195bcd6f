import Mathlib
/-! /solve#6 step 10 GENERAL shot at GAP B2 (re-aimed: every congruent-number curve y² = x³ − n²x over
every field): the kernel-converse of the 2-descent - doubling lands x, x − n, x + n on SQUARES. -/

theorem congruent_double_squares {F : Type*} [Field F] (n x y : F) (hy : y ≠ 0) (h2 : (2 : F) ≠ 0)
    (he : y ^ 2 = x ^ 3 - n ^ 2 * x) :
    let l := (3 * x ^ 2 - n ^ 2) / (2 * y)
    l ^ 2 - 2 * x = ((x ^ 2 + n ^ 2) / (2 * y)) ^ 2 ∧
    l ^ 2 - 2 * x - n = ((x ^ 2 - 2 * n * x - n ^ 2) / (2 * y)) ^ 2 ∧
    l ^ 2 - 2 * x + n = ((x ^ 2 + 2 * n * x - n ^ 2) / (2 * y)) ^ 2 := by
  intro l
  have h2y : (2 * y) ≠ 0 := mul_ne_zero h2 hy
  have gen : ∀ b c : F, (3 * x ^ 2 - n ^ 2) ^ 2 - 8 * x * y ^ 2 + 4 * c * y ^ 2 = b ^ 2 →
      l ^ 2 - 2 * x + c = (b / (2 * y)) ^ 2 := by
    intro b c hab
    simp only [l]
    rw [div_pow, div_pow, eq_div_iff (pow_ne_zero 2 h2y)]
    rw [add_mul, sub_mul, div_mul_cancel₀ _ (pow_ne_zero 2 h2y)]
    linear_combination hab
  refine ⟨?_, ?_, ?_⟩
  · have := gen (x ^ 2 + n ^ 2) 0 (by linear_combination (-8 * x) * he)
    simpa using this
  · have := gen (x ^ 2 - 2 * n * x - n ^ 2) (-n) (by linear_combination (-(8 * x + 4 * n)) * he)
    linear_combination this
  · have := gen (x ^ 2 + 2 * n * x - n ^ 2) n (by linear_combination (-(8 * x - 4 * n)) * he)
    linear_combination this

#print axioms congruent_double_squares
