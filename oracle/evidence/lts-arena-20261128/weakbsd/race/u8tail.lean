
/-! /solve#2 step 14 (/thinkbigger): the FULL two-lattice kernel of y² = x³ - x is positive at every x > 0. -/

theorem oddKernel_quarter_pos_all {x : ℝ} (hx : 0 < x) : 0 < oddKernel ((1 / 4 : ℝ) : UnitAddCircle) x := by
  rcases le_or_gt 1 x with h | h
  · exact oddKernel_quarter_pos h
  · rw [oddKernel_functional_equation]
    have h1 : 1 < 1 / x := by rw [lt_div_iff₀ hx]; linarith
    exact mul_pos (by positivity) (sinKernel_quarter_pos (by linarith))

/-- the E32 kernel (lattices (0, 1/4) and (1/2, -1/4)) is strictly positive for every x > 0. -/
theorem E32_kernel_pos {x : ℝ} (hx : 0 < x) :
    0 < evenKernel ((0 : ℝ) : UnitAddCircle) x * oddKernel ((1 / 4 : ℝ) : UnitAddCircle) x
      + evenKernel ((1 / 2 : ℝ) : UnitAddCircle) x * oddKernel ((-(1 / 4) : ℝ) : UnitAddCircle) x := by
  rw [oddKernel_neg_quarter]
  have := mul_pos (oddKernel_quarter_pos_all hx) (even_diff_pos hx)
  linarith
