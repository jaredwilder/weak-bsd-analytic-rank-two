import Mathlib

/-! /solve step 5 (/jspace): THE LOWER-BOUND WALL FOR AN INFINITE FAMILY, WITHOUT HEEGNER POINTS.
Pick n from rational right triangles: for all rationals u, v, n = uv(u²-v²) carries the explicit point
P(u,v) = ((u²+v²)²/4, (u²+v²)((u²-v²)² - 4u²v²)/8) on y² = x³ - n²x. P is not a 2-torsion point (y ≠ 0)
unless (u²-v²)² = 4u²v², which has no rational solution with uv ≠ 0 (it would make √2 rational). -/

theorem triangle_point_on_curve (u v : ℚ) :
    let n := u * v * (u ^ 2 - v ^ 2)
    let x := (u ^ 2 + v ^ 2) ^ 2 / 4
    let y := (u ^ 2 + v ^ 2) * ((u ^ 2 - v ^ 2) ^ 2 - 4 * u ^ 2 * v ^ 2) / 8
    y ^ 2 = x ^ 3 - n ^ 2 * x := by
  intro n x y
  simp only [n, x, y]
  ring

/-- the triangle point is never a 2-torsion point when uv ≠ 0. -/
theorem triangle_point_y_ne_zero (u v : ℚ) (hu : u ≠ 0) (hv : v ≠ 0) :
    (u ^ 2 + v ^ 2) * ((u ^ 2 - v ^ 2) ^ 2 - 4 * u ^ 2 * v ^ 2) / 8 ≠ 0 := by
  have hs : u ^ 2 + v ^ 2 ≠ 0 := by positivity
  intro h
  have h2 : (u ^ 2 - v ^ 2) ^ 2 - 4 * u ^ 2 * v ^ 2 = 0 := by
    rcases mul_eq_zero.mp (div_eq_zero_iff.mp h |>.resolve_right (by norm_num)) with h | h
    · exact absurd h hs
    · exact h
  -- (u² - v²)² = (2uv)², so (u² - v²)/(uv) = ±2, i.e. t - 1/t = ±2 with t = u/v: t² ∓ 2t - 1 = 0,
  -- discriminant 8, so t = ±1 ± √2 is irrational.
  set t := u / v with ht
  have hv2 : v ^ 2 ≠ 0 := pow_ne_zero 2 hv
  have hq : (t ^ 2 - 1) ^ 2 = 4 * t ^ 2 := by
    have : ((u ^ 2 - v ^ 2) ^ 2 - 4 * u ^ 2 * v ^ 2) / (v ^ 2) ^ 2 = 0 := by rw [h2]; simp
    rw [ht]; field_simp; field_simp at this; linarith
  have hsq : (t ^ 2 - 1 - 2 * t) * (t ^ 2 - 1 + 2 * t) = 0 := by ring_nf; ring_nf at hq; linarith
  have hirr : Irrational (Real.sqrt 2) := irrational_sqrt_two
  rcases mul_eq_zero.mp hsq with h | h
  · -- (t - 1)² = 2
    have : ((t - 1 : ℚ) : ℝ) ^ 2 = 2 := by exact_mod_cast (by linarith : (t - 1) ^ 2 = 2)
    have habs : Real.sqrt 2 = |((t - 1 : ℚ) : ℝ)| := by
      rw [← this, Real.sqrt_sq_eq_abs]
    exact hirr ⟨|t - 1|, by rw [habs]; push_cast; rfl⟩
  · have : ((t + 1 : ℚ) : ℝ) ^ 2 = 2 := by exact_mod_cast (by linarith : (t + 1) ^ 2 = 2)
    have habs : Real.sqrt 2 = |((t + 1 : ℚ) : ℝ)| := by
      rw [← this, Real.sqrt_sq_eq_abs]
    exact hirr ⟨|t + 1|, by rw [habs]; push_cast; rfl⟩
