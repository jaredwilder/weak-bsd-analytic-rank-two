
/- /solve#3 step 4 (/thinkbigger): THE TRIANGLE FAMILY - rank ≥ 1 for free. Triangle (t²-1, 2t, t²+1) has area
n(t) = t(t²-1); E_{n(t)} carries the explicit point x = ((t²+1)/2)², y = (t²+1)(t²+2t-1)(t²-2t-1)/8. -/
def nT (t : ℤ) : ℤ := t * (t ^ 2 - 1)

theorem triangle_point_on_curve (t : ℤ) :
    let x : ℚ := (((t : ℚ) ^ 2 + 1) / 2) ^ 2
    let y : ℚ := ((t : ℚ) ^ 2 + 1) * ((t : ℚ) ^ 2 + 2 * t - 1) * ((t : ℚ) ^ 2 - 2 * t - 1) / 8
    y ^ 2 = x ^ 3 + ((-(nT t ^ 2) : ℤ) : ℚ) * x := by
  intro x y
  simp only [x, y, nT]
  push_cast
  ring

/-- The point is NOT 2-torsion (y ≠ 0) for every t ≥ 2: so it lies outside E[2] = {O, (0,0), (±n,0)}. -/
theorem triangle_point_y_ne_zero (t : ℤ) (ht : 2 ≤ t) :
    ((t : ℚ) ^ 2 + 1) * ((t : ℚ) ^ 2 + 2 * t - 1) * ((t : ℚ) ^ 2 - 2 * t - 1) / 8 ≠ 0 := by
  have h1 : (0 : ℚ) < (t : ℚ) ^ 2 + 1 := by positivity
  have ht' : (2 : ℚ) ≤ t := by exact_mod_cast ht
  have h2 : (0 : ℚ) < (t : ℚ) ^ 2 + 2 * t - 1 := by nlinarith
  have h3 : (t : ℚ) ^ 2 - 2 * t - 1 ≠ 0 := by
    intro h
    -- t² - 2t - 1 = 0 has roots 1 ± √2, irrational
    have hq : ((t : ℚ) - 1) ^ 2 = 2 := by linarith
    have hz : ((t - 1) ^ 2 : ℤ) = 2 := by exact_mod_cast hq
    rcases (show t - 1 = 1 ∨ 2 ≤ t - 1 by omega) with h1' | h1'
    · rw [h1'] at hz; norm_num at hz
    · nlinarith
  have : ((t : ℚ) ^ 2 + 1) * ((t : ℚ) ^ 2 + 2 * t - 1) * ((t : ℚ) ^ 2 - 2 * t - 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero h1.ne' h2.ne') h3
  exact div_ne_zero this (by norm_num)

/-- GAP (rank ≥ 1 for the triangle family): the point has infinite order. Torsion of E_n is E[2] (Nagell–Lutz /
   reduction mod good primes); the point is off E[2] by triangle_point_y_ne_zero. -/
theorem triangle_rank_ge_one (t : ℤ) (ht : 2 ≤ t) :
    1 ≤ Module.finrank ℤ (EnQ (nT t)).toAffine.Point := by
  have hon := triangle_point_on_curve t
  have hy := triangle_point_y_ne_zero t ht
  sorry

#print axioms triangle_point_on_curve
#print axioms triangle_point_y_ne_zero
