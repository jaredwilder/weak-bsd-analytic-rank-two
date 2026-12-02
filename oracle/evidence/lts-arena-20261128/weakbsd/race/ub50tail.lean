

/-! /solve#6 step 8: THE HALVING LEMMA ON E5's POINTS (kernel direction of the 2-descent, B2):
if x = r1², x − 5 = r2², x + 5 = r3² then (r1², r1 r2 r3) is TWICE a rational point. -/
namespace E5R
open WeierstrassCurve WeierstrassCurve.Affine

theorem halve_core (r1 r2 r3 : ℚ) (h2 : r2 ^ 2 = r1 ^ 2 - 5) (h3 : r3 ^ 2 = r1 ^ 2 + 5)
    (hns : E.Nonsingular (r1 ^ 2) (r1 * r2 * r3)) :
    ∃ Q : E.Point, Q + Q = Point.some (r1 ^ 2) (r1 * r2 * r3) hns := by
  have h12 : r1 + r2 ≠ 0 := by
    intro h; have : r2 = -r1 := by linarith
    rw [this] at h2; nlinarith
  have h13 : r1 + r3 ≠ 0 := by
    intro h; have : r3 = -r1 := by linarith
    rw [this] at h3; nlinarith
  have h23 : r2 + r3 ≠ 0 := by
    intro h; have : r3 = -r2 := by linarith
    rw [this] at h3; nlinarith
  set xQ := r1 ^ 2 + r1 * r2 + r1 * r3 + r2 * r3 with hxQ
  set yQ := (r1 + r2) * (r1 + r3) * (r2 + r3) with hyQdef
  have hyQ : yQ ≠ 0 := mul_ne_zero (mul_ne_zero h12 h13) h23
  -- Q on the curve: yQ² = xQ³ − 25 xQ
  have hcurve : yQ ^ 2 = xQ ^ 3 - 25 * xQ := by
    simp only [hxQ, hyQdef]
    linear_combination (xQ * (xQ + 5)) * h2 + (xQ * (xQ - 5) + xQ * (r2 ^ 2 - (r1 ^ 2 - 5))) * h3
  have heq : E.Equation xQ yQ := by
    rw [Affine.equation_iff]; simp only [E]; linear_combination hcurve
  have hQ : E.Nonsingular xQ yQ := (E.equation_iff_nonsingular).1 heq
  -- the tangent slope at Q is r1 + r2 + r3
  have hslope : (3 * xQ ^ 2 - 25) = 2 * yQ * (r1 + r2 + r3) := by
    simp only [hxQ, hyQdef]
    linear_combination (-2 * xQ - 5) * h2 + (-2 * xQ + 5 - (r2 ^ 2 - (r1 ^ 2 - 5))) * h3
  have hny : yQ ≠ E.negY xQ yQ := by
    simp only [E, Affine.negY]; intro h; apply hyQ; linarith
  refine ⟨Point.some xQ yQ hQ, ?_⟩
  rw [Point.add_self_of_Y_ne hny]
  have hl : E.slope xQ xQ yQ yQ = r1 + r2 + r3 := by
    rw [Affine.slope_of_Y_ne rfl hny]
    simp only [E, Affine.negY]
    rw [div_eq_iff (by intro h; apply hyQ; linarith)]
    linear_combination hslope
  congr 1
  · rw [Affine.addX, hl]; simp only [E, hxQ]
    first | linear_combination h2 + h3 | linear_combination -h2 - h3
  · rw [Affine.addY, Affine.negAddY, Affine.addX, hl]; simp only [E, Affine.negY, hxQ, hyQdef]
    first | linear_combination (-(r1 + r2 + r3)) * h2 + (-(r1 + r2 + r3)) * h3 | linear_combination (r1 + r2 + r3) * h2 + (r1 + r2 + r3) * h3

/-- B2 kernel direction: x, x−5, x+5 squares ⇒ P ∈ 2E. -/
theorem halve (x y : ℚ) (h : E.Nonsingular x y) (r1 r2 r3 : ℚ)
    (hr1 : r1 ^ 2 = x) (hr2 : r2 ^ 2 = x - 5) (hr3 : r3 ^ 2 = x + 5) :
    ∃ Q : E.Point, Q + Q = Point.some x y h := by
  have he := eqn h
  have hy2 : y ^ 2 = (r1 * r2 * r3) ^ 2 := by rw [he]; rw [mul_pow, mul_pow, hr1, hr2, hr3]; ring
  have hsq : y = r1 * r2 * r3 ∨ y = -(r1 * r2 * r3) := sq_eq_sq_iff_eq_or_eq_neg.1 hy2
  subst hr1
  rcases hsq with hy | hy
  · subst hy
    exact halve_core r1 r2 r3 (by rw [hr2]) (by rw [hr3]) h
  · have hy' : y = (-r1) * r2 * r3 := by rw [hy]; ring
    subst hy'
    have := halve_core (-r1) r2 r3 (by rw [hr2]; ring) (by rw [hr3]; ring) (by simpa using h)
    simpa using this

end E5R

#print axioms E5R.halve
