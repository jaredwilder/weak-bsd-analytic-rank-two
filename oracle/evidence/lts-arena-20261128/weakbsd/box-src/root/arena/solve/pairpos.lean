import Mathlib

/-- The pairing step behind D_pos (each negative term beaten by a larger positive neighbour), any sequences:
    if 0 ≤ 2 v n < u n for every n and both series converge, then Σ' (u n - 2 v n) > 0. Every theta-difference
    sign fact of the factored weak-BSD template for the y^2 = x^3 - n^2 x family reduces to this. -/
theorem tsum_pair_pos (u v : ℕ → ℝ) (hv : ∀ n, 0 ≤ v n) (huv : ∀ n, 2 * v n < u n)
    (hu : Summable u) (hvs : Summable v) :
    0 < ∑' n, (u n - 2 * v n) := by
  have hs : Summable (fun n => u n - 2 * v n) := hu.sub (hvs.mul_left 2)
  have hpos : ∀ n, 0 < u n - 2 * v n := fun n => by linarith [huv n]
  exact hs.tsum_pos (fun n => (hpos n).le) 0 (hpos 0)

/-- Strict three-term convexity, any decreasing-exponential rate: e^{-a} - 2e^{-(a+d)} + e^{-(a+2d)} > 0 for d ≠ 0 -
    the mod-6 block e(6m+1) - 2e(6m+3) + e(6m+5) of D_pos at every shift. -/
theorem three_term_pos (a d : ℝ) (hd : d ≠ 0) :
    0 < Real.exp (-a) - 2 * Real.exp (-(a + d)) + Real.exp (-(a + 2 * d)) := by
  have h1 : Real.exp (-a) - 2 * Real.exp (-(a + d)) + Real.exp (-(a + 2 * d))
      = Real.exp (-a) * (1 - Real.exp (-d)) ^ 2 := by
    have e1 : Real.exp (-(a + d)) = Real.exp (-a) * Real.exp (-d) := by rw [← Real.exp_add]; ring_nf
    have e2 : Real.exp (-(a + 2 * d)) = Real.exp (-a) * Real.exp (-d) ^ 2 := by
      rw [sq, ← Real.exp_add, ← Real.exp_add]; ring_nf
    rw [e1, e2]; ring
  rw [h1]
  apply mul_pos (Real.exp_pos _)
  have hne : 1 - Real.exp (-d) ≠ 0 := by
    intro h
    have : Real.exp (-d) = 1 := by linarith
    rw [Real.exp_eq_one_iff] at this
    exact hd (by linarith)
  exact lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hne))

#print axioms tsum_pair_pos
#print axioms three_term_pos
