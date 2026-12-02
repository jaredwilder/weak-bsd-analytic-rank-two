import Mathlib
/-! GAP A, piece 1: the χ₅ twist as a finite cosine combination (the Gauss-sum expansion of the even quadratic
character mod 5). χ₅(n) = (2/√5)(cos(2πn/5) − cos(4πn/5)) for every integer n. This is what turns the twist
f ⊗ χ₅ of the E32 theta product into a finite combination of cosKernel pairs at shifts k/5. -/

open Real

def χ5z (n : ℤ) : ℝ :=
  if n % 5 = 0 then 0 else if n % 5 = 1 ∨ n % 5 = 4 then 1 else -1

theorem cos_two_pi_div_five : cos (2 * π / 5) = (√5 - 1) / 4 := by
  have h := Real.cos_pi_div_five
  have : cos (2 * π / 5) = 2 * cos (π / 5) ^ 2 - 1 := by
    rw [show 2 * π / 5 = 2 * (π / 5) by ring, cos_two_mul]
  rw [this, h]
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith [h5]

theorem cos_four_pi_div_five : cos (4 * π / 5) = -(1 + √5) / 4 := by
  rw [show 4 * π / 5 = π - π / 5 by ring, cos_pi_sub, Real.cos_pi_div_five]; ring


theorem chi5_cos (n : ℤ) :
    χ5z n * √5 = 2 * (cos (2 * π * n / 5) - cos (4 * π * n / 5)) := by
  have hn : n = 5 * (n / 5) + n % 5 := by omega
  set q := n / 5
  set r := n % 5 with hr
  have hr0 : 0 ≤ r := Int.emod_nonneg n (by norm_num)
  have hr5 : r < 5 := Int.emod_lt_of_pos n (by norm_num)
  have e2 : cos (2 * π * n / 5) = cos (2 * π * r / 5) := by
    rw [hn]; push_cast
    rw [show 2 * π * (5 * (q : ℝ) + r) / 5 = 2 * π * r / 5 + (q : ℤ) * (2 * π) by push_cast; ring]
    exact cos_add_int_mul_two_pi _ q
  have e4 : cos (4 * π * n / 5) = cos (4 * π * r / 5) := by
    rw [hn]; push_cast
    rw [show 4 * π * (5 * (q : ℝ) + r) / 5 = 4 * π * r / 5 + ((2 * q : ℤ) : ℝ) * (2 * π) by push_cast; ring]
    exact cos_add_int_mul_two_pi _ (2 * q)
  rw [e2, e4]
  unfold χ5z
  rw [← hr]
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  interval_cases r
  · simp
  · simp only [show ((1 : ℤ) : ℝ) = 1 by norm_num]; norm_num
    rw [show 2 * π / 5 = 2 * π / 5 by ring, cos_two_pi_div_five, cos_four_pi_div_five]; (ring_nf; try nlinarith [h5])
  · norm_num
    rw [show 2 * π * 2 / 5 = 4 * π / 5 by ring, show 4 * π * 2 / 5 = 2 * π - 2 * π / 5 by ring,
      cos_two_pi_sub, cos_two_pi_div_five, cos_four_pi_div_five]; (ring_nf; try nlinarith [h5])
  · norm_num
    rw [show 2 * π * 3 / 5 = 2 * π - 4 * π / 5 by ring, show 4 * π * 3 / 5 = 2 * π / 5 + 2 * π by ring,
      cos_two_pi_sub, cos_add_two_pi, cos_two_pi_div_five, cos_four_pi_div_five]; (ring_nf; try nlinarith [h5])
  · norm_num
    rw [show 2 * π * 4 / 5 = 2 * π - 2 * π / 5 by ring, show 4 * π * 4 / 5 = 4 * π - 4 * π / 5 by ring,
      cos_two_pi_sub, show 4 * π - 4 * π / 5 = -(4 * π / 5) + 2 * (2 * π) by ring]
    rw [show (2 : ℝ) * (2 * π) = ((2 : ℤ) : ℝ) * (2 * π) by norm_num, cos_add_int_mul_two_pi, cos_neg,
      cos_two_pi_div_five, cos_four_pi_div_five]; (ring_nf; try nlinarith [h5])

#print axioms chi5_cos
