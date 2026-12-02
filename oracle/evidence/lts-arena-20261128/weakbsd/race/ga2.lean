import Mathlib
/-! GAP A, piece 2: χ₅(m²+n²) is SELF-DUAL under the finite Fourier transform on (ℤ/5)²:
Σ_{j,l<5} χ₅(j²+l²)·cos(2π(uj+vl)/5) = 5·χ₅(u²+v²). This is the Poisson/Gauss-sum heart of the
twisted functional equation of E5 = 32a ⊗ χ₅. -/

open Real

def χ5z (n : ℤ) : ℝ :=
  if n % 5 = 0 then 0 else if n % 5 = 1 ∨ n % 5 = 4 then 1 else -1

noncomputable def C5 (r : ℤ) : ℝ :=
  if r = 0 then 1 else if r = 1 ∨ r = 4 then (√5 - 1) / 4 else -(1 + √5) / 4

theorem cos_two_pi_div_five : cos (2 * π / 5) = (√5 - 1) / 4 := by
  have h := Real.cos_pi_div_five
  have : cos (2 * π / 5) = 2 * cos (π / 5) ^ 2 - 1 := by
    rw [show 2 * π / 5 = 2 * (π / 5) by ring, cos_two_mul]
  rw [this, h]
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith [h5]

theorem cos_four_pi_div_five : cos (4 * π / 5) = -(1 + √5) / 4 := by
  rw [show 4 * π / 5 = π - π / 5 by ring, cos_pi_sub, Real.cos_pi_div_five]; ring

theorem cos5 (m : ℤ) : cos (2 * π * m / 5) = C5 (m % 5) := by
  have hn : m = 5 * (m / 5) + m % 5 := by omega
  set q := m / 5
  set r := m % 5 with hr
  have hr0 : 0 ≤ r := Int.emod_nonneg m (by norm_num)
  have hr5 : r < 5 := Int.emod_lt_of_pos m (by norm_num)
  have e : cos (2 * π * m / 5) = cos (2 * π * r / 5) := by
    rw [hn]; push_cast
    rw [show 2 * π * (5 * (q : ℝ) + r) / 5 = 2 * π * r / 5 + (q : ℤ) * (2 * π) by push_cast; ring]
    exact cos_add_int_mul_two_pi _ q
  rw [e]
  unfold C5
  interval_cases r
  · simp
  · norm_num; exact cos_two_pi_div_five
  · norm_num; rw [show 2 * π * 2 / 5 = 4 * π / 5 by ring]; rw [cos_four_pi_div_five]; ring
  · norm_num
    rw [show 2 * π * 3 / 5 = 2 * π - 4 * π / 5 by ring, cos_two_pi_sub]; rw [cos_four_pi_div_five]; ring
  · norm_num
    rw [show 2 * π * 4 / 5 = 2 * π - 2 * π / 5 by ring, cos_two_pi_sub]; exact cos_two_pi_div_five

set_option maxHeartbeats 8000000 in
theorem chi5_selfdual (u v : Fin 5) :
    ∑ j ∈ Finset.range 5, ∑ l ∈ Finset.range 5,
      χ5z ((j : ℤ) ^ 2 + (l : ℤ) ^ 2) * cos (2 * π * (((u : ℕ) : ℤ) * j + ((v : ℕ) : ℤ) * l : ℤ) / 5)
      = 5 * χ5z (((u : ℕ) : ℤ) ^ 2 + ((v : ℕ) : ℤ) ^ 2) := by
  simp only [cos5]
  fin_cases u <;> fin_cases v <;>
    simp [Finset.sum_range_succ, χ5z, C5] <;> norm_num <;> ring

#print axioms chi5_selfdual
