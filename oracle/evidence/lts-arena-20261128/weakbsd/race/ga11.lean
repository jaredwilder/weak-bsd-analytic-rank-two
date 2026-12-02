import Mathlib
/-! GAP A piece 11: the dual character sum S(r1,r2) = Σ_t c_t ζ^((p r1 + q r2) mod 20), evaluated for ALL 400
residue pairs (certificates mod Φ₂₀). -/
open Complex
noncomputable def ζ20 : ℂ := cexp (2 * Real.pi * I / 20)


theorem ζ20_pow (k : ℕ) : ζ20 ^ k = cexp (2 * Real.pi * I * k / 20) := by
  unfold ζ20; rw [← Complex.exp_nat_mul]; congr 1; ring

theorem ζ20_pow_ten : ζ20 ^ 10 = -1 := by
  rw [ζ20_pow]; push_cast
  rw [show 2 * (Real.pi : ℂ) * I * 10 / 20 = Real.pi * I by ring, Complex.exp_pi_mul_I]

theorem ζ20_five : ζ20 ^ 5 = I := by
  rw [ζ20_pow]; push_cast
  rw [show 2 * (Real.pi : ℂ) * I * 5 / 20 = (Real.pi / 2 : ℂ) * I by ring]
  rw [show ((Real.pi / 2 : ℂ)) = ((Real.pi / 2 : ℝ) : ℂ) by push_cast; ring, Complex.exp_mul_I]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

theorem ζ20_sq_add_one_ne : ζ20 ^ 2 + 1 ≠ 0 := by
  rw [ζ20_pow]; push_cast
  rw [show 2 * (Real.pi : ℂ) * I * 2 / 20 = ((Real.pi / 5 : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
  intro h
  have him := congrArg Complex.im h
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_im, mul_zero, mul_one, zero_add, add_zero, sub_zero, Complex.zero_im] at him
  have : 0 < Real.sin (Real.pi / 5) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  linarith

theorem ζ20_phi : ζ20 ^ 8 - ζ20 ^ 6 + ζ20 ^ 4 - ζ20 ^ 2 + 1 = 0 := by
  have h : (ζ20 ^ 2 + 1) * (ζ20 ^ 8 - ζ20 ^ 6 + ζ20 ^ 4 - ζ20 ^ 2 + 1) = 0 := by
    have : (ζ20 ^ 2 + 1) * (ζ20 ^ 8 - ζ20 ^ 6 + ζ20 ^ 4 - ζ20 ^ 2 + 1) = ζ20 ^ 10 + 1 := by ring
    rw [this, ζ20_pow_ten]; ring
  rcases mul_eq_zero.1 h with h1 | h1
  · exact absurd h1 ζ20_sq_add_one_ne
  · exact h1


def T : List (ℤ × ℕ × ℕ) := [(1, 0, 1), (0, 2, 19), (0, 0, 5), (-1, 2, 3), (1, 0, 9), (-1, 2, 7), (1, 0, 13), (0, 2, 11), (1, 0, 17), (1, 2, 15), (-1, 4, 1), (-1, 6, 19), (1, 4, 5), (0, 6, 3), (-1, 4, 9), (0, 6, 7), (0, 4, 13), (-1, 6, 11), (0, 4, 17), (1, 6, 15), (0, 8, 1), (1, 10, 19), (1, 8, 5), (1, 10, 3), (0, 8, 9), (1, 10, 7), (-1, 8, 13), (1, 10, 11), (-1, 8, 17), (0, 10, 15), (0, 12, 1), (-1, 14, 19), (1, 12, 5), (0, 14, 3), (0, 12, 9), (0, 14, 7), (-1, 12, 13), (-1, 14, 11), (-1, 12, 17), (1, 14, 15), (-1, 16, 1), (0, 18, 19), (1, 16, 5), (-1, 18, 3), (-1, 16, 9), (-1, 18, 7), (0, 16, 13), (0, 18, 11), (0, 16, 17), (1, 18, 15)]
noncomputable def S (r1 r2 : ℕ) : ℂ := (T.map (fun t => (t.1 : ℂ) * ζ20 ^ ((t.2.1 * r1 + t.2.2 * r2) % 20))).sum
def chi5i (n : ℤ) : ℤ := if n % 5 = 0 then 0 else if n % 5 = 1 ∨ n % 5 = 4 then 1 else -1
def chi4i (n : ℤ) : ℤ := if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0
noncomputable def R (r1 r2 : ℕ) : ℂ :=
  if r1 % 2 = 1 ∧ r2 % 2 = 1 then ((-10 * chi4i (r2 : ℤ) * chi5i (((r1 ^ 2 + r2 ^ 2) / 2 : ℕ) : ℤ) : ℤ) : ℂ) * ζ20 ^ 5
  else if r1 % 2 = 0 ∧ r2 % 2 = 0 then ((-10 * chi5i (((r1 ^ 2 + r2 ^ 2) / 2 : ℕ) : ℤ) * (-1) ^ (r2 / 2) : ℤ) : ℂ)
  else 0
set_option maxHeartbeats 0 in
theorem S_all (r1 r2 : ℕ) (h1 : r1 < 20) (h2 : r2 < 20) : S r1 r2 = R r1 r2 := by
  have hΦ := ζ20_phi
  interval_cases r1 <;> interval_cases r2
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-1) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (3) * ζ20 ^ 5 + (3) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-1) * ζ20 ^ 11) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((10) * ζ20 ^ 0 + (8) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-2) * ζ20 ^ 10) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-1) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (3) * ζ20 ^ 5 + (3) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-1) * ζ20 ^ 11) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 0 + (-2) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((10) * ζ20 ^ 0 + (8) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-2) * ζ20 ^ 10) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-1) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (3) * ζ20 ^ 5 + (3) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-1) * ζ20 ^ 11) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 0 + (-2) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-1) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (3) * ζ20 ^ 5 + (3) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-1) * ζ20 ^ 11) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-1) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (3) * ζ20 ^ 5 + (3) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-1) * ζ20 ^ 11) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 0 + (-2) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-1) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (3) * ζ20 ^ 5 + (3) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-1) * ζ20 ^ 11) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((10) * ζ20 ^ 0 + (8) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-2) * ζ20 ^ 10) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 0 + (-2) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-1) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (3) * ζ20 ^ 5 + (3) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-1) * ζ20 ^ 11) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((10) * ζ20 ^ 0 + (8) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-2) * ζ20 ^ 10) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-1) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (3) * ζ20 ^ 5 + (3) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-1) * ζ20 ^ 11) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((4) * ζ20 ^ 0 + (3) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-1) * ζ20 ^ 10) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (2) * ζ20 ^ 5 + (2) * ζ20 ^ 7 + (2) * ζ20 ^ 9) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-4) * ζ20 ^ 0 + (-3) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (1) * ζ20 ^ 10) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (-2) * ζ20 ^ 5 + (-2) * ζ20 ^ 7 + (-2) * ζ20 ^ 9) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-4) * ζ20 ^ 0 + (-3) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (1) * ζ20 ^ 10) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (2) * ζ20 ^ 5 + (2) * ζ20 ^ 7 + (2) * ζ20 ^ 9) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((4) * ζ20 ^ 0 + (3) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-1) * ζ20 ^ 10) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 3 + (-8) * ζ20 ^ 5 + (-8) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (2) * ζ20 ^ 11) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-4) * ζ20 ^ 0 + (-3) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (1) * ζ20 ^ 10) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 3 + (8) * ζ20 ^ 5 + (8) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-2) * ζ20 ^ 11) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-4) * ζ20 ^ 0 + (-3) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (1) * ζ20 ^ 10) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 3 + (-8) * ζ20 ^ 5 + (-8) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (2) * ζ20 ^ 11) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 0 + (-2) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-10) * ζ20 ^ 0 + (-8) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (2) * ζ20 ^ 10) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((1) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (-3) * ζ20 ^ 5 + (-3) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (1) * ζ20 ^ 11) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-1) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (3) * ζ20 ^ 5 + (3) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-1) * ζ20 ^ 11) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((1) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (-3) * ζ20 ^ 5 + (-3) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (1) * ζ20 ^ 11) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 0 + (2) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((10) * ζ20 ^ 0 + (8) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-2) * ζ20 ^ 10) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 0 + (2) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((1) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (-3) * ζ20 ^ 5 + (-3) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (1) * ζ20 ^ 11) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-1) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (3) * ζ20 ^ 5 + (3) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-1) * ζ20 ^ 11) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((1) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (-3) * ζ20 ^ 5 + (-3) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (1) * ζ20 ^ 11) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-10) * ζ20 ^ 0 + (-8) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (2) * ζ20 ^ 10) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((4) * ζ20 ^ 0 + (3) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-1) * ζ20 ^ 10) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-4) * ζ20 ^ 0 + (-3) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (1) * ζ20 ^ 10) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 3 + (-8) * ζ20 ^ 5 + (-8) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (2) * ζ20 ^ 11) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (-2) * ζ20 ^ 5 + (-2) * ζ20 ^ 7 + (-2) * ζ20 ^ 9) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 3 + (-8) * ζ20 ^ 5 + (-8) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (2) * ζ20 ^ 11) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-4) * ζ20 ^ 0 + (-3) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (1) * ζ20 ^ 10) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((4) * ζ20 ^ 0 + (3) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-1) * ζ20 ^ 10) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-4) * ζ20 ^ 0 + (-3) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (1) * ζ20 ^ 10) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (2) * ζ20 ^ 5 + (2) * ζ20 ^ 7 + (2) * ζ20 ^ 9) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 3 + (8) * ζ20 ^ 5 + (8) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-2) * ζ20 ^ 11) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (2) * ζ20 ^ 5 + (2) * ζ20 ^ 7 + (2) * ζ20 ^ 9) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-4) * ζ20 ^ 0 + (-3) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (1) * ζ20 ^ 10) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 0 + (-2) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((1) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (-3) * ζ20 ^ 5 + (-3) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (1) * ζ20 ^ 11) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 0 + (2) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-1) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (3) * ζ20 ^ 5 + (3) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-1) * ζ20 ^ 11) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-10) * ζ20 ^ 0 + (-8) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (2) * ζ20 ^ 10) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((1) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (-3) * ζ20 ^ 5 + (-3) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (1) * ζ20 ^ 11) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((10) * ζ20 ^ 0 + (8) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-2) * ζ20 ^ 10) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((1) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (-3) * ζ20 ^ 5 + (-3) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (1) * ζ20 ^ 11) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-10) * ζ20 ^ 0 + (-8) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (2) * ζ20 ^ 10) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-1) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (3) * ζ20 ^ 5 + (3) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-1) * ζ20 ^ 11) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 0 + (2) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((1) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (-3) * ζ20 ^ 5 + (-3) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (1) * ζ20 ^ 11) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (-2) * ζ20 ^ 5 + (-2) * ζ20 ^ 7 + (-2) * ζ20 ^ 9) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((4) * ζ20 ^ 0 + (3) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-1) * ζ20 ^ 10) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 3 + (8) * ζ20 ^ 5 + (8) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-2) * ζ20 ^ 11) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((4) * ζ20 ^ 0 + (3) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-1) * ζ20 ^ 10) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((4) * ζ20 ^ 0 + (3) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-1) * ζ20 ^ 10) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 3 + (8) * ζ20 ^ 5 + (8) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-2) * ζ20 ^ 11) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((4) * ζ20 ^ 0 + (3) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-1) * ζ20 ^ 10) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (-2) * ζ20 ^ 5 + (-2) * ζ20 ^ 7 + (-2) * ζ20 ^ 9) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 3 + (8) * ζ20 ^ 5 + (8) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-2) * ζ20 ^ 11) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((4) * ζ20 ^ 0 + (3) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-1) * ζ20 ^ 10) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (-2) * ζ20 ^ 5 + (-2) * ζ20 ^ 7 + (-2) * ζ20 ^ 9) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((4) * ζ20 ^ 0 + (3) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-1) * ζ20 ^ 10) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((4) * ζ20 ^ 0 + (3) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-1) * ζ20 ^ 10) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (-2) * ζ20 ^ 5 + (-2) * ζ20 ^ 7 + (-2) * ζ20 ^ 9) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((4) * ζ20 ^ 0 + (3) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-1) * ζ20 ^ 10) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 3 + (8) * ζ20 ^ 5 + (8) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-2) * ζ20 ^ 11) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 0 + (-2) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((1) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (-3) * ζ20 ^ 5 + (-3) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (1) * ζ20 ^ 11) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 0 + (2) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-1) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (3) * ζ20 ^ 5 + (3) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-1) * ζ20 ^ 11) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-10) * ζ20 ^ 0 + (-8) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (2) * ζ20 ^ 10) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((1) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (-3) * ζ20 ^ 5 + (-3) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (1) * ζ20 ^ 11) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((10) * ζ20 ^ 0 + (8) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-2) * ζ20 ^ 10) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((1) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (-3) * ζ20 ^ 5 + (-3) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (1) * ζ20 ^ 11) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-10) * ζ20 ^ 0 + (-8) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (2) * ζ20 ^ 10) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-1) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (3) * ζ20 ^ 5 + (3) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-1) * ζ20 ^ 11) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 0 + (2) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((1) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (-3) * ζ20 ^ 5 + (-3) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (1) * ζ20 ^ 11) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((4) * ζ20 ^ 0 + (3) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-1) * ζ20 ^ 10) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-4) * ζ20 ^ 0 + (-3) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (1) * ζ20 ^ 10) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 3 + (-8) * ζ20 ^ 5 + (-8) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (2) * ζ20 ^ 11) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (-2) * ζ20 ^ 5 + (-2) * ζ20 ^ 7 + (-2) * ζ20 ^ 9) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 3 + (-8) * ζ20 ^ 5 + (-8) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (2) * ζ20 ^ 11) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-4) * ζ20 ^ 0 + (-3) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (1) * ζ20 ^ 10) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((4) * ζ20 ^ 0 + (3) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-1) * ζ20 ^ 10) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-4) * ζ20 ^ 0 + (-3) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (1) * ζ20 ^ 10) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (2) * ζ20 ^ 5 + (2) * ζ20 ^ 7 + (2) * ζ20 ^ 9) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 3 + (8) * ζ20 ^ 5 + (8) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-2) * ζ20 ^ 11) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (2) * ζ20 ^ 5 + (2) * ζ20 ^ 7 + (2) * ζ20 ^ 9) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-4) * ζ20 ^ 0 + (-3) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (1) * ζ20 ^ 10) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 0 + (-2) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-10) * ζ20 ^ 0 + (-8) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (2) * ζ20 ^ 10) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((1) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (-3) * ζ20 ^ 5 + (-3) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (1) * ζ20 ^ 11) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-1) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (3) * ζ20 ^ 5 + (3) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-1) * ζ20 ^ 11) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((1) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (-3) * ζ20 ^ 5 + (-3) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (1) * ζ20 ^ 11) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 0 + (2) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((10) * ζ20 ^ 0 + (8) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-2) * ζ20 ^ 10) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 0 + (2) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((1) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (-3) * ζ20 ^ 5 + (-3) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (1) * ζ20 ^ 11) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-1) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (3) * ζ20 ^ 5 + (3) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-1) * ζ20 ^ 11) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((1) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (-3) * ζ20 ^ 5 + (-3) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (1) * ζ20 ^ 11) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-10) * ζ20 ^ 0 + (-8) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (2) * ζ20 ^ 10) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((4) * ζ20 ^ 0 + (3) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-1) * ζ20 ^ 10) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (2) * ζ20 ^ 5 + (2) * ζ20 ^ 7 + (2) * ζ20 ^ 9) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-4) * ζ20 ^ 0 + (-3) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (1) * ζ20 ^ 10) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (-2) * ζ20 ^ 5 + (-2) * ζ20 ^ 7 + (-2) * ζ20 ^ 9) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-4) * ζ20 ^ 0 + (-3) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (1) * ζ20 ^ 10) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (2) * ζ20 ^ 5 + (2) * ζ20 ^ 7 + (2) * ζ20 ^ 9) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((4) * ζ20 ^ 0 + (3) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-1) * ζ20 ^ 10) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 3 + (-8) * ζ20 ^ 5 + (-8) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (2) * ζ20 ^ 11) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-4) * ζ20 ^ 0 + (-3) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (1) * ζ20 ^ 10) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 3 + (8) * ζ20 ^ 5 + (8) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-2) * ζ20 ^ 11) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-4) * ζ20 ^ 0 + (-3) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (1) * ζ20 ^ 10) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 3 + (-8) * ζ20 ^ 5 + (-8) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (2) * ζ20 ^ 11) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-1) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (3) * ζ20 ^ 5 + (3) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-1) * ζ20 ^ 11) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((10) * ζ20 ^ 0 + (8) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-2) * ζ20 ^ 10) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-1) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (3) * ζ20 ^ 5 + (3) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-1) * ζ20 ^ 11) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 0 + (-2) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((10) * ζ20 ^ 0 + (8) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-2) * ζ20 ^ 10) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-1) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (3) * ζ20 ^ 5 + (3) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-1) * ζ20 ^ 11) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 0 + (-2) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-1) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (3) * ζ20 ^ 5 + (3) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-1) * ζ20 ^ 11) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-1) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (3) * ζ20 ^ 5 + (3) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-1) * ζ20 ^ 11) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 0 + (-2) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-1) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (3) * ζ20 ^ 5 + (3) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-1) * ζ20 ^ 11) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((10) * ζ20 ^ 0 + (8) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-2) * ζ20 ^ 10) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 0 + (-2) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-1) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (3) * ζ20 ^ 5 + (3) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-1) * ζ20 ^ 11) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((10) * ζ20 ^ 0 + (8) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-2) * ζ20 ^ 10) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-1) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (3) * ζ20 ^ 5 + (3) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-1) * ζ20 ^ 11) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((4) * ζ20 ^ 0 + (3) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-1) * ζ20 ^ 10) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (2) * ζ20 ^ 5 + (2) * ζ20 ^ 7 + (2) * ζ20 ^ 9) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-4) * ζ20 ^ 0 + (-3) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (1) * ζ20 ^ 10) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (-2) * ζ20 ^ 5 + (-2) * ζ20 ^ 7 + (-2) * ζ20 ^ 9) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-4) * ζ20 ^ 0 + (-3) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (1) * ζ20 ^ 10) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (2) * ζ20 ^ 5 + (2) * ζ20 ^ 7 + (2) * ζ20 ^ 9) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((4) * ζ20 ^ 0 + (3) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-1) * ζ20 ^ 10) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 3 + (-8) * ζ20 ^ 5 + (-8) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (2) * ζ20 ^ 11) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-4) * ζ20 ^ 0 + (-3) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (1) * ζ20 ^ 10) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 3 + (8) * ζ20 ^ 5 + (8) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-2) * ζ20 ^ 11) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-4) * ζ20 ^ 0 + (-3) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (1) * ζ20 ^ 10) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 3 + (-8) * ζ20 ^ 5 + (-8) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (2) * ζ20 ^ 11) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 0 + (-2) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-10) * ζ20 ^ 0 + (-8) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (2) * ζ20 ^ 10) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((1) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (-3) * ζ20 ^ 5 + (-3) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (1) * ζ20 ^ 11) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-1) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (3) * ζ20 ^ 5 + (3) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-1) * ζ20 ^ 11) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((1) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (-3) * ζ20 ^ 5 + (-3) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (1) * ζ20 ^ 11) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 0 + (2) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((10) * ζ20 ^ 0 + (8) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-2) * ζ20 ^ 10) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 0 + (2) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((1) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (-3) * ζ20 ^ 5 + (-3) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (1) * ζ20 ^ 11) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-1) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (3) * ζ20 ^ 5 + (3) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-1) * ζ20 ^ 11) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((1) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (-3) * ζ20 ^ 5 + (-3) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (1) * ζ20 ^ 11) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-10) * ζ20 ^ 0 + (-8) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (2) * ζ20 ^ 10) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((4) * ζ20 ^ 0 + (3) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-1) * ζ20 ^ 10) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-4) * ζ20 ^ 0 + (-3) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (1) * ζ20 ^ 10) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 3 + (-8) * ζ20 ^ 5 + (-8) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (2) * ζ20 ^ 11) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (-2) * ζ20 ^ 5 + (-2) * ζ20 ^ 7 + (-2) * ζ20 ^ 9) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 3 + (-8) * ζ20 ^ 5 + (-8) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (2) * ζ20 ^ 11) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-4) * ζ20 ^ 0 + (-3) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (1) * ζ20 ^ 10) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((4) * ζ20 ^ 0 + (3) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-1) * ζ20 ^ 10) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-4) * ζ20 ^ 0 + (-3) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (1) * ζ20 ^ 10) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (2) * ζ20 ^ 5 + (2) * ζ20 ^ 7 + (2) * ζ20 ^ 9) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 3 + (8) * ζ20 ^ 5 + (8) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-2) * ζ20 ^ 11) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (2) * ζ20 ^ 5 + (2) * ζ20 ^ 7 + (2) * ζ20 ^ 9) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-4) * ζ20 ^ 0 + (-3) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (1) * ζ20 ^ 10) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 0 + (-2) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((1) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (-3) * ζ20 ^ 5 + (-3) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (1) * ζ20 ^ 11) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 0 + (2) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-1) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (3) * ζ20 ^ 5 + (3) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-1) * ζ20 ^ 11) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-10) * ζ20 ^ 0 + (-8) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (2) * ζ20 ^ 10) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((1) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (-3) * ζ20 ^ 5 + (-3) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (1) * ζ20 ^ 11) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((10) * ζ20 ^ 0 + (8) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-2) * ζ20 ^ 10) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((1) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (-3) * ζ20 ^ 5 + (-3) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (1) * ζ20 ^ 11) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-10) * ζ20 ^ 0 + (-8) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (2) * ζ20 ^ 10) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-1) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (3) * ζ20 ^ 5 + (3) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-1) * ζ20 ^ 11) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 0 + (2) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((1) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (-3) * ζ20 ^ 5 + (-3) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (1) * ζ20 ^ 11) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (-2) * ζ20 ^ 5 + (-2) * ζ20 ^ 7 + (-2) * ζ20 ^ 9) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((4) * ζ20 ^ 0 + (3) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-1) * ζ20 ^ 10) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 3 + (8) * ζ20 ^ 5 + (8) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-2) * ζ20 ^ 11) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((4) * ζ20 ^ 0 + (3) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-1) * ζ20 ^ 10) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((4) * ζ20 ^ 0 + (3) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-1) * ζ20 ^ 10) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 3 + (8) * ζ20 ^ 5 + (8) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-2) * ζ20 ^ 11) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((4) * ζ20 ^ 0 + (3) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-1) * ζ20 ^ 10) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (-2) * ζ20 ^ 5 + (-2) * ζ20 ^ 7 + (-2) * ζ20 ^ 9) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 3 + (8) * ζ20 ^ 5 + (8) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-2) * ζ20 ^ 11) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((4) * ζ20 ^ 0 + (3) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-1) * ζ20 ^ 10) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (-2) * ζ20 ^ 5 + (-2) * ζ20 ^ 7 + (-2) * ζ20 ^ 9) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((4) * ζ20 ^ 0 + (3) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-1) * ζ20 ^ 10) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((4) * ζ20 ^ 0 + (3) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-1) * ζ20 ^ 10) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (-2) * ζ20 ^ 5 + (-2) * ζ20 ^ 7 + (-2) * ζ20 ^ 9) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((4) * ζ20 ^ 0 + (3) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-1) * ζ20 ^ 10) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 3 + (8) * ζ20 ^ 5 + (8) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-2) * ζ20 ^ 11) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 0 + (-2) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((1) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (-3) * ζ20 ^ 5 + (-3) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (1) * ζ20 ^ 11) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 0 + (2) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-1) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (3) * ζ20 ^ 5 + (3) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-1) * ζ20 ^ 11) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-10) * ζ20 ^ 0 + (-8) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (2) * ζ20 ^ 10) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((1) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (-3) * ζ20 ^ 5 + (-3) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (1) * ζ20 ^ 11) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((10) * ζ20 ^ 0 + (8) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-2) * ζ20 ^ 10) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((1) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (-3) * ζ20 ^ 5 + (-3) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (1) * ζ20 ^ 11) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-10) * ζ20 ^ 0 + (-8) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (2) * ζ20 ^ 10) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-1) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (3) * ζ20 ^ 5 + (3) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-1) * ζ20 ^ 11) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 0 + (2) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((1) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (-3) * ζ20 ^ 5 + (-3) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (1) * ζ20 ^ 11) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((4) * ζ20 ^ 0 + (3) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-1) * ζ20 ^ 10) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-4) * ζ20 ^ 0 + (-3) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (1) * ζ20 ^ 10) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 3 + (-8) * ζ20 ^ 5 + (-8) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (2) * ζ20 ^ 11) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (-2) * ζ20 ^ 5 + (-2) * ζ20 ^ 7 + (-2) * ζ20 ^ 9) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 3 + (-8) * ζ20 ^ 5 + (-8) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (2) * ζ20 ^ 11) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-4) * ζ20 ^ 0 + (-3) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (1) * ζ20 ^ 10) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((4) * ζ20 ^ 0 + (3) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-1) * ζ20 ^ 10) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-4) * ζ20 ^ 0 + (-3) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (1) * ζ20 ^ 10) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (2) * ζ20 ^ 5 + (2) * ζ20 ^ 7 + (2) * ζ20 ^ 9) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 3 + (8) * ζ20 ^ 5 + (8) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-2) * ζ20 ^ 11) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (2) * ζ20 ^ 5 + (2) * ζ20 ^ 7 + (2) * ζ20 ^ 9) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-4) * ζ20 ^ 0 + (-3) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (1) * ζ20 ^ 10) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 0 + (-2) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-10) * ζ20 ^ 0 + (-8) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (2) * ζ20 ^ 10) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((1) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (-3) * ζ20 ^ 5 + (-3) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (1) * ζ20 ^ 11) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-1) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (3) * ζ20 ^ 5 + (3) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-1) * ζ20 ^ 11) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((1) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (-3) * ζ20 ^ 5 + (-3) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (1) * ζ20 ^ 11) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 0 + (2) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((10) * ζ20 ^ 0 + (8) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-2) * ζ20 ^ 10) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 0 + (2) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((1) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (-3) * ζ20 ^ 5 + (-3) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (1) * ζ20 ^ 11) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-1) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (3) * ζ20 ^ 5 + (3) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-1) * ζ20 ^ 11) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((1) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (-3) * ζ20 ^ 5 + (-3) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (1) * ζ20 ^ 11) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-10) * ζ20 ^ 0 + (-8) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (2) * ζ20 ^ 10) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((4) * ζ20 ^ 0 + (3) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-1) * ζ20 ^ 10) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (2) * ζ20 ^ 5 + (2) * ζ20 ^ 7 + (2) * ζ20 ^ 9) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-4) * ζ20 ^ 0 + (-3) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (1) * ζ20 ^ 10) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 1 + (-2) * ζ20 ^ 3 + (-2) * ζ20 ^ 5 + (-2) * ζ20 ^ 7 + (-2) * ζ20 ^ 9) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-4) * ζ20 ^ 0 + (-3) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (1) * ζ20 ^ 10) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 1 + (2) * ζ20 ^ 3 + (2) * ζ20 ^ 5 + (2) * ζ20 ^ 7 + (2) * ζ20 ^ 9) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((4) * ζ20 ^ 0 + (3) * ζ20 ^ 2 + (-2) * ζ20 ^ 4 + (-2) * ζ20 ^ 6 + (-2) * ζ20 ^ 8 + (-1) * ζ20 ^ 10) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 3 + (-8) * ζ20 ^ 5 + (-8) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (2) * ζ20 ^ 11) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-4) * ζ20 ^ 0 + (-3) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (1) * ζ20 ^ 10) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-2) * ζ20 ^ 3 + (8) * ζ20 ^ 5 + (8) * ζ20 ^ 7 + (-2) * ζ20 ^ 9 + (-2) * ζ20 ^ 11) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((-4) * ζ20 ^ 0 + (-3) * ζ20 ^ 2 + (2) * ζ20 ^ 4 + (2) * ζ20 ^ 6 + (2) * ζ20 ^ 8 + (1) * ζ20 ^ 10) * hΦ
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try ring
  · simp only [S, R, T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num [chi5i, chi4i]
    try linear_combination ((2) * ζ20 ^ 3 + (-8) * ζ20 ^ 5 + (-8) * ζ20 ^ 7 + (2) * ζ20 ^ 9 + (2) * ζ20 ^ 11) * hΦ
#print axioms S_all
