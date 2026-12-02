
/- /solve#2 glue for W1: E5 coefficients from 32a coefficients via E5_coeff_match_final. Any 32a value
table (main session's) becomes E5's, with the χ₅ factor computed. -/
theorem E5_coeff_of_E32 (n : ℕ) (hn : n ≠ 0) (c : ℤ) (h : E32Q.LFunction n = c) :
    E5Q.LFunction n = χ5 n * c := by
  rw [E5_coeff_match_final n hn, h]

theorem E5_coeff_sq_res (n : ℕ) (hn : n ≠ 0) (hr : n % 5 = 1 ∨ n % 5 = 4) :
    E5Q.LFunction n = E32Q.LFunction n := by
  rw [E5_coeff_match_final n hn, chi5_res_sq n hr, one_mul]

theorem E5_coeff_nonsq_res (n : ℕ) (hn : n ≠ 0) (hr : n % 5 = 2 ∨ n % 5 = 3) :
    E5Q.LFunction n = -E32Q.LFunction n := by
  rw [E5_coeff_match_final n hn, chi5_res_nonsq n hr]; ring

theorem E5_coeff_five_mul (n : ℕ) (hn : n ≠ 0) (h5 : 5 ∣ n) : E5Q.LFunction n = 0 := by
  rw [E5_coeff_match_final n hn]
  have : χ5 n = 0 := by
    rw [chi5_of_mod, Nat.mod_eq_zero_of_dvd h5]
    simp
  rw [this, zero_mul]

/-- The five named sign facts of rank_one_of_E5_pattern, from the 32a values a_9=-3, a_13=6, a_17=2, a_29=-10. -/
theorem E5_pattern_named (h9 : E32Q.LFunction 9 = -3) (h13 : E32Q.LFunction 13 = 6)
    (h17 : E32Q.LFunction 17 = 2) (h29 : E32Q.LFunction 29 = -10) :
    E5Q.LFunction 9 = -3 ∧ E5Q.LFunction 13 = -6 ∧ E5Q.LFunction 17 = -2 ∧ E5Q.LFunction 29 = -10 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [E5_coeff_sq_res 9 (by norm_num) (by norm_num), h9]
  · rw [E5_coeff_nonsq_res 13 (by norm_num) (by norm_num), h13]
  · rw [E5_coeff_nonsq_res 17 (by norm_num) (by norm_num), h17]
  · rw [E5_coeff_sq_res 29 (by norm_num) (by norm_num), h29]

#print axioms E5_pattern_named
#print axioms E5_coeff_five_mul
