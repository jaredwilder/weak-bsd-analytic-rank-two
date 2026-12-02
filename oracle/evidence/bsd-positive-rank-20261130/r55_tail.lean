
/- /solve#2 glue for W1 (rank_one_of_E5_pattern): χ₅ on residues, so E5 coefficients = χ₅·(32a) give the sign pattern. -/
theorem chi5_of_mod (n : ℕ) : χ5 n = quadraticChar (ZMod 5) ((n % 5 : ℕ) : ZMod 5) := by
  change quadraticChar (ZMod 5) (n : ZMod 5) = _
  rw [ZMod.natCast_mod]

theorem chi5_res_sq (n : ℕ) (h : n % 5 = 1 ∨ n % 5 = 4) : χ5 n = 1 := by
  rw [chi5_of_mod]
  rcases h with h | h <;> rw [h]
  · simp
  · have : ((4 : ℕ) : ZMod 5) = 2 ^ 2 := by decide
    rw [this]; exact quadraticChar_sq_one (show (2 : ZMod 5) ≠ 0 by decide)

theorem chi5_res_nonsq (n : ℕ) (h : n % 5 = 2 ∨ n % 5 = 3) : χ5 n = -1 := by
  rw [chi5_of_mod, quadraticChar_neg_one_iff_not_isSquare]
  rcases h with h | h <;> rw [h] <;> decide

/-- χ₅ at the sign-pattern indices of rank_one_of_E5_pattern (n = 1, 9, 13, 17, 29). -/
theorem chi5_pattern : χ5 1 = 1 ∧ χ5 9 = 1 ∧ χ5 13 = -1 ∧ χ5 17 = -1 ∧ χ5 29 = 1 :=
  ⟨chi5_res_sq 1 (by norm_num), chi5_res_sq 9 (by norm_num), chi5_res_nonsq 13 (by norm_num),
    chi5_res_nonsq 17 (by norm_num), chi5_res_sq 29 (by norm_num)⟩

#print axioms chi5_pattern
