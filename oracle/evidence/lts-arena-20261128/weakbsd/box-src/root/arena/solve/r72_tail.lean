
/- /kbk process r1 shot at En_kernel_gap (main session's family2.lean): its coefficient-bound conjunct
|a_{k+1}(E_n)| ≤ (k+1)², PROVED for every squarefree n ≡ 1 mod 4 with 3 ∤ n, from the family coefficient match
L(E_n) = χ_n·L(32a) and E32_abs_le_sq. -/
theorem chiJ_abs_le_one (n m : ℕ) : |χJ n m| ≤ 1 := by
  change |jacobiSym (m : ℤ) n| ≤ 1
  rcases jacobiSym.trichotomy (m : ℤ) n with h | h | h <;> rw [h] <;> norm_num

theorem En_abs_le_sq (n : ℕ) (hn4 : n % 4 = 1) (hsq : Squarefree n) (h3n : ¬ 3 ∣ n) (k : ℕ) :
    |((((EnQ n).LFunction (k + 1)) : ℤ) : ℝ)| ≤ ((k : ℝ) + 1) ^ 2 := by
  have hc := En_family_coeff_sqfree n hn4 hsq h3n (k + 1) (by omega)
  have hb := E32_abs_le_sq (k + 1)
  have hz : |(EnQ n).LFunction (k + 1)| ≤ ((k + 1 : ℕ) : ℤ) ^ 2 := by
    rw [hc, abs_mul]
    calc |χJ n (k + 1)| * |E32Q.LFunction (k + 1)| ≤ 1 * |E32Q.LFunction (k + 1)| :=
          mul_le_mul_of_nonneg_right (chiJ_abs_le_one n (k + 1)) (abs_nonneg _)
      _ ≤ ((k + 1 : ℕ) : ℤ) ^ 2 := by rw [one_mul]; exact hb
  have : ((|(EnQ n).LFunction (k + 1)| : ℤ) : ℝ) ≤ (((k + 1 : ℕ) : ℤ) ^ 2 : ℤ) := by exact_mod_cast hz
  push_cast at this
  simpa [abs_of_nonneg] using this

#print axioms En_abs_le_sq
