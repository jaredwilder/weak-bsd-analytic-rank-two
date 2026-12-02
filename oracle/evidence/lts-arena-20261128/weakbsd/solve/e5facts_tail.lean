

section E5Facts
open ArithmeticFunction

theorem E32_ap_of_count (p : ℕ) [hpF : Fact p.Prime] (h2 : p ≠ 2) (c : ℕ)
    (hc : (Finset.univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 - xy.1).card = c) :
    E32Q.LFunction p = (p : ℤ) - c := by
  have hf := E32_ap_formula p hpF.out h2
  have hcnt := E32_red_count_odd p h2
  simp only at hf hcnt
  rw [hf, hcnt]; push_cast; rw [hc]; ring

theorem E32_3 : E32Q.LFunction 3 = 0 := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  rw [E32_ap_of_count 3 (by norm_num) 3 (by convert cnt32g_3 using 3)]; norm_num
theorem E32_5 : E32Q.LFunction 5 = -2 := by
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  rw [E32_ap_of_count 5 (by norm_num) 7 (by convert cnt32g_5 using 3)]; norm_num
theorem E32_7 : E32Q.LFunction 7 = 0 := by
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  rw [E32_ap_of_count 7 (by norm_num) 7 (by convert cnt32g_7 using 3)]; norm_num
theorem E32_11 : E32Q.LFunction 11 = 0 := by
  haveI : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  rw [E32_ap_of_count 11 (by norm_num) 11 (by convert cnt32g_11 using 3)]; norm_num
theorem E32_13 : E32Q.LFunction 13 = 6 := by
  haveI : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  rw [E32_ap_of_count 13 (by norm_num) 7 (by convert cnt32g_13 using 3)]; norm_num
theorem E32_17 : E32Q.LFunction 17 = 2 := by
  haveI : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  rw [E32_ap_of_count 17 (by norm_num) 15 (by convert cnt32g_17 using 3)]; norm_num
theorem E32_19 : E32Q.LFunction 19 = 0 := by
  haveI : Fact (Nat.Prime 19) := ⟨by norm_num⟩
  rw [E32_ap_of_count 19 (by norm_num) 19 (by convert cnt32g_19 using 3)]; norm_num
theorem E32_23 : E32Q.LFunction 23 = 0 := by
  haveI : Fact (Nat.Prime 23) := ⟨by norm_num⟩
  rw [E32_ap_of_count 23 (by norm_num) 23 (by convert cnt32g_23 using 3)]; norm_num
theorem E32_29 : E32Q.LFunction 29 = -10 := by
  haveI : Fact (Nat.Prime 29) := ⟨by norm_num⟩
  rw [E32_ap_of_count 29 (by norm_num) 39 (by convert cnt32g_29 using 3)]; norm_num

theorem E32_1 : E32Q.LFunction 1 = 1 := (WeierstrassCurve.LFunction_isMultiplicative E32Q).map_one

theorem E32_9 : E32Q.LFunction 9 = -3 := by
  have h := E32_LFunction_rec 3 (by norm_num) 0
  simp only [zero_add, pow_one, pow_zero, show (3 : ℕ) ^ 2 = 9 by norm_num] at h
  rw [h, E32_3, E32_1]; norm_num

theorem E32_25 : E32Q.LFunction 25 = -1 := by
  have h := E32_LFunction_rec 5 (by norm_num) 0
  simp only [zero_add, pow_one, pow_zero, show (5 : ℕ) ^ 2 = 25 by norm_num] at h
  rw [h, E32_5, E32_1]; norm_num

theorem E32_27 : E32Q.LFunction 27 = 0 := by
  have h := E32_LFunction_rec 3 (by norm_num) 1
  simp only [show (3 : ℕ) ^ (1 + 2) = 27 by norm_num, show (3 : ℕ) ^ (1 + 1) = 9 by norm_num, pow_one] at h
  rw [h, E32_3]; norm_num

theorem E32_2pow (k : ℕ) (hk : 1 ≤ k) : E32Q.LFunction (2 ^ k) = 0 := E32_LFunction_ppow_zero k hk

/-- coprime split. -/
theorem E32_mul (m n : ℕ) (h : Nat.Coprime m n) : E32Q.LFunction (m * n) = E32Q.LFunction m * E32Q.LFunction n :=
  (WeierstrassCurve.LFunction_isMultiplicative E32Q).map_mul_of_coprime h

/-- the 32a coefficient table, n ≤ 30. -/
theorem E32_table (n : ℕ) (h1 : 1 ≤ n) (h30 : n ≤ 30) :
    E32Q.LFunction n = if n = 1 then 1 else if n = 5 then -2 else if n = 9 then -3 else if n = 13 then 6
      else if n = 17 then 2 else if n = 25 then -1 else if n = 29 then -10 else 0 := by
  have e2 : E32Q.LFunction 2 = 0 := by simpa using E32_2pow 1 le_rfl
  have e4 : E32Q.LFunction 4 = 0 := by simpa using E32_2pow 2 (by norm_num)
  have e8 : E32Q.LFunction 8 = 0 := by simpa using E32_2pow 3 (by norm_num)
  have e16 : E32Q.LFunction 16 = 0 := by simpa using E32_2pow 4 (by norm_num)
  interval_cases n <;> norm_num
  all_goals first
    | assumption
    | exact E32_1 | exact E32_3 | exact E32_5 | exact E32_7 | exact E32_9 | exact E32_11 | exact E32_13
    | exact E32_17 | exact E32_19 | exact E32_23 | exact E32_25 | exact E32_27 | exact E32_29
    | (rw [show (6 : ℕ) = 2 * 3 by norm_num, E32_mul 2 3 (by norm_num), e2]; ring)
    | (rw [show (10 : ℕ) = 2 * 5 by norm_num, E32_mul 2 5 (by norm_num), e2]; ring)
    | (rw [show (12 : ℕ) = 4 * 3 by norm_num, E32_mul 4 3 (by norm_num), e4]; ring)
    | (rw [show (14 : ℕ) = 2 * 7 by norm_num, E32_mul 2 7 (by norm_num), e2]; ring)
    | (rw [show (15 : ℕ) = 3 * 5 by norm_num, E32_mul 3 5 (by norm_num), E32_3]; ring)
    | (rw [show (18 : ℕ) = 2 * 9 by norm_num, E32_mul 2 9 (by norm_num), e2]; ring)
    | (rw [show (20 : ℕ) = 4 * 5 by norm_num, E32_mul 4 5 (by norm_num), e4]; ring)
    | (rw [show (21 : ℕ) = 3 * 7 by norm_num, E32_mul 3 7 (by norm_num), E32_3]; ring)
    | (rw [show (22 : ℕ) = 2 * 11 by norm_num, E32_mul 2 11 (by norm_num), e2]; ring)
    | (rw [show (24 : ℕ) = 8 * 3 by norm_num, E32_mul 8 3 (by norm_num), e8]; ring)
    | (rw [show (26 : ℕ) = 2 * 13 by norm_num, E32_mul 2 13 (by norm_num), e2]; ring)
    | (rw [show (28 : ℕ) = 4 * 7 by norm_num, E32_mul 4 7 (by norm_num), e4]; ring)
    | (rw [show (30 : ℕ) = 2 * 15 by norm_num, E32_mul 2 15 (by norm_num), e2]; ring)

theorem χ5_val (n : ℕ) : χ5 n = quadraticChar (ZMod 5) (n : ZMod 5) := rfl

theorem quadChar5_tri (a : ZMod 5) :
    quadraticChar (ZMod 5) a = 0 ∨ quadraticChar (ZMod 5) a = 1 ∨ quadraticChar (ZMod 5) a = -1 := by
  by_cases h : a = 0
  · left; rw [h, quadraticChar_zero]
  · right; exact quadraticChar_dichotomy h

/-- E_5 COEFFICIENT FACTS for the W1 certificate (a k = E_5 coefficient of n = k+1). -/
theorem E5_pattern_facts :
    E5Q.LFunction 1 = 1 ∧ -3 ≤ E5Q.LFunction 9 ∧ -6 ≤ E5Q.LFunction 13 ∧ -2 ≤ E5Q.LFunction 17 ∧
      -10 ≤ E5Q.LFunction 29 ∧
      ∀ n, 1 ≤ n → n ≤ 30 → n ≠ 1 → n ≠ 9 → n ≠ 13 → n ≠ 17 → n ≠ 29 → 0 ≤ E5Q.LFunction n := by
  have key : ∀ n, 1 ≤ n → n ≤ 30 → E5Q.LFunction n = χ5 n * E32Q.LFunction n := fun n h1 _ =>
    E5_coeff_match_final n (by omega)
  have hχ : ∀ n : ℕ, χ5 n = -1 ∨ χ5 n = 0 ∨ χ5 n = 1 := by
    intro n
    rw [χ5_val]
    rcases quadChar5_tri (n : ZMod 5) with h | h | h <;> simp [h]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [key 1 le_rfl (by norm_num), E32_table 1 le_rfl (by norm_num)]; simp [χ5_val]
  · rw [key 9 (by norm_num) (by norm_num), E32_table 9 (by norm_num) (by norm_num)]
    rcases hχ 9 with h | h | h <;> rw [h] <;> norm_num
  · rw [key 13 (by norm_num) (by norm_num), E32_table 13 (by norm_num) (by norm_num)]
    rcases hχ 13 with h | h | h <;> rw [h] <;> norm_num
  · rw [key 17 (by norm_num) (by norm_num), E32_table 17 (by norm_num) (by norm_num)]
    rcases hχ 17 with h | h | h <;> rw [h] <;> norm_num
  · rw [key 29 (by norm_num) (by norm_num), E32_table 29 (by norm_num) (by norm_num)]
    rcases hχ 29 with h | h | h <;> rw [h] <;> norm_num
  · intro n h1 h30 n1 n9 n13 n17 n29
    rw [key n h1 h30, E32_table n h1 h30]
    by_cases h5 : n = 5
    · subst h5
      have : χ5 5 = 0 := by
        rw [χ5_val]; have : ((5 : ℕ) : ZMod 5) = 0 := by decide
        rw [this]; exact quadraticChar_zero
      rw [this]; simp
    by_cases h25 : n = 25
    · subst h25
      have : χ5 25 = 0 := by
        rw [χ5_val]; have : ((25 : ℕ) : ZMod 5) = 0 := by decide
        rw [this]; exact quadraticChar_zero
      rw [this]; simp
    simp [n1, n9, n13, n17, n29, h5, h25]

/-- E_5 COEFFICIENT BOUND: |a_n(E_5)| ≤ n². -/
theorem E5_abs_le_sq (n : ℕ) : |E5Q.LFunction n| ≤ (n : ℤ) ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  rw [E5_coeff_match_final n hn.ne', abs_mul]
  have hχ : |χ5 n| ≤ 1 := by
    rw [χ5_val]
    rcases quadChar5_tri (n : ZMod 5) with h | h | h <;> simp [h]
  have := E32_abs_le_sq n
  calc |χ5 n| * |E32Q.LFunction n| ≤ 1 * |E32Q.LFunction n| :=
        mul_le_mul_of_nonneg_right hχ (abs_nonneg _)
    _ ≤ (n : ℤ) ^ 2 := by linarith

end E5Facts

#print axioms E5_pattern_facts
#print axioms E5_abs_le_sq
