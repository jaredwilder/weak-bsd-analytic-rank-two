

/-! GAP A piece 18: the even/even half of the dual coefficient sums to ZERO (odd under n ↦ −n). -/

noncomputable def Ceven (x : ℝ) (mn : ℤ × ℤ) : ℂ :=
  if mn.1 % 2 = 0 ∧ mn.2 % 2 = 0 then
    ((10 * mn.2 * chi5i ((mn.1 ^ 2 + mn.2 ^ 2) / 2) * (-1) ^ ((mn.2 % 20).toNat / 2) : ℤ) : ℂ) * I *
      rexp (-π * (mn.1 ^ 2 + mn.2 ^ 2) * x)
  else 0

theorem negpow_congr (n : ℤ) (hn : n % 2 = 0) :
    ((-1 : ℤ) ^ (((-n) % 20).toNat / 2)) = (-1) ^ ((n % 20).toNat / 2) := by
  rw [neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (n := (n % 20).toNat / 2)]
  congr 1
  omega

theorem Ceven_odd (x : ℝ) (m n : ℤ) : Ceven x (m, -n) = -Ceven x (m, n) := by
  unfold Ceven
  simp only
  by_cases h : m % 2 = 0 ∧ n % 2 = 0
  · rw [if_pos ⟨h.1, by omega⟩, if_pos h, negpow_congr n h.2]
    push_cast; ring
  · rw [if_neg (by omega), if_neg h]; ring

theorem Ceven_tsum_zero (x : ℝ) : ∑' mn : ℤ × ℤ, Ceven x mn = 0 := by
  let e : ℤ × ℤ ≃ ℤ × ℤ := ⟨fun v => (v.1, -v.2), fun v => (v.1, -v.2), fun v => by simp, fun v => by simp⟩
  have h := Equiv.tsum_eq e (Ceven x)
  have h2 : ∑' mn : ℤ × ℤ, Ceven x (e mn) = -∑' mn : ℤ × ℤ, Ceven x mn := by
    rw [← tsum_neg]; refine tsum_congr (fun mn => ?_)
    show Ceven x (mn.1, -mn.2) = -Ceven x mn
    exact Ceven_odd x mn.1 mn.2
  rw [h2] at h
  have : (2 : ℂ) * ∑' mn : ℤ × ℤ, Ceven x mn = 0 := by linear_combination -h
  simpa using this

#print axioms Ceven_tsum_zero
