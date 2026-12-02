
/-- GAP (W2(b), geometric): E_5 has additive reduction at 2 and 5, so its LFunction vanishes on p^k, k ≥ 1. -/
theorem E5_LFunction_ppow_bad (p k : ℕ) (hp : p = 2 ∨ p = 5) (hk : 1 ≤ k) : E5Q.LFunction (p ^ k) = 0 := by
  sorry

/-- E5_bad_twist from the single geometric input above (the bad-prime twist itself is now proved). -/
theorem E5_bad_twist' (p k : ℕ) (hp : p.Prime) (hbad : ¬ (p ≠ 2 ∧ p ≠ 5)) :
    E5Q.LFunction (p ^ k) = χ5 p ^ k * E32Q.LFunction (p ^ k) := by
  have hp25 : p = 2 ∨ p = 5 := by
    by_contra h; push_neg at h; exact hbad h
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [(WeierstrassCurve.LFunction_isMultiplicative E5Q).map_one,
      (WeierstrassCurve.LFunction_isMultiplicative E32Q).map_one]
  · rw [E5_LFunction_ppow_bad p k hp25 hk]
    rcases hp25 with rfl | rfl
    · rw [E32_LFunction_ppow_zero k hk, mul_zero]
    · have h5 : χ5 5 = 0 := by
        change quadraticChar (ZMod 5) ((5 : ℕ) : ZMod 5) = 0
        rw [show ((5 : ℕ) : ZMod 5) = 0 by decide]
        exact MulChar.map_nonunit _ not_isUnit_zero
      rw [h5, zero_pow (by omega), zero_mul]
