import FormalConjectures.Millennium.BSD

/-! /solve run 4 step 4 (/thinkbigger): the support of a local Euler factor. Every value of
`ofPowerSeries q f` off the powers of q is zero. -/

open ArithmeticFunction

theorem ofPowerSeries_eq_zero_of_not_pow {q : ℕ} (f : PowerSeries ℤ) {n : ℕ}
    (hn : ∀ k, n ≠ q ^ k) : ofPowerSeries q f n = 0 := by
  unfold ArithmeticFunction.ofPowerSeries
  simp only [AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  by_cases hq : 1 < q
  · simp only [hq, ↓reduceDIte]
    erw [ZeroHom.coe_mk, Function.extend_apply']
    · rfl
    · rintro ⟨k, rfl⟩; exact hn k rfl
  · have h1 : n ≠ 1 := fun h => hn 0 (by simp [h])
    simp only [hq, ↓reduceDIte]
    rw [Algebra.algebraMap_eq_smul_one]
    simp [ArithmeticFunction.one_apply_ne h1]

theorem ofPowerSeries_support {q : ℕ} (f : PowerSeries ℤ) {n : ℕ}
    (h : ofPowerSeries q f n ≠ 0) : ∃ k, n = q ^ k := by
  by_contra hne
  push_neg at hne
  exact h (ofPowerSeries_eq_zero_of_not_pow f hne)
