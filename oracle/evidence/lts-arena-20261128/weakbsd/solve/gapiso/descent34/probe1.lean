import Mathlib

theorem t34 (r : ℚ) : r ^ 2 ≠ 34 := by
  intro h
  have : IsSquare (34 : ℚ) := ⟨r, by rw [← h]; ring⟩
  revert this
  rw [Rat.isSquare_iff]
  have h1 : (34 : ℚ).num = 34 := rfl
  rw [h1]
  intro hh
  exact absurd hh.1 (by decide)

set_option maxRecDepth 100000 in
theorem tdiv : Nat.divisors 2312 = {1, 2, 4, 8, 17, 34, 68, 136, 289, 578, 1156, 2312} := by decide

theorem tdiv2 : Nat.divisors 1156 = {1, 2, 4, 17, 34, 68, 289, 578, 1156} := by rfl
