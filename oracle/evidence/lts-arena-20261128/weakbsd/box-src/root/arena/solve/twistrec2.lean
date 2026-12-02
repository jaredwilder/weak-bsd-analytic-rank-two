import Mathlib

theorem twist_hecke_rec (c : ℕ → ℤ) (χ : ℕ → ℤ) (hχ : ∀ m n, χ (m * n) = χ m * χ n) (p : ℕ) (w : ℤ)
    (hrec : ∀ k, c (p ^ (k + 2)) = c p * c (p ^ (k + 1)) - w * c (p ^ k)) (k : ℕ) :
    χ (p ^ (k + 2)) * c (p ^ (k + 2)) =
      (χ p * c p) * (χ (p ^ (k + 1)) * c (p ^ (k + 1))) - (χ p ^ 2 * w) * (χ (p ^ k) * c (p ^ k)) := by
  have e1 : χ (p ^ (k + 2)) = χ p * χ (p ^ (k + 1)) := by
    rw [show p ^ (k + 2) = p * p ^ (k + 1) by ring, hχ]
  have e2 : χ (p ^ (k + 1)) = χ p * χ (p ^ k) := by
    rw [show p ^ (k + 1) = p * p ^ k by ring, hχ]
  rw [hrec k, e1, e2]
  ring

/-- GAP-L for the whole congruent family: a QUADRATIC twist (χ p = ±1 at a good prime) of a Hecke-recursive
    sequence satisfies the SAME recursion with the SAME weight - the twisted 32a coefficients obey E_n's
    Euler factor at every good prime, for every n at once. -/
theorem quadratic_twist_hecke_rec (c : ℕ → ℤ) (χ : ℕ → ℤ) (hχ : ∀ m n, χ (m * n) = χ m * χ n)
    (p : ℕ) (w : ℤ) (hq : χ p = 1 ∨ χ p = -1)
    (hrec : ∀ k, c (p ^ (k + 2)) = c p * c (p ^ (k + 1)) - w * c (p ^ k)) (k : ℕ) :
    χ (p ^ (k + 2)) * c (p ^ (k + 2)) =
      (χ p * c p) * (χ (p ^ (k + 1)) * c (p ^ (k + 1))) - w * (χ (p ^ k) * c (p ^ k)) := by
  have hsq : χ p ^ 2 = 1 := by rcases hq with h | h <;> rw [h] <;> norm_num
  have := twist_hecke_rec c χ hχ p w hrec k
  rw [hsq, one_mul] at this
  exact this

#print axioms quadratic_twist_hecke_rec
