import Mathlib

/-- GAP-L engine, general: twisting a Hecke-recursive coefficient sequence by ANY completely
    multiplicative χ keeps it Hecke-recursive, with weight χ(p)^2 · w. -/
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

#print axioms twist_hecke_rec
