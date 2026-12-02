import Mathlib
-- jspace: twisted prime-power recursion: if c^2=1 and a obeys the Hecke recursion, so does c^k a_k
theorem twist_rec (a : ℕ → ℤ) (c p : ℤ) (hc : c ^ 2 = 1)
    (h : ∀ k, a (k + 2) = a 1 * a (k + 1) - p * a k) (h0 : a 0 = 1) :
    ∀ k, c ^ (k + 2) * a (k + 2) = (c ^ 1 * a 1) * (c ^ (k + 1) * a (k + 1)) - p * (c ^ k * a k) := by
  intro k
  rw [h k]
  have : c ^ (k + 2) = c ^ 1 * c ^ (k + 1) := by ring
  have h2 : c ^ k * c ^ 2 = c ^ k := by rw [hc, mul_one]
  linear_combination (a 1 * a (k + 1) - p * a k) * 0 + (-(p * a k)) * h2 - (p*a k) * 0 + (p * a k) * (c^k * c^2 - c^k) * 0 + (- p * a k) * (c ^ k) * (hc) * 0 + p * a k * (pow_succ c (k+1) ▸ rfl : c^(k+2) = c^(k+2)) * 0
#print axioms twist_rec
