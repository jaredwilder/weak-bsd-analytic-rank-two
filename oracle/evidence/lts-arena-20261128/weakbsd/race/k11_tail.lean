
open Finset in
/-- x³ - 16x and x³ - x have the same character sum (X = 4t, χ(64) = 1). -/
theorem sum_chi_16 (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    ∑ X : ZMod p, quadraticChar (ZMod p) (X * (X ^ 2 - 16)) =
      ∑ t : ZMod p, quadraticChar (ZMod p) (t * (t ^ 2 - 1)) := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have := (CharP.cast_eq_zero_iff (ZMod p) p 2).1 (by exact_mod_cast h)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq (Fact.out) Nat.prime_two).1 this)
  have h4 : (4 : ZMod p) ≠ 0 := by have := mul_ne_zero h2 h2; norm_num at this; exact this
  have h8 : (8 : ZMod p) ≠ 0 := by have := mul_ne_zero h4 h2; norm_num at this; exact this
  rw [← Equiv.sum_comp (Equiv.mulLeft₀ (4 : ZMod p) h4)]
  refine sum_congr rfl fun t _ => ?_
  show quadraticChar (ZMod p) (4 * t * ((4 * t) ^ 2 - 16)) = _
  rw [show 4 * t * ((4 * t) ^ 2 - 16) = 8 ^ 2 * (t * (t ^ 2 - 1)) by ring, map_mul,
    quadraticChar_sq_one' h8, one_mul]

open Finset in
/-- 32a4 (y² = x³ - 11x + 14) and 32a3 (y² = x³ - 11x - 14) have 32a's character sum, for every odd p. -/
theorem sum_chi_32a34 (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (e : ZMod p) (he : e = 1 ∨ e = -1) :
    ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + (-11) * x + 14 * e) =
      ∑ t : ZMod p, quadraticChar (ZMod p) (t * (t ^ 2 - 1)) := by
  have he2 : e ^ 2 = 1 := by rcases he with rfl | rfl <;> ring
  -- shift x = y + 2e: x³ - 11x + 14e = y(y² + 6e y + 1)
  rw [← Equiv.sum_comp (Equiv.addRight (2 * e))]
  have s1 : ∀ y : ZMod p, (y + 2 * e) ^ 3 + (-11) * (y + 2 * e) + 14 * e = y * (y ^ 2 + 6 * e * y + 1) := by
    intro y; rcases he with rfl | rfl <;> ring
  simp only [Equiv.coe_addRight, s1]
  rw [two_isog_charsum p hp2 (6 * e) 1 one_ne_zero]
  -- X(X² - 12eX + 32) with X = Z + 4e: Z(Z² - 16)
  rw [← Equiv.sum_comp (Equiv.addRight (4 * e))]
  have s2 : ∀ Z : ZMod p, (Z + 4 * e) * ((Z + 4 * e) ^ 2 - 2 * (6 * e) * (Z + 4 * e) + (6 * e) ^ 2 - 4 * 1) =
      Z * (Z ^ 2 - 16) := by
    intro Z; rcases he with rfl | rfl <;> ring
  simp only [Equiv.coe_addRight, s2]
  exact sum_chi_16 p hp2

#print axioms sum_chi_32a34
