import Mathlib

/-! /solve step 7 (/kbk rapid round 1): W2 FOR THE WHOLE FAMILY, coefficient level. For every odd prime p
and every unit n mod p, the point-count character sum of E_n : y² = x³ - n²x is χ(n) times that of
E_1 : y² = x³ - x, χ the quadratic character mod p. So a_p(E_n) = χ_p(n)·a_p(E_1): every E_n is the
quadratic twist of 32a by n, and one normalization (the twisted E32 kernel) serves the whole family. -/

open Finset

theorem twist_charsum {p : ℕ} [Fact p.Prime] (n : ZMod p) (hn : n ≠ 0) :
    ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 - n ^ 2 * x) =
      quadraticChar (ZMod p) n * ∑ t : ZMod p, quadraticChar (ZMod p) (t ^ 3 - t) := by
  rw [mul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft₀ n hn).symm _ _ (fun x => ?_)
  simp only [Equiv.mulLeft₀_symm_apply]
  set t := n⁻¹ * x with ht
  have hx : x = n * t := by rw [ht, ← mul_assoc, mul_inv_cancel₀ hn, one_mul]
  rw [hx, show (n * t) ^ 3 - n ^ 2 * (n * t) = n ^ 3 * (t ^ 3 - t) by ring, map_mul]
  have h3 : quadraticChar (ZMod p) (n ^ 3) = quadraticChar (ZMod p) n := by
    rw [map_pow, show (3 : ℕ) = 2 + 1 by rfl, pow_succ, quadraticChar_sq_one hn, one_mul]
  rw [h3]
