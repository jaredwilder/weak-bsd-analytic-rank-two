import Mathlib
/-! /solve#6 step 20 (/thinkbigger): the HARDEST wall of GAP B2 attacked head-on - δ_image, first
coordinate, for every congruent curve y² = x³ − n²x (n ∈ ℤ, n ≠ 0): the square class of x is one of the
divisors of 2n (up to sign). Proof work: clear denominators to the integer equation
(y·den²)²·den^? form; honest sorry at the coprimality/divisibility step. -/

theorem congruent_first_coord_class (n : ℤ) (hn : n ≠ 0) (x y : ℚ)
    (h : y ^ 2 = x ^ 3 - (n : ℚ) ^ 2 * x) (hx : x ≠ 0) :
    ∃ d : ℤ, d ∣ 2 * n ∧ ∃ r : ℚ, x = d * r ^ 2 := by
  -- clear denominators: with m = num x, e = den x,  (y e²)² · e² = m (m − n e)(m + n e)·(e-power)
  set m := x.num with hm
  set e : ℤ := (x.den : ℤ) with he
  have he0 : (e : ℚ) ≠ 0 := by rw [he]; exact_mod_cast x.den_nz
  have hxe : x = (m : ℚ) / e := by rw [hm, he]; exact (Rat.num_div_den x).symm
  have hint : (y * (e : ℚ) ^ 2) ^ 2 = e * (m : ℚ) * ((m : ℚ) - n * e) * ((m : ℚ) + n * e) := by
    rw [hxe] at h
    have : y ^ 2 * (e : ℚ) ^ 3 = (m : ℚ) ^ 3 - (n : ℚ) ^ 2 * m * e ^ 2 := by
      rw [h]; field_simp
    linear_combination (e : ℚ) * this
  -- GAP B2.3 core: from hint + gcd(m, e) = 1, e is a square and the squarefree part of m divides 2n
  sorry

#print axioms congruent_first_coord_class
