import Mathlib

open Finset Real

/-- Geometric partial sums are bounded: for 0 ≤ r < 1, Σ_{i<M} r^i ≤ 1/(1-r). -/
theorem geom_partial_le (r : ℝ) (h0 : 0 ≤ r) (h1 : r < 1) (M : ℕ) :
    ∑ i ∈ range M, r ^ i ≤ 1 / (1 - r) := by
  have hpos : 0 < 1 - r := by linarith
  rw [le_div_iff₀ hpos]
  have h := geom_sum_mul r M
  have hrM : 0 ≤ r ^ M := pow_nonneg h0 M
  nlinarith [h]

/-- The htail input of the family close, for EVERY curve at once: with Hasse-type growth |a n| ≤ n,
    the tail of Σ a n / n · e^{-c n} past N is at most e^{-cN} / (1 - e^{-c}). -/
theorem tail_geom (a : ℕ → ℝ) (c : ℝ) (hc : 0 < c) (N M : ℕ) (ha : ∀ n, N ≤ n → |a n| ≤ n) :
    ∑ i ∈ range M, |a (i + N) / (i + N : ℕ) * exp (-c * (i + N : ℕ))| ≤
      exp (-c * N) * (1 / (1 - exp (-c))) := by
  have hr0 : 0 ≤ exp (-c) := (exp_pos _).le
  have hr1 : exp (-c) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hterm : ∀ i, |a (i + N) / (i + N : ℕ) * exp (-c * (i + N : ℕ))| ≤ exp (-c * N) * exp (-c) ^ i := by
    intro i
    rw [abs_mul, abs_of_pos (exp_pos _), ← exp_nat_mul, ← exp_add]
    have hdiv : |a (i + N) / (i + N : ℕ)| ≤ 1 := by
      rcases Nat.eq_zero_or_pos (i + N) with h | h
      · rw [h]; simp
      · rw [abs_div, abs_of_pos (by exact_mod_cast h : (0:ℝ) < ((i + N : ℕ) : ℝ))]
        exact (div_le_one (by exact_mod_cast h)).2 (ha _ (by omega))
    have he : exp (-c * ((i + N : ℕ) : ℝ)) = exp (-c * N + i * -c) := by
      congr 1; push_cast; ring
    rw [he]
    calc |a (i + N) / (i + N : ℕ)| * exp (-c * N + i * -c) ≤ 1 * exp (-c * N + i * -c) :=
          mul_le_mul_of_nonneg_right hdiv (exp_pos _).le
      _ = exp (-c * N + i * -c) := one_mul _
  calc ∑ i ∈ range M, |a (i + N) / (i + N : ℕ) * exp (-c * (i + N : ℕ))|
      ≤ ∑ i ∈ range M, exp (-c * N) * exp (-c) ^ i := sum_le_sum (fun i _ => hterm i)
    _ = exp (-c * N) * ∑ i ∈ range M, exp (-c) ^ i := by rw [mul_sum]
    _ ≤ exp (-c * N) * (1 / (1 - exp (-c))) :=
        mul_le_mul_of_nonneg_left (geom_partial_le _ hr0 hr1 M) (exp_pos _).le

#print axioms tail_geom
