
/-- /solve step 20: THE DYADIC CERTIFICATE BOUND. On the mesh 1, 2, 4, …, 2^M every log is j·log 2, so the
head bound of every T_n term needs only log 2 and exp at dyadic points:
I(a) ≥ log 2 · Σ_{j<M} j·(e^{-a 2^j} - e^{-a 2^{j+1}})/a, for every a > 0. -/
theorem exp_log_integral_ge_dyadic {a : ℝ} (ha : 0 < a) (M : ℕ) :
    Real.log 2 * ∑ j ∈ Finset.range M, (j : ℝ) * ((exp (-(a * 2 ^ j)) - exp (-(a * 2 ^ (j + 1)))) / a) ≤
      ∫ x in Ioi (1 : ℝ), exp (-(a * x)) * Real.log x := by
  have h := mesh_lower_bound ha (fun i : ℕ => (2 : ℝ) ^ i) (by simp)
    (fun i j hij => pow_le_pow_right₀ (by norm_num) hij) M
  refine le_trans (le_of_eq ?_) h
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Real.log_pow]
  ring
