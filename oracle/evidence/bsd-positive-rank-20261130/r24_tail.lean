
/-- /solve step 19 r1: first closed-form instance of the mesh certificate, valid for every a > 0
(mesh 1, 2, 3, 4): I(a) ≥ log2·(e^{-2a} - e^{-3a})/a + log3·(e^{-3a} - e^{-4a})/a. -/
theorem exp_log_integral_ge_mesh4 {a : ℝ} (ha : 0 < a) :
    Real.log 2 * ((exp (-(a * 2)) - exp (-(a * 3))) / a) + Real.log 3 * ((exp (-(a * 3)) - exp (-(a * 4))) / a) ≤
      ∫ x in Ioi (1 : ℝ), exp (-(a * x)) * Real.log x := by
  have h := mesh_lower_bound ha (fun i : ℕ => (i : ℝ) + 1) (by simp)
    (fun i j hij => by simp only; exact_mod_cast Nat.add_le_add_right hij 1) 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
    zero_add, Real.log_one, zero_mul] at h
  convert h using 2 <;> norm_num
