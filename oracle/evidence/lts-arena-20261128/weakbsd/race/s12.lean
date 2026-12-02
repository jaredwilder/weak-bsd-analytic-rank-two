import FormalConjectures.Millennium.BSD
/-! /solve step 7 (/kbk rapid r1): the cmKernel_mellin summability hypothesis discharged on the unshifted
lattice for σ > 3/2, by domination with Mathlib's Eisenstein summability ‖x‖^(-(2σ-1)). -/

lemma sup_norm_le_sqrt (x : Fin 2 → ℤ) :
    ‖x‖ ≤ Real.sqrt (((x 0 : ℝ)) ^ 2 + ((x 1 : ℝ)) ^ 2) := by
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr (fun i => ?_)
  rw [Int.norm_eq_abs]
  apply Real.abs_le_sqrt
  fin_cases i <;> simp <;> nlinarith [sq_nonneg ((x 0 : ℝ)), sq_nonneg ((x 1 : ℝ))]

theorem cm_summable_unshifted {σ : ℝ} (hσ : 3 / 2 < σ) :
    Summable fun x : Fin 2 → ℤ =>
      |((x 1 : ℤ) : ℝ)| / (((x 0 : ℝ)) ^ 2 + ((x 1 : ℝ)) ^ 2) ^ σ := by
  have hk : 2 < 2 * σ - 1 := by linarith
  refine Summable.of_nonneg_of_le (fun x => by positivity) (fun x => ?_)
    (EisensteinSeries.summable_one_div_norm_rpow hk)
  by_cases hx : x = 0
  · subst hx; simp; exact Real.rpow_nonneg le_rfl _
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  set p : ℝ := ((x 0 : ℝ)) ^ 2 + ((x 1 : ℝ)) ^ 2 with hp_def
  have hsq : ‖x‖ ≤ Real.sqrt p := sup_norm_le_sqrt x
  have hp : 0 < p := by
    have := lt_of_lt_of_le hn hsq
    exact Real.sqrt_pos.mp this
  calc |((x 1 : ℤ) : ℝ)| / p ^ σ ≤ p ^ ((1 : ℝ) / 2 - σ) := by
        have h := cm_term_le' (x 0 : ℝ) (x 1 : ℝ) σ hp.ne'
        simpa [hp_def] using h
    _ = (Real.sqrt p) ^ (-(2 * σ - 1)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hp.le]; congr 1; ring
    _ ≤ ‖x‖ ^ (-(2 * σ - 1)) := by
        first
        | exact Real.rpow_le_rpow_of_nonpos hn hsq (by linarith)
        | exact Real.rpow_le_rpow_of_exponent_nonpos' hn hsq (by linarith)
where
  cm_term_le' (x y σ : ℝ) (h : x ^ 2 + y ^ 2 ≠ 0) :
      |y| / (x ^ 2 + y ^ 2) ^ σ ≤ (x ^ 2 + y ^ 2) ^ ((1 : ℝ) / 2 - σ) := by
    have hp : 0 < x ^ 2 + y ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h)
    have hy : |y| ≤ (x ^ 2 + y ^ 2) ^ ((1 : ℝ) / 2) := by
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg x])
    rw [Real.rpow_sub hp, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hy (inv_nonneg.mpr (by positivity))
