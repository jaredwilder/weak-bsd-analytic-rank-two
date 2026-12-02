
/- /solve#3 step 17 (/jspace): WALL B SUMMABILITY - the normalized lattice sum latF converges absolutely for
   Re s > 3/2, from the unshifted s15 bound. -/
theorem latF_summable {s : ℂ} (hs : 3 / 2 < s.re) : Summable (latF s) := by
  have h15 := cm_summable_shifted (a := 0) (b := 0) (by norm_num) (by norm_num) hs
  have h2 := ((finTwoArrowEquiv ℤ).symm.summable_iff.mpr h15).comp_injective Prod.swap_injective
  refine Summable.of_norm_bounded h2 (fun ab => ?_)
  simp only [Function.comp_apply, Prod.fst_swap, Prod.snd_swap, finTwoArrowEquiv_symm_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, add_zero]
  unfold latF
  split_ifs with hN
  · have hA : ab.1 ≠ 0 := by
      intro h0; unfold Normd at hN; rw [h0] at hN; simp at hN
    have hpos : (0 : ℝ) < (ab.1 : ℝ) ^ 2 + (ab.2 : ℝ) ^ 2 := by
      have : (0 : ℝ) < (ab.1 : ℝ) ^ 2 := by positivity
      nlinarith [sq_nonneg (ab.2 : ℝ)]
    have hc : (((ab.1 ^ 2 + ab.2 ^ 2 : ℤ)) : ℂ) = (((ab.1 : ℝ) ^ 2 + (ab.2 : ℝ) ^ 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [hc, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hpos, Complex.norm_intCast]
    rw [add_comm ((ab.2 : ℝ) ^ 2)]
  · simp only [norm_zero]
    positivity

#print axioms latF_summable
