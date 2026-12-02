import FormalConjectures.Millennium.BSD
/-! /solve step 7 (/jspace): Mellin of the CM kernel = π^{-s} Γ(s) × lattice Dirichlet series (given absolute
convergence of the coefficient series). -/
open HurwitzZeta

theorem cmKernel_mellin (a b : ℝ) {s : ℂ} (hs : 0 < s.re)
    (hsum : Summable fun nm : ℤ × ℤ =>
      ‖((nm.2 + b : ℝ) : ℂ)‖ / ((nm.1 + a) ^ 2 + (nm.2 + b) ^ 2 : ℝ) ^ s.re) :
    HasSum (fun nm : ℤ × ℤ => (Real.pi : ℂ) ^ (-s) * Complex.Gamma s * ((nm.2 + b : ℝ) : ℂ) /
        (((nm.1 + a) ^ 2 + (nm.2 + b) ^ 2 : ℝ) : ℂ) ^ s)
      (mellin (fun t : ℝ => ((evenKernel (a : UnitAddCircle) t * oddKernel (b : UnitAddCircle) t : ℝ) : ℂ)) s) := by
  refine hasSum_mellin_pi_mul₀ (fun _ => by positivity) hs (fun t ht => ?_) hsum
  have h := (cmKernel_hasSum_lattice' a b ht)
  convert h using 1
  funext nm
  split_ifs with h0
  · have hb : (nm.2 : ℝ) + b = 0 := by nlinarith [sq_nonneg ((nm.1 : ℝ) + a), sq_nonneg ((nm.2 : ℝ) + b)]
    simp [hb]
  · push_cast; simp only [mul_add, add_mul, Complex.exp_add]; ring
where
  cmKernel_hasSum_lattice' (a b : ℝ) {t : ℝ} (ht : 0 < t) :
      HasSum (fun nm : ℤ × ℤ => (((Real.exp (-Real.pi * (nm.1 + a) ^ 2 * t) *
          ((nm.2 + b) * Real.exp (-Real.pi * (nm.2 + b) ^ 2 * t))) : ℝ) : ℂ))
        ((evenKernel (a : UnitAddCircle) t * oddKernel (b : UnitAddCircle) t : ℝ) : ℂ) := by
    have hE := hasSum_int_evenKernel a ht
    have hO := hasSum_int_oddKernel b ht
    have sE := summable_abs_iff.mpr hE.summable
    have sO := summable_abs_iff.mpr hO.summable
    exact Complex.hasSum_ofReal.mpr (hE.mul hO (summable_mul_of_summable_norm (f := fun n : ℤ => Real.exp (-Real.pi * (n + a) ^ 2 * t))
      (g := fun m : ℤ => (m + b) * Real.exp (-Real.pi * (m + b) ^ 2 * t)) sE sO))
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

/-- UNCONDITIONAL at the base shift: for Re s > 3/2 the Mellin transform of the weight-2 CM kernel is
π^{-s} Γ(s) times the lattice Dirichlet series - no summability hypothesis left. -/
theorem cmKernel_mellin_unshifted {s : ℂ} (hs : 3 / 2 < s.re) :
    HasSum (fun nm : ℤ × ℤ => (Real.pi : ℂ) ^ (-s) * Complex.Gamma s * ((nm.2 + (0 : ℝ) : ℝ) : ℂ) /
        (((nm.1 + (0 : ℝ)) ^ 2 + (nm.2 + (0 : ℝ)) ^ 2 : ℝ) : ℂ) ^ s)
      (mellin (fun t : ℝ => ((HurwitzZeta.evenKernel ((0 : ℝ) : UnitAddCircle) t *
        HurwitzZeta.oddKernel ((0 : ℝ) : UnitAddCircle) t : ℝ) : ℂ)) s) := by
  refine cmKernel_mellin 0 0 (by linarith) ?_
  have h := cm_summable_unshifted hs
  have h2 := (finTwoArrowEquiv ℤ).symm.summable_iff.mpr h
  refine h2.congr (fun nm => ?_)
  simp [finTwoArrowEquiv, Complex.norm_real]
