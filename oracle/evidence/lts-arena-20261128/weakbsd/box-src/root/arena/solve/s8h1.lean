import Mathlib
/- kbk process round 2: the first 36a1 (y^2 = x^3 + 1) analytic piece - the HEXAGONAL lattice
   Q = x^2 + xy + y^2 is summable exactly like the square one, since Q >= (x^2+y^2)/2. -/
lemma norm_le_sqrt_sumsq (v : Fin 2 → ℤ) :
    ‖v‖ ≤ Real.sqrt (((v 0 : ℝ)) ^ 2 + ((v 1 : ℝ)) ^ 2) := by
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
  rw [Int.norm_eq_abs]
  match i with
  | 0 => exact Real.abs_le_sqrt (by nlinarith [sq_nonneg ((v 1 : ℝ))])
  | 1 => exact Real.abs_le_sqrt (by nlinarith [sq_nonneg ((v 0 : ℝ))])

open EisensteinSeries in
theorem hex_lattice_summable {σ : ℝ} (hσ : 3 / 2 < σ) :
    Summable fun v : Fin 2 → ℤ => |(v 0 : ℝ)| /
      (((v 0 : ℝ)) ^ 2 + (v 0 : ℝ) * (v 1 : ℝ) + ((v 1 : ℝ)) ^ 2) ^ σ := by
  have hk : 2 < 2 * σ - 1 := by linarith
  refine Summable.of_nonneg_of_le (fun v => ?_) (fun v => ?_)
    ((summable_one_div_norm_rpow hk).mul_left ((2 : ℝ) ^ σ))
  · have : 0 ≤ ((v 0 : ℝ)) ^ 2 + (v 0 : ℝ) * (v 1 : ℝ) + ((v 1 : ℝ)) ^ 2 := by
      nlinarith [sq_nonneg ((v 0 : ℝ) + (v 1 : ℝ)), sq_nonneg (v 0 : ℝ), sq_nonneg (v 1 : ℝ)]
    positivity
  set Q := ((v 0 : ℝ)) ^ 2 + (v 0 : ℝ) * (v 1 : ℝ) + ((v 1 : ℝ)) ^ 2
  by_cases hv : v = 0
  · subst hv; simp [Q, Real.zero_rpow (by linarith : σ ≠ 0)]
    positivity
  · have hN : 0 < ‖v‖ := norm_pos_iff.2 hv
    have hsq := norm_le_sqrt_sumsq v
    have hS : ‖v‖ ^ 2 ≤ ((v 0 : ℝ)) ^ 2 + ((v 1 : ℝ)) ^ 2 := by
      have := pow_le_pow_left₀ hN.le hsq 2
      rwa [Real.sq_sqrt (by positivity)] at this
    have hQ : ‖v‖ ^ 2 / 2 ≤ Q := by
      nlinarith [sq_nonneg ((v 0 : ℝ) + (v 1 : ℝ))]
    have h0 : |(v 0 : ℝ)| ≤ ‖v‖ := by
      have := norm_le_pi_norm v 0
      rwa [Int.norm_eq_abs] at this
    have hpos : 0 < ‖v‖ ^ 2 / 2 := by positivity
    have hQσ : (‖v‖ ^ 2 / 2) ^ σ ≤ Q ^ σ :=
      Real.rpow_le_rpow hpos.le hQ (by linarith)
    have hsplit : (‖v‖ ^ 2 / 2) ^ σ = ‖v‖ ^ (2 * σ) / (2 : ℝ) ^ σ := by
      rw [Real.div_rpow (by positivity) (by norm_num), show ‖v‖ ^ (2 * σ) = (‖v‖ ^ (2 : ℝ)) ^ σ by
        rw [← Real.rpow_mul hN.le]]
      norm_cast
    have h2 : 0 < (2 : ℝ) ^ σ := by positivity
    calc |(v 0 : ℝ)| / Q ^ σ ≤ ‖v‖ / (‖v‖ ^ 2 / 2) ^ σ :=
          div_le_div₀ hN.le h0 (by positivity) hQσ
      _ = (2 : ℝ) ^ σ * ‖v‖ ^ (-(2 * σ - 1)) := by
          rw [hsplit, show -(2 * σ - 1) = 1 - 2 * σ by ring, Real.rpow_sub hN, Real.rpow_one]
          field_simp
#print axioms hex_lattice_summable
