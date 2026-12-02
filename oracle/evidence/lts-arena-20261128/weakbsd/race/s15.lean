import FormalConjectures.Millennium.BSD
/-! /solve step 9 (/jspace): the SHIFTED lattice summability (the non-degenerate case, e.g. b = 1/4 for
y² = x³ - x): for |a|,|b| ≤ 1/2 and σ > 3/2, Σ |m+b| / ((n+a)²+(m+b)²)^σ converges. -/

lemma sup_norm_le_two_sqrt {a b : ℝ} (ha : |a| ≤ 1 / 2) (hb : |b| ≤ 1 / 2) (x : Fin 2 → ℤ) :
    ‖x‖ ≤ 2 * Real.sqrt (((x 0 : ℝ) + a) ^ 2 + ((x 1 : ℝ) + b) ^ 2) := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr (fun i => ?_)
  rw [Int.norm_eq_abs]
  have key : ∀ (k : ℤ) (c : ℝ), |c| ≤ 1 / 2 → |(k : ℝ)| ≤ 2 * |(k : ℝ) + c| := by
    intro k c hc
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
      have := abs_sub_abs_le_abs_sub (k : ℝ) (-c)
      rw [sub_neg_eq_add, abs_neg] at this
      linarith
  have s0 : |((x 0 : ℝ) + a)| ≤ Real.sqrt (((x 0 : ℝ) + a) ^ 2 + ((x 1 : ℝ) + b) ^ 2) :=
    Real.abs_le_sqrt (by nlinarith [sq_nonneg ((x 1 : ℝ) + b)])
  have s1 : |((x 1 : ℝ) + b)| ≤ Real.sqrt (((x 0 : ℝ) + a) ^ 2 + ((x 1 : ℝ) + b) ^ 2) :=
    Real.abs_le_sqrt (by nlinarith [sq_nonneg ((x 0 : ℝ) + a)])
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue]; have := key (x 0) a ha; push_cast at this ⊢; linarith
  · simp only [Fin.mk_one, Fin.isValue]; have := key (x 1) b hb; push_cast at this ⊢; linarith

theorem cm_summable_shifted {a b σ : ℝ} (ha : |a| ≤ 1 / 2) (hb : |b| ≤ 1 / 2) (hσ : 3 / 2 < σ) :
    Summable fun x : Fin 2 → ℤ =>
      |(x 1 : ℝ) + b| / (((x 0 : ℝ) + a) ^ 2 + ((x 1 : ℝ) + b) ^ 2) ^ σ := by
  have hk : 2 < 2 * σ - 1 := by linarith
  refine Summable.of_norm_bounded_eventually
    ((EisensteinSeries.summable_one_div_norm_rpow hk).mul_left (2 ^ (2 * σ - 1))) ?_
  have hfin : ({0} : Set (Fin 2 → ℤ)).Finite := Set.finite_singleton 0
  filter_upwards [hfin.compl_mem_cofinite] with x hx
  have hx0 : x ≠ 0 := by simpa using hx
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  set p : ℝ := ((x 0 : ℝ) + a) ^ 2 + ((x 1 : ℝ) + b) ^ 2 with hp_def
  have hsq : ‖x‖ ≤ 2 * Real.sqrt p := sup_norm_le_two_sqrt ha hb x
  have hp : 0 < p := by
    have : 0 < Real.sqrt p := by linarith
    exact Real.sqrt_pos.mp this
  have hy : |(x 1 : ℝ) + b| ≤ Real.sqrt p := Real.abs_le_sqrt (by nlinarith [sq_nonneg ((x 0 : ℝ) + a)])
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc |(x 1 : ℝ) + b| / p ^ σ ≤ Real.sqrt p / p ^ σ :=
        div_le_div_of_nonneg_right hy (by positivity)
    _ = (Real.sqrt p) ^ (-(2 * σ - 1)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hp.le, div_eq_mul_inv, ← Real.rpow_neg hp.le,
          ← Real.rpow_add hp]; congr 1; ring
    _ ≤ (‖x‖ / 2) ^ (-(2 * σ - 1)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
    _ = 2 ^ (2 * σ - 1) * ‖x‖ ^ (-(2 * σ - 1)) := by
        rw [Real.div_rpow hn.le (by norm_num), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
        field_simp
