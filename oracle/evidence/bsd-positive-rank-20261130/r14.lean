import Mathlib
open Real MeasureTheory Set

/-! /solve step 8 (/thinkbigger): THE KERNEL CERTIFICATE FOR W1', first ingredient. The tail of
T_n = Σ a_k ∫₁^∞ e^{-c k x} log x dx is controlled termwise: 0 ≤ ∫₁^∞ e^{-a x} log x dx ≤ e^{-a}/a². -/

theorem exp_log_tail_le {a : ℝ} (ha : 0 < a) :
    ∫ x in Ioi (1 : ℝ), exp (-(a * x)) * Real.log x ≤ exp (-a) / a ^ 2 := by
  -- log x ≤ x - 1, and ∫₁^∞ e^{-ax}(x-1) dx = e^{-a} ∫₀^∞ e^{-au} u du = e^{-a}/a²
  have hG : ∫ u in Ioi (0 : ℝ), u ^ ((2 : ℝ) - 1) * exp (-(a * u)) = (1 / a) ^ (2 : ℝ) * Gamma 2 :=
    integral_rpow_mul_exp_neg_mul_Ioi (by norm_num) ha
  have hint0 : IntegrableOn (fun u : ℝ => u ^ ((2 : ℝ) - 1) * exp (-(a * u))) (Ioi 0) := by
    have := Real.GammaIntegral_convergent (s := 2) (by norm_num)
    exact (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 1) (by norm_num) (by norm_num) ha).congr_fun
      (fun u hu => by rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]; simp) measurableSet_Ioi
  -- shift u = x - 1
  have hshift : ∫ x in Ioi (1 : ℝ), exp (-(a * x)) * (x - 1) =
      exp (-a) * ∫ u in Ioi (0 : ℝ), u ^ ((2 : ℝ) - 1) * exp (-(a * u)) := by
    rw [← integral_const_mul]
    rw [show Ioi (1 : ℝ) = (fun u => u + 1) '' Ioi 0 by
      ext x; simp only [mem_Ioi, mem_image]; constructor
      · intro hx; exact ⟨x - 1, by linarith, by ring⟩
      · rintro ⟨u, hu, rfl⟩; linarith]
    rw [MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (f := fun u : ℝ => u + 1) (f' := fun _ => (1 : ℝ))
      (fun u _ => by simpa using ((hasDerivAt_id u).add_const (1 : ℝ)).hasDerivWithinAt) (add_left_injective 1).injOn]
    refine setIntegral_congr_fun measurableSet_Ioi (fun u hu => ?_)
    have hu0 : (0 : ℝ) ≤ u := le_of_lt hu
    simp only [abs_one, one_smul, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
    rw [show -(a * (u + 1)) = -(a * u) + -a by ring, exp_add]
    ring
  have hmono : ∫ x in Ioi (1 : ℝ), exp (-(a * x)) * Real.log x ≤
      ∫ x in Ioi (1 : ℝ), exp (-(a * x)) * (x - 1) := by
    have hx : IntegrableOn (fun x : ℝ => x ^ (1 : ℝ) * exp (-a * x ^ (1 : ℝ))) (Ioi 0) :=
      integrableOn_rpow_mul_exp_neg_mul_rpow (by norm_num) (by norm_num) ha
    have hx1 : IntegrableOn (fun x : ℝ => x * exp (-(a * x))) (Ioi 1) := by
      refine (hx.mono_set (Ioi_subset_Ioi zero_le_one)).congr_fun (fun x _ => ?_) measurableSet_Ioi
      simp [Real.rpow_one, neg_mul]
    have hg : IntegrableOn (fun x : ℝ => exp (-(a * x)) * (x - 1)) (Ioi 1) := by
      refine Integrable.mono' hx1 ((continuous_exp.comp (continuous_const.mul continuous_id).neg).mul
        (continuous_id.sub continuous_const)).aestronglyMeasurable ?_
      refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall (fun x (hx : 1 < x) => ?_))
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (exp_pos _).le (by linarith))]
      nlinarith [exp_pos (-(a * x))]
    refine integral_mono_of_nonneg ?_ hg ?_
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall (fun x (hx : 1 < x) => ?_))
      exact mul_nonneg (exp_pos _).le (Real.log_nonneg hx.le)
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall (fun x (hx : 1 < x) => ?_))
      exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by linarith)) (exp_pos _).le
  rw [hshift, hG] at hmono
  simpa [Real.Gamma_two, div_eq_mul_inv, Real.rpow_two, inv_pow, mul_comm] using hmono

/-- /solve step 9: THE W1' INTERCHANGE (frozen open lemma of the kernel certificate). For a q-series kernel
F(x) = Σ a_k e^{-c k x} with |a_k| ≤ k, the tail integral is the termwise sum, so T_n is a convergent series of
terms each bounded by exp_log_tail_le. -/
theorem tail_integral_tsum {a : ℕ → ℝ} {c : ℝ} (hc : 0 < c) (ha : ∀ k, |a k| ≤ k) :
    ∫ x in Ioi (1 : ℝ), Real.log x * ∑' k : ℕ, a k * exp (-(c * k * x)) =
      ∑' k : ℕ, a k * ∫ x in Ioi (1 : ℝ), exp (-((c * k) * x)) * Real.log x := by
  sorry
