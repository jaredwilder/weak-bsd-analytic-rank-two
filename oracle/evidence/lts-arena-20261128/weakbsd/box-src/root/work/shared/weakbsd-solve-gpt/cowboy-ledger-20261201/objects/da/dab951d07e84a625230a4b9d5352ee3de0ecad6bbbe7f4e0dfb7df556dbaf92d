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

theorem integrableOn_exp_log {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun x : ℝ => exp (-(a * x)) * Real.log x) (Ioi 1) := by
  have hx : IntegrableOn (fun x : ℝ => x ^ (1 : ℝ) * exp (-a * x ^ (1 : ℝ))) (Ioi 0) :=
    integrableOn_rpow_mul_exp_neg_mul_rpow (by norm_num) (by norm_num) ha
  have hx1 : IntegrableOn (fun x : ℝ => x * exp (-(a * x))) (Ioi 1) := by
    refine (hx.mono_set (Ioi_subset_Ioi zero_le_one)).congr_fun (fun x _ => ?_) measurableSet_Ioi
    simp [Real.rpow_one, neg_mul]
  refine Integrable.mono' hx1 ?_ ?_
  · exact ((continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn.mul
      (Real.continuousOn_log.mono (fun x (hx : 1 < x) => by simp; linarith))).aestronglyMeasurable
      measurableSet_Ioi
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall (fun x (hx : 1 < x) => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (exp_pos _).le (Real.log_nonneg hx.le))]
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < x)
    nlinarith [exp_pos (-(a * x))]

theorem tail_integral_tsum' {a : ℕ → ℝ} {c : ℝ} (hc : 0 < c) (ha : ∀ k, |a k| ≤ k) :
    ∫ x in Ioi (1 : ℝ), Real.log x * ∑' k : ℕ, a k * exp (-(c * k * x)) =
      ∑' k : ℕ, a k * ∫ x in Ioi (1 : ℝ), exp (-((c * k) * x)) * Real.log x := by
  have ha0 : a 0 = 0 := by simpa using ha 0
  set G : ℕ → ℝ → ℝ := fun k x => a k * (exp (-((c * k) * x)) * Real.log x) with hGdef
  have hGint : ∀ k, Integrable (G k) (volume.restrict (Ioi 1)) := by
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [G, ha0]
    · exact (integrableOn_exp_log (by positivity : 0 < c * k)).const_mul (a k)
  have hbound : ∀ k, ∫ x in Ioi (1 : ℝ), ‖G k x‖ ≤ exp (-c * k) / c ^ 2 := by
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [G, ha0]; positivity
    · have hck : 0 < c * k := by positivity
      have hnn : ∀ x ∈ Ioi (1 : ℝ), ‖G k x‖ = |a k| * (exp (-((c * k) * x)) * Real.log x) := by
        intro x hx
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (exp_pos _).le (Real.log_nonneg (le_of_lt hx)))]
      rw [setIntegral_congr_fun measurableSet_Ioi hnn, integral_const_mul]
      have ht := exp_log_tail_le hck
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      calc |a k| * ∫ x in Ioi (1 : ℝ), exp (-((c * k) * x)) * Real.log x
          ≤ k * (exp (-(c * k)) / (c * k) ^ 2) := by
            apply mul_le_mul (ha k) ht (setIntegral_nonneg measurableSet_Ioi (fun x hx =>
              mul_nonneg (exp_pos _).le (Real.log_nonneg (le_of_lt hx)))) (by positivity)
        _ ≤ exp (-c * k) / c ^ 2 := by
            rw [show -(c * k) = -c * k by ring]
            have hkpos : (0 : ℝ) < k := by linarith
            have heq : (k : ℝ) * (exp (-c * k) / (c * k) ^ 2) = exp (-c * k) / c ^ 2 / k := by
              field_simp
            rw [heq]
            exact div_le_self (by positivity) hk1
  have hsum : Summable (fun k => ∫ x in Ioi (1 : ℝ), ‖G k x‖) := by
    refine Summable.of_nonneg_of_le (fun k => integral_nonneg (fun x => norm_nonneg _)) hbound ?_
    have hg : Summable (fun k : ℕ => exp (-c) ^ k) :=
      summable_geometric_of_lt_one (exp_pos _).le (exp_lt_one_iff.mpr (by linarith))
    refine (hg.div_const (c ^ 2)).congr (fun k => ?_)
    rw [← Real.exp_nat_mul]; ring_nf
  have hpt : ∀ x, Real.log x * ∑' k : ℕ, a k * exp (-(c * k * x)) = ∑' k, G k x := by
    intro x
    rw [← tsum_mul_left]
    congr 1; ext k; simp only [G]; ring_nf
  simp_rw [hpt]
  rw [← integral_tsum_of_summable_integral_norm hGint hsum]
  congr 1; ext k
  simp only [G]
  rw [integral_const_mul]

/-- /solve step 11 (/impossible): THE HEAD-AND-TAIL CERTIFICATE FOR W1'. The tail integral of a q-series kernel
with |a_k| ≤ k is within Σ_{k ≥ K} e^{-ck}/c² of its first K terms; so T ≠ 0 is certified by a finite head
sum beating an explicit geometric tail. -/
theorem tail_integral_head_bound {a : ℕ → ℝ} {c : ℝ} (hc : 0 < c) (ha : ∀ k, |a k| ≤ k) (K : ℕ) :
    |(∫ x in Ioi (1 : ℝ), Real.log x * ∑' k : ℕ, a k * exp (-(c * k * x))) -
      ∑ k ∈ Finset.range K, a k * ∫ x in Ioi (1 : ℝ), exp (-((c * k) * x)) * Real.log x| ≤
      ∑' k : ℕ, exp (-c * (k + K : ℕ)) / c ^ 2 := by
  rw [tail_integral_tsum' hc ha]
  set b : ℕ → ℝ := fun k => a k * ∫ x in Ioi (1 : ℝ), exp (-((c * k) * x)) * Real.log x with hb
  have hbk : ∀ k, |b k| ≤ exp (-c * k) / c ^ 2 := by
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have : a 0 = 0 := by simpa using ha 0
      simp [b, this]; positivity
    · have hck : 0 < c * k := by positivity
      have hI0 : 0 ≤ ∫ x in Ioi (1 : ℝ), exp (-((c * k) * x)) * Real.log x :=
        setIntegral_nonneg measurableSet_Ioi (fun x hx => mul_nonneg (exp_pos _).le (Real.log_nonneg (le_of_lt hx)))
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      simp only [b]
      rw [abs_mul, abs_of_nonneg hI0]
      calc |a k| * ∫ x in Ioi (1 : ℝ), exp (-((c * k) * x)) * Real.log x
          ≤ k * (exp (-(c * k)) / (c * k) ^ 2) := mul_le_mul (ha k) (exp_log_tail_le hck) hI0 (by positivity)
        _ ≤ exp (-c * k) / c ^ 2 := by
            rw [show -(c * k) = -c * k by ring]
            have hkpos : (0 : ℝ) < k := by linarith
            have heq : (k : ℝ) * (exp (-c * k) / (c * k) ^ 2) = exp (-c * k) / c ^ 2 / k := by field_simp
            rw [heq]; exact div_le_self (by positivity) hk1
  have hg : Summable (fun k : ℕ => exp (-c * k) / c ^ 2) := by
    have := (summable_geometric_of_lt_one (exp_pos (-c)).le (exp_lt_one_iff.mpr (by linarith))).div_const (c ^ 2)
    refine this.congr (fun k => ?_)
    rw [← Real.exp_nat_mul]; ring_nf
  have hbs : Summable b := Summable.of_norm_bounded hg (fun k => by simpa [Real.norm_eq_abs] using hbk k)
  rw [← hbs.sum_add_tsum_nat_add K, add_sub_cancel_left]
  have hgs : Summable (fun k : ℕ => exp (-c * (k + K : ℕ)) / c ^ 2) := by
    have := (summable_nat_add_iff K).mpr hg
    exact this.congr (fun k => by push_cast; ring_nf)
  calc |∑' k, b (k + K)| ≤ ∑' k, |b (k + K)| :=
        by simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (f := fun k => b (k + K)) (by simpa [Real.norm_eq_abs] using (summable_nat_add_iff K).mpr hbs.abs)
    _ ≤ ∑' k : ℕ, exp (-c * (k + K : ℕ)) / c ^ 2 :=
        Summable.tsum_le_tsum (fun k => hbk (k + K)) ((summable_nat_add_iff K).mpr hbs.abs) hgs
