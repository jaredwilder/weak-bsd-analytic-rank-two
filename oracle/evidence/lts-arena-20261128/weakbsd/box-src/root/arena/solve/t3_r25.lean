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

/-! /solve step 12 (/thinkbigger): THE REFINABLE BRACKET for the head integrals of T_n. On any [u,v] ⊂ [1,∞):
log u · ∫_u^v e^{-ax} ≤ ∫_u^v e^{-ax} log x dx ≤ log v · ∫_u^v e^{-ax}. A mesh makes the kernel certificate for
T_n ≠ 0 as tight as needed, using only exp integrals and log at mesh points. -/

theorem bracket_exp_log {a u v : ℝ} (hu : 1 ≤ u) (huv : u ≤ v) :
    Real.log u * (∫ x in u..v, exp (-(a * x))) ≤ ∫ x in u..v, exp (-(a * x)) * Real.log x ∧
    ∫ x in u..v, exp (-(a * x)) * Real.log x ≤ Real.log v * (∫ x in u..v, exp (-(a * x))) := by
  have hcont : ContinuousOn (fun x => exp (-(a * x)) * Real.log x) (uIcc u v) :=
    (by fun_prop : Continuous fun x => exp (-(a * x))).continuousOn.mul
      (Real.continuousOn_log.mono (fun x hx => by
        rw [uIcc_of_le huv] at hx; simp; linarith [hx.1]))
  have hI : IntervalIntegrable (fun x => exp (-(a * x)) * Real.log x) volume u v := hcont.intervalIntegrable
  have hE : IntervalIntegrable (fun x => exp (-(a * x))) volume u v :=
    (by fun_prop : Continuous fun x => exp (-(a * x))).intervalIntegrable u v
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  constructor
  · refine intervalIntegral.integral_mono_on huv (hE.const_mul _) hI (fun x hx => ?_)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) hx.1) (exp_pos _).le
  · refine intervalIntegral.integral_mono_on huv hI (hE.const_mul _) (fun x hx => ?_)
    rw [mul_comm (Real.log v)]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith [hx.1]) hx.2) (exp_pos _).le

/-! /solve step 13 (/kbk rapid r1): the closed form the mesh certificate needs:
∫_u^v e^{-ax} dx = (e^{-au} - e^{-av})/a. With bracket_exp_log (t3_r17) every head term of T_n is bounded
by exp at mesh points times log at mesh points. -/

theorem integral_exp_neg_mul (a u v : ℝ) (ha : a ≠ 0) :
    ∫ x in u..v, exp (-(a * x)) = (exp (-(a * u)) - exp (-(a * v))) / a := by
  have h := intervalIntegral.integral_comp_mul_left (fun y => exp y) (c := -a) (a := u) (b := v) (neg_ne_zero.mpr ha)
  have h2 : (fun x => exp (-(a * x))) = fun x => exp (-a * x) := by ext x; ring_nf
  rw [h2, h, integral_exp]
  simp only [smul_eq_mul, neg_mul, mul_neg]
  field_simp
  ring
open intervalIntegral

/-- /solve step 14: THE MESH LOWER BOUND, general. For any increasing mesh u 0 = 1 ≤ u 1 ≤ … ≤ u M, the
mesh sum Σ log(u i)·(e^{-a u i} - e^{-a u (i+1)})/a is a lower bound for ∫₁^∞ e^{-ax} log x. -/
theorem mesh_lower_bound {a : ℝ} (ha : 0 < a) (u : ℕ → ℝ) (hu0 : u 0 = 1) (hmono : Monotone u) (M : ℕ) :
    ∑ i ∈ Finset.range M, Real.log (u i) * ((exp (-(a * u i)) - exp (-(a * u (i + 1)))) / a) ≤
      ∫ x in Ioi (1 : ℝ), exp (-(a * x)) * Real.log x := by
  have hu1 : ∀ i, 1 ≤ u i := fun i => hu0 ▸ hmono (Nat.zero_le i)
  have hf : ∀ i, IntervalIntegrable (fun x => exp (-(a * x)) * Real.log x) MeasureTheory.volume (u i) (u (i + 1)) := by
    intro i
    refine (ContinuousOn.intervalIntegrable ?_)
    refine (by fun_prop : Continuous fun x => exp (-(a * x))).continuousOn.mul
      (Real.continuousOn_log.mono (fun x hx => ?_))
    rw [uIcc_of_le (hmono (Nat.le_succ i))] at hx
    simp; linarith [hx.1, hu1 i]
  calc ∑ i ∈ Finset.range M, Real.log (u i) * ((exp (-(a * u i)) - exp (-(a * u (i + 1)))) / a)
      ≤ ∑ i ∈ Finset.range M, ∫ x in (u i)..(u (i + 1)), exp (-(a * x)) * Real.log x := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        rw [← integral_exp_neg_mul a (u i) (u (i + 1)) ha.ne']
        exact (bracket_exp_log (hu1 i) (hmono (Nat.le_succ i))).1
    _ = ∫ x in (u 0)..(u M), exp (-(a * x)) * Real.log x :=
        intervalIntegral.sum_integral_adjacent_intervals (fun i _ => hf i)
    _ ≤ ∫ x in Ioi (1 : ℝ), exp (-(a * x)) * Real.log x := by
        rw [hu0, intervalIntegral.integral_of_le (hu0 ▸ hmono (Nat.zero_le M))]
        refine MeasureTheory.setIntegral_mono_set (integrableOn_exp_log ha) ?_ ?_
        · refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioi).mpr
            (Filter.Eventually.of_forall (fun x (hx : 1 < x) => ?_))
          exact mul_nonneg (exp_pos _).le (Real.log_nonneg hx.le)
        · exact Filter.Eventually.of_forall (fun x hx => hx.1)

/-- /solve step 16: THE TAIL BEYOND X, explicit (halving trick on t3_r13). -/
theorem tail_beyond_le {a X : ℝ} (ha : 0 < a) (hX : 1 ≤ X) :
    ∫ x in Ioi X, exp (-(a * x)) * Real.log x ≤ exp (-(a * X) / 2) * (exp (-(a / 2)) / (a / 2) ^ 2) := by
  have ha2 : 0 < a / 2 := by linarith
  have hint2 := integrableOn_exp_log ha2
  have hsub : Ioi X ⊆ Ioi (1 : ℝ) := fun x (hx : X < x) => lt_of_le_of_lt hX hx
  calc ∫ x in Ioi X, exp (-(a * x)) * Real.log x
      ≤ ∫ x in Ioi X, exp (-(a * X) / 2) * (exp (-(a / 2 * x)) * Real.log x) := by
        refine MeasureTheory.setIntegral_mono_on ((integrableOn_exp_log ha).mono_set hsub)
          ((hint2.mono_set hsub).const_mul _) measurableSet_Ioi (fun x (hx : X < x) => ?_)
        have hl : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
        rw [← mul_assoc, ← exp_add]
        apply mul_le_mul_of_nonneg_right _ hl
        apply exp_le_exp.mpr
        nlinarith
    _ = exp (-(a * X) / 2) * ∫ x in Ioi X, exp (-(a / 2 * x)) * Real.log x := integral_const_mul _ _
    _ ≤ exp (-(a * X) / 2) * ∫ x in Ioi (1 : ℝ), exp (-(a / 2 * x)) * Real.log x := by
        apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
        refine MeasureTheory.setIntegral_mono_set hint2 ?_ (Filter.Eventually.of_forall hsub)
        refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioi).mpr
          (Filter.Eventually.of_forall (fun x (hx : 1 < x) => ?_))
        exact mul_nonneg (exp_pos _).le (Real.log_nonneg hx.le)
    _ ≤ exp (-(a * X) / 2) * (exp (-(a / 2)) / (a / 2) ^ 2) :=
        mul_le_mul_of_nonneg_left (exp_log_tail_le ha2) (exp_pos _).le

/-- THE MESH UPPER BOUND, general: ∫₁^∞ e^{-ax} log x ≤ mesh upper sum + explicit tail beyond u M. -/
theorem mesh_upper_bound {a : ℝ} (ha : 0 < a) (u : ℕ → ℝ) (hu0 : u 0 = 1) (hmono : Monotone u) (M : ℕ) :
    ∫ x in Ioi (1 : ℝ), exp (-(a * x)) * Real.log x ≤
      ∑ i ∈ Finset.range M, Real.log (u (i + 1)) * ((exp (-(a * u i)) - exp (-(a * u (i + 1)))) / a) +
        exp (-(a * u M) / 2) * (exp (-(a / 2)) / (a / 2) ^ 2) := by
  have hu1 : ∀ i, 1 ≤ u i := fun i => hu0 ▸ hmono (Nat.zero_le i)
  have hf : ∀ i, IntervalIntegrable (fun x => exp (-(a * x)) * Real.log x) MeasureTheory.volume (u i) (u (i + 1)) := by
    intro i
    refine (ContinuousOn.intervalIntegrable ?_)
    refine (by fun_prop : Continuous fun x => exp (-(a * x))).continuousOn.mul
      (Real.continuousOn_log.mono (fun x hx => ?_))
    rw [uIcc_of_le (hmono (Nat.le_succ i))] at hx
    simp; linarith [hx.1, hu1 i]
  have hI := integrableOn_exp_log ha
  have hsplit : ∫ x in Ioi (1 : ℝ), exp (-(a * x)) * Real.log x =
      (∫ x in (1 : ℝ)..(u M), exp (-(a * x)) * Real.log x) + ∫ x in Ioi (u M), exp (-(a * x)) * Real.log x := by
    rw [intervalIntegral.integral_of_le (hu1 M), ← MeasureTheory.setIntegral_union
      (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi (hI.mono_set Ioc_subset_Ioi_self)
      (hI.mono_set (Ioi_subset_Ioi (hu1 M))), Ioc_union_Ioi_eq_Ioi (hu1 M)]
  rw [hsplit]
  apply add_le_add _ (tail_beyond_le ha (hu1 M))
  rw [← hu0, ← intervalIntegral.sum_integral_adjacent_intervals (fun i _ => hf i)]
  refine Finset.sum_le_sum (fun i _ => ?_)
  rw [← integral_exp_neg_mul a (u i) (u (i + 1)) ha.ne']
  exact (bracket_exp_log (hu1 i) (hmono (Nat.le_succ i))).2

/-- /solve step 18: MONOTONE IN a. I(a) = ∫₁^∞ e^{-ax} log x is antitone on (0,∞), so the irrational c = 2π/√N
is replaced by rational brackets c⁻ ≤ c ≤ c⁺ in the certificate: I(c⁺k) ≤ I(ck) ≤ I(c⁻k). -/
theorem exp_log_integral_antitone {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ x in Ioi (1 : ℝ), exp (-(b * x)) * Real.log x ≤ ∫ x in Ioi (1 : ℝ), exp (-(a * x)) * Real.log x := by
  refine MeasureTheory.setIntegral_mono_on (integrableOn_exp_log (lt_of_lt_of_le ha hab))
    (integrableOn_exp_log ha) measurableSet_Ioi (fun x (hx : 1 < x) => ?_)
  apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg hx.le)
  apply exp_le_exp.mpr
  nlinarith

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
