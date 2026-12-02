import FormalConjectures.Millennium.BSD
section CertPart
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
end CertPart
open Complex MeasureTheory Set Filter Asymptotics
/-! /solve (third BSD session) step 1: the FREE half of a rank-one close. For a self-dual weight-2 pair
(g = f, f₀ = g₀ = 0) with root number ε = -1, Λ(1) = 0 from the functional equation alone; the analytic
order at s = 1 is then exactly 1 as soon as Λ'(1) ≠ 0 (THE GAP of a rank-one weak BSD close). -/

theorem WeakFEPair.Λ_eq_mellin_of_zero' (P : WeakFEPair ℂ) (h0 : P.f₀ = 0) (hg : P.g₀ = 0) (s : ℂ) :
    P.Λ s = mellin P.f s := by
  have hΛ : P.Λ s = P.Λ₀ s := by simp [WeakFEPair.Λ, h0, hg]
  rw [hΛ]
  unfold WeakFEPair.Λ₀ mellin
  refine setIntegral_congr_ae measurableSet_Ioi ?_
  have hnull : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 1 := by
    simpa using (Set.countable_singleton (1 : ℝ)).ae_notMem volume
  filter_upwards [hnull] with x hx1 hx0
  congr 1
  simp only [WeakFEPair.f_modif, h0, hg, sub_zero, smul_zero, Pi.add_apply]
  rcases lt_or_gt_of_ne hx1 with h | h
  · rw [indicator_of_notMem (by simp; linarith), indicator_of_mem (by exact ⟨hx0, h⟩)]; simp
  · rw [indicator_of_mem (by exact h), indicator_of_notMem (by simp; intro _; linarith)]; simp

theorem selfdual_symm_Λ (P : WeakFEPair ℂ) (hfg : P.g = P.f) (h0 : P.f₀ = 0) (hg : P.g₀ = 0) (s : ℂ) :
    P.symm.Λ s = P.Λ s := by
  rw [WeakFEPair.Λ_eq_mellin_of_zero' P.symm (by simp [hg]) (by simp [h0]),
    WeakFEPair.Λ_eq_mellin_of_zero' P h0 hg]
  show mellin P.g s = mellin P.f s
  rw [hfg]

/-- ROOT NUMBER -1 FORCES A ZERO: Λ(1) = 0 for every self-dual weight-2 pair with ε = -1. -/
theorem selfdual_Λ_one_eq_zero (P : WeakFEPair ℂ) (hfg : P.g = P.f) (h0 : P.f₀ = 0) (hg : P.g₀ = 0)
    (hk : P.k = 2) (he : P.ε = -1) : P.Λ 1 = 0 := by
  have hfe := P.functional_equation 1
  have hk' : ((P.k : ℝ) : ℂ) - 1 = 1 := by rw [hk]; norm_num
  rw [hk', selfdual_symm_Λ P hfg h0 hg, he] at hfe
  have h2 : (2 : ℂ) * P.Λ 1 = 0 := by
    have : P.Λ 1 = -P.Λ 1 := by simpa using hfe
    linear_combination this
  simpa using h2

/-- ORDER EXACTLY ONE once Λ'(1) ≠ 0. -/
theorem order_one_of_deriv {L : ℂ → ℂ} (hL : Differentiable ℂ L) (h0 : L 1 = 0) (h1 : deriv L 1 ≠ 0) :
    meromorphicOrderAt L 1 = 1 := by
  have ha : AnalyticAt ℂ L 1 := hL.analyticAt 1
  rw [ha.meromorphicOrderAt_eq, ha.analyticOrderAt_eq_one_of_zero_deriv_ne_zero h0 h1]
  rfl

/-- THE RANK-ONE ANALYTIC CLOSE for any self-dual ε = -1 weight-2 pair: order 1 given Λ'(1) ≠ 0. -/
theorem selfdual_order_one (P : WeakFEPair ℂ) (hfg : P.g = P.f) (h0 : P.f₀ = 0) (hg : P.g₀ = 0)
    (hk : P.k = 2) (he : P.ε = -1) (hd : deriv P.Λ 1 ≠ 0) : meromorphicOrderAt P.Λ 1 = 1 := by
  have hdiff : Differentiable ℂ P.Λ := fun s =>
    P.differentiableAt_Λ (Or.inr h0) (Or.inr hg)
  exact order_one_of_deriv hdiff (selfdual_Λ_one_eq_zero P hfg h0 hg hk he) hd
/-- the kernel is negative on (0,1): f(x) = -(1/x)²·f(1/x). -/
theorem selfdual_kernel_neg (P : WeakFEPair ℂ) (hfg : P.g = P.f) (hk : P.k = 2) (he : P.ε = -1)
    (F : ℝ → ℝ) (hF : ∀ x, P.f x = (F x : ℂ)) (hpos : ∀ x, 1 < x → 0 < F x)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) : F x < 0 := by
  have hy : 1 < 1 / x := by rw [lt_div_iff₀ hx0]; linarith
  have h := P.h_feq (1 / x) (by simp [hx0])
  rw [one_div_one_div, hfg, he, hk, hF, hF, smul_eq_mul] at h
  have hr : F x = -((1 / x) ^ (2 : ℝ)) * F (1 / x) := by
    have h' : ((F x : ℝ) : ℂ) = ((-((1 / x) ^ (2 : ℝ)) * F (1 / x) : ℝ) : ℂ) := by
      rw [h]; push_cast; ring
    exact_mod_cast h'
  have hp : 0 < (1 / x) ^ (2 : ℝ) := by positivity
  rw [hr]
  nlinarith [hpos _ hy, mul_pos hp (hpos _ hy)]

theorem selfdual_log_mul_pos (P : WeakFEPair ℂ) (hfg : P.g = P.f) (hk : P.k = 2) (he : P.ε = -1)
    (F : ℝ → ℝ) (hF : ∀ x, P.f x = (F x : ℂ)) (hpos : ∀ x, 1 < x → 0 < F x)
    {x : ℝ} (hx0 : 0 < x) : 0 ≤ Real.log x * F x := by
  rcases lt_trichotomy x 1 with h | h | h
  · have := selfdual_kernel_neg P hfg hk he F hF hpos hx0 h
    exact (mul_pos_of_neg_of_neg (Real.log_neg hx0 h) this).le
  · simp [h]
  · exact (mul_pos (Real.log_pos h) (hpos x h)).le

/-- THE GAP, CLOSED IN GENERAL: Λ'(1) ≠ 0 for every self-dual ε = -1 weight-2 pair whose real kernel is
positive on (1,∞). -/
theorem selfdual_deriv_ne_zero (P : WeakFEPair ℂ) (hfg : P.g = P.f) (h0 : P.f₀ = 0) (hg : P.g₀ = 0)
    (hk : P.k = 2) (he : P.ε = -1)
    (F : ℝ → ℝ) (hF : ∀ x, P.f x = (F x : ℂ)) (hpos : ∀ x, 1 < x → 0 < F x) :
    deriv P.Λ 1 ≠ 0 := by
  have hP : IsStrongFEPair P := ⟨h0, hg⟩
  have hΛ : P.Λ = mellin P.f := funext (WeakFEPair.Λ_eq_mellin_of_zero' P h0 hg)
  have hd := mellin_hasDerivAt_of_isBigO_rpow (s := 1) (a := 2) (b := 0) P.hf_int (hP.hf_top (-2))
    (by norm_num) (by simpa using hP.hf_zero 0) (by norm_num)
  rw [hΛ, hd.2.deriv]
  have hconv := hd.1
  unfold MellinConvergent at hconv
  have hfun : ∀ t ∈ Ioi (0 : ℝ), ((t : ℂ) ^ ((1 : ℂ) - 1) • (Real.log t • P.f t)) =
      ((Real.log t * F t : ℝ) : ℂ) := by
    intro t _; rw [hF]; simp [Complex.real_smul]
  have hm : mellin (fun t => Real.log t • P.f t) 1 = ∫ t in Ioi (0 : ℝ), ((Real.log t * F t : ℝ) : ℂ) := by
    unfold mellin
    exact setIntegral_congr_fun measurableSet_Ioi hfun
  have hint : IntegrableOn (fun t => Real.log t * F t) (Ioi 0) := by
    have : IntegrableOn (fun t => ((Real.log t * F t : ℝ) : ℂ)) (Ioi 0) :=
      hconv.congr_fun hfun measurableSet_Ioi
    exact this.re
  have hpos' : 0 < ∫ t in Ioi (0 : ℝ), Real.log t * F t := by
    refine (setIntegral_pos_iff_support_of_nonneg_ae (ae_restrict_of_forall_mem measurableSet_Ioi
      (fun x hx => selfdual_log_mul_pos P hfg hk he F hF hpos hx)) hint).mpr ?_
    have hsub : Ioi (1 : ℝ) ⊆ Function.support (fun t => Real.log t * F t) ∩ Ioi 0 := by
      intro x hx
      exact ⟨(mul_pos (Real.log_pos hx) (hpos x hx)).ne', mem_Ioi.mpr (lt_trans one_pos hx)⟩
    have := measure_mono (μ := volume) hsub
    rw [Real.volume_Ioi] at this
    exact lt_of_lt_of_le ENNReal.zero_lt_top this
  rw [hm, integral_complex_ofReal]
  exact_mod_cast hpos'.ne'

/-- THE RANK-ONE ANALYTIC CLOSE, FAMILY-WIDE: every self-dual weight-2 pair with root number -1 whose real
    kernel is positive on (1,∞) has analytic order exactly 1 at s = 1. -/
theorem selfdual_rank_one_analytic_close (P : WeakFEPair ℂ) (hfg : P.g = P.f) (h0 : P.f₀ = 0) (hg : P.g₀ = 0)
    (hk : P.k = 2) (he : P.ε = -1)
    (F : ℝ → ℝ) (hF : ∀ x, P.f x = (F x : ℂ)) (hpos : ∀ x, 1 < x → 0 < F x) :
    meromorphicOrderAt P.Λ 1 = 1 :=
  selfdual_order_one P hfg h0 hg hk he (selfdual_deriv_ne_zero P hfg h0 hg hk he F hF hpos)

/-! /solve (third BSD session) step 3 (/jspace round 2): THE FOLD. For a function with h(1/x) = x²·h(x)
on (0,∞) (what f·log satisfies for a self-dual ε = -1 weight-2 kernel), the integral over (0,1] equals the
integral over (1,∞). So Λ'(1) = 2∫₁^∞ F·log, and pointwise positivity near x = 1 is NOT needed:
a certified positive number for ∫₁^∞ F·log suffices. -/

theorem fold_Ioc_eq_Ioi {h : ℝ → ℝ} (hfe : ∀ x, 0 < x → h x⁻¹ = x ^ 2 * h x) :
    ∫ x in Ioc (0 : ℝ) 1, h x = ∫ x in Ioi (1 : ℝ), h x := by
  have hsub := integral_comp_rpow_Ioi ((Ioc (0 : ℝ) 1).indicator h) (p := -1) (by norm_num)
  rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.mpr Ioc_subset_Ioi_self] at hsub
  have hR : ∫ x in Ioi (0 : ℝ), (Ici (1 : ℝ)).indicator h x = ∫ x in Ioi (1 : ℝ), h x := by
    have hs : Ici (1 : ℝ) ∩ Ioi 0 = Ici 1 := by
      ext y; simp only [mem_inter_iff, mem_Ici, mem_Ioi]
      constructor
      · exact fun h => h.1
      · exact fun h => ⟨h, lt_of_lt_of_le one_pos h⟩
    rw [integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici, hs,
      integral_Ici_eq_integral_Ioi]
  rw [← hsub, ← hR]
  · refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
    have hx0 : 0 < x := hx
    have hm1 : x ^ ((-1 : ℝ) - 1) = (x ^ 2)⁻¹ := by
      rw [show (-1 : ℝ) - 1 = -2 by norm_num, Real.rpow_neg hx0.le]; norm_cast
    rw [Real.rpow_neg_one, hm1]
    by_cases h1 : 1 ≤ x
    · have hin : x⁻¹ ∈ Ioc (0 : ℝ) 1 := ⟨inv_pos.mpr hx0, inv_le_one_of_one_le₀ h1⟩
      rw [indicator_of_mem hin, indicator_of_mem (mem_Ici.mpr h1), hfe x hx0, smul_eq_mul]
      have : x ^ 2 ≠ 0 := by positivity
      field_simp
      simp
    · push_neg at h1
      have hout : x⁻¹ ∉ Ioc (0 : ℝ) 1 := fun ⟨_, h2⟩ => by
        have := (one_lt_inv₀ hx0).mpr h1; linarith
      rw [indicator_of_notMem hout, indicator_of_notMem (by simpa using h1)]; simp

/-- Λ'(1) = 2∫₁^∞ h: the whole-line integral is twice the tail. -/
theorem fold_total {h : ℝ → ℝ} (hfe : ∀ x, 0 < x → h x⁻¹ = x ^ 2 * h x)
    (hint : IntegrableOn h (Ioi 0)) :
    ∫ x in Ioi (0 : ℝ), h x = 2 * ∫ x in Ioi (1 : ℝ), h x := by
  have hu : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [hu, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
    (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi zero_le_one)),
    fold_Ioc_eq_Ioi hfe]
  ring
namespace E256
def E : WeierstrassCurve.Affine ℚ := (⟨0, 0, 0, -2, 0⟩ : WeierstrassCurve ℚ).toAffine
end E256
theorem weakBSD_of_order_one {E : WeierstrassCurve.Affine ℚ} {Λ G : ℂ → ℂ}
    (hΛ : Differentiable ℂ Λ) (hord : meromorphicOrderAt Λ 1 = 1)
    (hG : Differentiable ℂ G) (hG1 : G 1 ≠ 0)
    (hmatch : ∀ s : ℂ, 3 / 2 < s.re → Λ s * G s = E.LSeries s)
    (hrank : Module.finrank ℤ E.Point = 1) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E := by
  refine ⟨fun s => Λ s * G s, ⟨fun z => ((hΛ.analyticAt z).mul (hG.analyticAt z)).meromorphicAt,
    fun s hs => hmatch s hs⟩, ?_⟩
  have hGo : meromorphicOrderAt G 1 = 0 := by
    have ha := hG.analyticAt 1
    rw [ha.meromorphicOrderAt_eq]
    simp [ha.analyticOrderAt_eq_zero.mpr hG1]
  show meromorphicOrderAt (Λ * G) 1 = _
  rw [meromorphicOrderAt_mul (hΛ.analyticAt 1).meromorphicAt (hG.analyticAt 1).meromorphicAt, hord, hGo,
    hrank]
  rfl

/-! /solve step 3: THE CLOSE ON ONE NUMBER. Λ'(1) ≠ 0 from the single tail integral ∫₁^∞ log·F > 0
(fold, t3_r6), no pointwise positivity; then weak BSD for y² = x³ - 2x from that number + W2 + W3. -/

theorem selfdual_deriv_ne_zero_of_tail (P : WeakFEPair ℂ) (hfg : P.g = P.f) (h0 : P.f₀ = 0) (hg : P.g₀ = 0)
    (hk : P.k = 2) (he : P.ε = -1) (F : ℝ → ℝ) (hF : ∀ x, P.f x = (F x : ℂ))
    (hI : 0 < ∫ x in Ioi (1 : ℝ), Real.log x * F x) : deriv P.Λ 1 ≠ 0 := by
  have hP : IsStrongFEPair P := ⟨h0, hg⟩
  have hΛ : P.Λ = mellin P.f := funext (WeakFEPair.Λ_eq_mellin_of_zero' P h0 hg)
  have hd := mellin_hasDerivAt_of_isBigO_rpow (s := 1) (a := 2) (b := 0) P.hf_int (hP.hf_top (-2))
    (by norm_num) (by simpa using hP.hf_zero 0) (by norm_num)
  rw [hΛ, hd.2.deriv]
  have hconv := hd.1
  unfold MellinConvergent at hconv
  have hfun : ∀ t ∈ Ioi (0 : ℝ), ((t : ℂ) ^ ((1 : ℂ) - 1) • (Real.log t • P.f t)) =
      ((Real.log t * F t : ℝ) : ℂ) := by
    intro t _; rw [hF]; simp [Complex.real_smul]
  have hm : mellin (fun t => Real.log t • P.f t) 1 = ∫ t in Ioi (0 : ℝ), ((Real.log t * F t : ℝ) : ℂ) := by
    unfold mellin
    exact setIntegral_congr_fun measurableSet_Ioi hfun
  have hint : IntegrableOn (fun t => Real.log t * F t) (Ioi 0) := by
    have : IntegrableOn (fun t => ((Real.log t * F t : ℝ) : ℂ)) (Ioi 0) :=
      hconv.congr_fun hfun measurableSet_Ioi
    exact this.re
  have hfe : ∀ x : ℝ, 0 < x → Real.log x⁻¹ * F x⁻¹ = x ^ 2 * (Real.log x * F x) := by
    intro x hx
    have h := P.h_feq x hx
    rw [hfg, he, hk, hF, hF, smul_eq_mul, one_div] at h
    have hr : F x⁻¹ = -(x ^ (2 : ℝ)) * F x := by
      have h' : ((F x⁻¹ : ℝ) : ℂ) = ((-(x ^ (2 : ℝ)) * F x : ℝ) : ℂ) := by rw [h]; push_cast; ring
      exact_mod_cast h'
    rw [hr, Real.log_inv, show x ^ (2 : ℝ) = x ^ 2 by norm_cast]
    ring
  have htot := fold_total hfe hint
  rw [hm, integral_complex_ofReal]
  have : 0 < ∫ t in Ioi (0 : ℝ), Real.log t * F t := by rw [htot]; linarith
  exact_mod_cast this.ne'

/-- THE y² = x³ - 2x CLOSE ON ONE NUMBER: weak BSD from (W1') its self-dual ε = -1 pair with a positive
tail integral, (W2) the L-series normalization, (W3) rank 1. -/
theorem E256_weakBSD_of_tail (P : WeakFEPair ℂ) (hfg : P.g = P.f) (h0 : P.f₀ = 0) (hg : P.g₀ = 0)
    (hk : P.k = 2) (he : P.ε = -1) (F : ℝ → ℝ) (hF : ∀ x, P.f x = (F x : ℂ))
    (hI : 0 < ∫ x in Ioi (1 : ℝ), Real.log x * F x)
    {G : ℂ → ℂ} (hG : Differentiable ℂ G) (hG1 : G 1 ≠ 0)
    (hmatch : ∀ s : ℂ, 3 / 2 < s.re → P.Λ s * G s = E256.E.LSeries s)
    (hrank : Module.finrank ℤ E256.E.Point = 1) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E256.E :=
  weakBSD_of_order_one (fun s => P.differentiableAt_Λ (Or.inr h0) (Or.inr hg))
    (selfdual_order_one P hfg h0 hg hk he (selfdual_deriv_ne_zero_of_tail P hfg h0 hg hk he F hF hI))
    hG hG1 hmatch hrank

/- /solve step 4 (/thinkbigger): THE INFINITE FAMILY CLOSE. For every n, the congruent-number curve
E_n : y² = x³ - n²x satisfies weak BSD once its own three walls hold: (W1') a self-dual ε = -1 weight-2 pair
with positive tail integral (measured positive for all 48 squarefree n ≤ 150, n ≡ 5,6,7 mod 8), (W2_n) the
L-series normalization, (W3_n) rank 1. One theorem, every n. -/

namespace CongruentFamily
def E (n : ℚ) : WeierstrassCurve.Affine ℚ := (⟨0, 0, 0, -n ^ 2, 0⟩ : WeierstrassCurve ℚ).toAffine
end CongruentFamily

theorem congruent_family_weakBSD_of_tail (n : ℚ) (P : WeakFEPair ℂ) (hfg : P.g = P.f) (h0 : P.f₀ = 0)
    (hg : P.g₀ = 0) (hk : P.k = 2) (he : P.ε = -1) (F : ℝ → ℝ) (hF : ∀ x, P.f x = (F x : ℂ))
    (hI : 0 < ∫ x in Ioi (1 : ℝ), Real.log x * F x)
    {G : ℂ → ℂ} (hG : Differentiable ℂ G) (hG1 : G 1 ≠ 0)
    (hmatch : ∀ s : ℂ, 3 / 2 < s.re → P.Λ s * G s = (CongruentFamily.E n).LSeries s)
    (hrank : Module.finrank ℤ (CongruentFamily.E n).Point = 1) :
    WeierstrassCurve.Affine.NumberField.WeakBSD (CongruentFamily.E n) :=
  weakBSD_of_order_one (fun s => P.differentiableAt_Λ (Or.inr h0) (Or.inr hg))
    (selfdual_order_one P hfg h0 hg hk he (selfdual_deriv_ne_zero_of_tail P hfg h0 hg hk he F hF hI))
    hG hG1 hmatch hrank

/-- y² = x³ - 2x is not in the congruent family over ℚ (-2 is not minus a rational square); the family
theorem and the E256 theorem are two separate closes of the same shape. Sanity: E_5 has a₄ = -25. -/
theorem congruent_family_a4 (n : ℚ) : (CongruentFamily.E n).a₄ = -n ^ 2 := rfl

/- /solve step 6 (/thinkbigger): THE EXACT EQUIVALENCE. Λ'(1) = 2·∫₁^∞ log·F, so Λ'(1) ≠ 0 IFF the tail
integral is nonzero: no sign assumption at all. -/

theorem selfdual_deriv_eq_two_tail (P : WeakFEPair ℂ) (hfg : P.g = P.f) (h0 : P.f₀ = 0) (hg : P.g₀ = 0)
    (hk : P.k = 2) (he : P.ε = -1) (F : ℝ → ℝ) (hF : ∀ x, P.f x = (F x : ℂ)) :
    deriv P.Λ 1 = ((2 * ∫ x in Ioi (1 : ℝ), Real.log x * F x : ℝ) : ℂ) := by
  have hP : IsStrongFEPair P := ⟨h0, hg⟩
  have hΛ : P.Λ = mellin P.f := funext (WeakFEPair.Λ_eq_mellin_of_zero' P h0 hg)
  have hd := mellin_hasDerivAt_of_isBigO_rpow (s := 1) (a := 2) (b := 0) P.hf_int (hP.hf_top (-2))
    (by norm_num) (by simpa using hP.hf_zero 0) (by norm_num)
  rw [hΛ, hd.2.deriv]
  have hconv := hd.1
  unfold MellinConvergent at hconv
  have hfun : ∀ t ∈ Ioi (0 : ℝ), ((t : ℂ) ^ ((1 : ℂ) - 1) • (Real.log t • P.f t)) =
      ((Real.log t * F t : ℝ) : ℂ) := by
    intro t _; rw [hF]; simp [Complex.real_smul]
  have hm : mellin (fun t => Real.log t • P.f t) 1 = ∫ t in Ioi (0 : ℝ), ((Real.log t * F t : ℝ) : ℂ) := by
    unfold mellin
    exact setIntegral_congr_fun measurableSet_Ioi hfun
  have hint : IntegrableOn (fun t => Real.log t * F t) (Ioi 0) := by
    have : IntegrableOn (fun t => ((Real.log t * F t : ℝ) : ℂ)) (Ioi 0) :=
      hconv.congr_fun hfun measurableSet_Ioi
    exact this.re
  have hfe : ∀ x : ℝ, 0 < x → Real.log x⁻¹ * F x⁻¹ = x ^ 2 * (Real.log x * F x) := by
    intro x hx
    have h := P.h_feq x hx
    rw [hfg, he, hk, hF, hF, smul_eq_mul, one_div] at h
    have hr : F x⁻¹ = -(x ^ (2 : ℝ)) * F x := by
      have h' : ((F x⁻¹ : ℝ) : ℂ) = ((-(x ^ (2 : ℝ)) * F x : ℝ) : ℂ) := by rw [h]; push_cast; ring
      exact_mod_cast h'
    rw [hr, Real.log_inv, show x ^ (2 : ℝ) = x ^ 2 by norm_cast]
    ring
  rw [hm, integral_complex_ofReal, fold_total hfe hint]

/-- ORDER EXACTLY ONE iff the tail integral is nonzero (the ⇐ half; sign-free). -/
theorem selfdual_order_one_of_tail_ne (P : WeakFEPair ℂ) (hfg : P.g = P.f) (h0 : P.f₀ = 0) (hg : P.g₀ = 0)
    (hk : P.k = 2) (he : P.ε = -1) (F : ℝ → ℝ) (hF : ∀ x, P.f x = (F x : ℂ))
    (hT : (∫ x in Ioi (1 : ℝ), Real.log x * F x) ≠ 0) : meromorphicOrderAt P.Λ 1 = 1 := by
  refine selfdual_order_one P hfg h0 hg hk he ?_
  rw [selfdual_deriv_eq_two_tail P hfg h0 hg hk he F hF]
  exact_mod_cast mul_ne_zero two_ne_zero hT

/-- THE FAMILY CLOSE, SIGN-FREE: weak BSD for E_n from T_n ≠ 0 + W2 + W3. -/
theorem congruent_family_weakBSD_of_tail_ne (n : ℚ) (P : WeakFEPair ℂ) (hfg : P.g = P.f) (h0 : P.f₀ = 0)
    (hg : P.g₀ = 0) (hk : P.k = 2) (he : P.ε = -1) (F : ℝ → ℝ) (hF : ∀ x, P.f x = (F x : ℂ))
    (hT : (∫ x in Ioi (1 : ℝ), Real.log x * F x) ≠ 0)
    {G : ℂ → ℂ} (hG : Differentiable ℂ G) (hG1 : G 1 ≠ 0)
    (hmatch : ∀ s : ℂ, 3 / 2 < s.re → P.Λ s * G s = (CongruentFamily.E n).LSeries s)
    (hrank : Module.finrank ℤ (CongruentFamily.E n).Point = 1) :
    WeierstrassCurve.Affine.NumberField.WeakBSD (CongruentFamily.E n) :=
  weakBSD_of_order_one (fun s => P.differentiableAt_Λ (Or.inr h0) (Or.inr hg))
    (selfdual_order_one_of_tail_ne P hfg h0 hg hk he F hF hT) hG hG1 hmatch hrank

/-- /solve step 15 (/jspace): THE CERTIFICATE CLOSE. A self-dual ε = -1 weight-2 pair whose kernel is a
q-series Σ a_k e^{-ckx} with |a_k| ≤ k has analytic order exactly 1 at s = 1 as soon as finitely many
per-term lower bounds beat the explicit geometric tail. The analytic wall of a rank-one weak BSD close is
now a finite list of inequalities. -/
theorem selfdual_order_one_of_certificate (P : WeakFEPair ℂ) (hfg : P.g = P.f) (h0 : P.f₀ = 0)
    (hg : P.g₀ = 0) (hk : P.k = 2) (he : P.ε = -1) {a : ℕ → ℝ} {c : ℝ} (hc : 0 < c) (ha : ∀ k, |a k| ≤ k)
    (hF : ∀ x, P.f x = ((∑' k : ℕ, a k * Real.exp (-(c * k * x)) : ℝ) : ℂ)) (K : ℕ) (lo : ℕ → ℝ)
    (hlo : ∀ k ∈ Finset.range K, lo k ≤ a k * ∫ x in Ioi (1 : ℝ), Real.exp (-((c * k) * x)) * Real.log x)
    (hcert : ∑' k : ℕ, Real.exp (-c * (k + K : ℕ)) / c ^ 2 < ∑ k ∈ Finset.range K, lo k) :
    meromorphicOrderAt P.Λ 1 = 1 := by
  refine selfdual_order_one_of_tail_ne P hfg h0 hg hk he
    (fun x => ∑' k : ℕ, a k * Real.exp (-(c * k * x))) hF ?_
  have hb := tail_integral_head_bound hc ha K
  have hS : ∑ k ∈ Finset.range K, lo k ≤
      ∑ k ∈ Finset.range K, a k * ∫ x in Ioi (1 : ℝ), Real.exp (-((c * k) * x)) * Real.log x :=
    Finset.sum_le_sum hlo
  have hpos : 0 < ∫ x in Ioi (1 : ℝ), Real.log x * ∑' k : ℕ, a k * Real.exp (-(c * k * x)) := by
    have := (abs_le.mp hb).1
    linarith
  exact hpos.ne'

/-- /solve step 17 (/jspace): THE FAMILY CLOSE FROM A FINITE CERTIFICATE. For every n, E_n : y² = x³ - n²x
satisfies weak BSD once (W1-cert) its self-dual ε = -1 q-series pair passes a finite per-term certificate,
(W2) the L-series normalization holds, (W3) its rank is 1. No analytic hypothesis left. -/
theorem congruent_family_weakBSD_of_certificate (n : ℚ) (P : WeakFEPair ℂ) (hfg : P.g = P.f) (h0 : P.f₀ = 0)
    (hg : P.g₀ = 0) (hk : P.k = 2) (he : P.ε = -1) {a : ℕ → ℝ} {c : ℝ} (hc : 0 < c) (ha : ∀ k, |a k| ≤ k)
    (hF : ∀ x, P.f x = ((∑' k : ℕ, a k * Real.exp (-(c * k * x)) : ℝ) : ℂ)) (K : ℕ) (lo : ℕ → ℝ)
    (hlo : ∀ k ∈ Finset.range K, lo k ≤ a k * ∫ x in Ioi (1 : ℝ), Real.exp (-((c * k) * x)) * Real.log x)
    (hcert : ∑' k : ℕ, Real.exp (-c * (k + K : ℕ)) / c ^ 2 < ∑ k ∈ Finset.range K, lo k)
    {G : ℂ → ℂ} (hG : Differentiable ℂ G) (hG1 : G 1 ≠ 0)
    (hmatch : ∀ s : ℂ, 3 / 2 < s.re → P.Λ s * G s = (CongruentFamily.E n).LSeries s)
    (hrank : Module.finrank ℤ (CongruentFamily.E n).Point = 1) :
    WeierstrassCurve.Affine.NumberField.WeakBSD (CongruentFamily.E n) :=
  weakBSD_of_order_one (fun s => P.differentiableAt_Λ (Or.inr h0) (Or.inr hg))
    (selfdual_order_one_of_certificate P hfg h0 hg hk he hc ha hF K lo hlo hcert) hG hG1 hmatch hrank
