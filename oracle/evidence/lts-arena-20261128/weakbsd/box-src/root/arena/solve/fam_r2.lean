import FormalConjectures.Millennium.BSD
open Complex MeasureTheory Set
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


/-- W1 WITHOUT POSITIVITY, any self-dual weight-2 pair: Λ'(1) ≠ 0 as soon as the real log-moment
    ∫_{(0,∞)} log t · F t is nonzero - so a certified T_n ≠ 0 (not kernel positivity) closes rank one analytically. -/
theorem selfdual_deriv_ne_zero_of_logint (P : WeakFEPair ℂ) (h0 : P.f₀ = 0) (hg : P.g₀ = 0)
    (F : ℝ → ℝ) (hF : ∀ x, P.f x = (F x : ℂ))
    (hT : ∫ t in Ioi (0 : ℝ), Real.log t * F t ≠ 0) :
    deriv P.Λ 1 ≠ 0 := by
  have hP : IsStrongFEPair P := ⟨h0, hg⟩
  have hΛ : P.Λ = mellin P.f := funext (WeakFEPair.Λ_eq_mellin_of_zero' P h0 hg)
  have hd := mellin_hasDerivAt_of_isBigO_rpow (s := 1) (a := 2) (b := 0) P.hf_int (hP.hf_top (-2))
    (by norm_num) (by simpa using hP.hf_zero 0) (by norm_num)
  rw [hΛ, hd.2.deriv]
  have hfun : ∀ t ∈ Ioi (0 : ℝ), ((t : ℂ) ^ ((1 : ℂ) - 1) • (Real.log t • P.f t)) =
      ((Real.log t * F t : ℝ) : ℂ) := by
    intro t _; rw [hF]; simp [Complex.real_smul]
  have hm : mellin (fun t => Real.log t • P.f t) 1 = ∫ t in Ioi (0 : ℝ), ((Real.log t * F t : ℝ) : ℂ) := by
    unfold mellin
    exact setIntegral_congr_fun measurableSet_Ioi hfun
  rw [hm, integral_complex_ofReal]
  exact_mod_cast hT

/-- RANK-ONE ANALYTIC CLOSE FROM A CERTIFIED LOG-MOMENT: ε = -1 self-dual pair, ∫ log t · F t ≠ 0 ⇒ order exactly 1. -/
theorem selfdual_order_one_of_logint (P : WeakFEPair ℂ) (hfg : P.g = P.f) (h0 : P.f₀ = 0) (hg : P.g₀ = 0)
    (hk : P.k = 2) (he : P.ε = -1) (F : ℝ → ℝ) (hF : ∀ x, P.f x = (F x : ℂ))
    (hT : ∫ t in Ioi (0 : ℝ), Real.log t * F t ≠ 0) :
    meromorphicOrderAt P.Λ 1 = 1 :=
  selfdual_order_one P hfg h0 hg hk he (selfdual_deriv_ne_zero_of_logint P h0 hg F hF hT)

#print axioms selfdual_order_one_of_logint



/-- W1 HALVING, any ε = -1 weight-2 kernel F (F(1/x) = -x² F(x)): the full log-moment is twice the moment over
    (1,∞): ∫_{(0,∞)} log t F t = 2 ∫_{(1,∞)} log t F t. Turns T_n (an integral over (1,∞)) into the hT of
    selfdual_order_one_of_logint. -/
theorem logmoment_half (F : ℝ → ℝ) (hFE : ∀ x : ℝ, 0 < x → F (1 / x) = -(x ^ 2) * F x)
    (hint : IntegrableOn (fun t => Real.log t * F t) (Ioi 0)) :
    ∫ t in Ioi (0 : ℝ), Real.log t * F t = 2 * ∫ t in Ioi (1 : ℝ), Real.log t * F t := by
  set h : ℝ → ℝ := fun t => Real.log t * F t with hh
  have key : ∀ x ∈ Ioi (0 : ℝ), (|(-1 : ℝ)| * x ^ ((-1 : ℝ) - 1)) • (Ioc (0 : ℝ) 1).indicator h (x ^ (-1 : ℝ))
      = (Ici (1 : ℝ)).indicator h x := by
    intro x hx
    have hx0 : 0 < x := hx
    have hinv : x ^ (-1 : ℝ) = x⁻¹ := Real.rpow_neg_one x
    have hm2 : x ^ ((-1 : ℝ) - 1) = (x ^ 2)⁻¹ := by
      rw [show ((-1 : ℝ) - 1) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx0.le, Real.rpow_natCast]
    rw [hinv, hm2, smul_eq_mul]
    by_cases h1 : 1 ≤ x
    · have hmem : x⁻¹ ∈ Ioc (0 : ℝ) 1 := ⟨inv_pos.mpr hx0, inv_le_one_of_one_le₀ h1⟩
      rw [indicator_of_mem hmem, indicator_of_mem (show x ∈ Ici (1 : ℝ) from h1)]
      simp only [hh]
      have hF := hFE x hx0
      rw [one_div] at hF
      rw [hF, Real.log_inv]
      field_simp
      ring
    · have hnot : x⁻¹ ∉ Ioc (0 : ℝ) 1 := by
        intro hm
        have := hm.2
        rw [inv_le_one₀ hx0] at this
        exact h1 this
      rw [indicator_of_notMem hnot, indicator_of_notMem (show x ∉ Ici (1 : ℝ) from h1)]
      simp
  have hcv := integral_comp_rpow_Ioi ((Ioc (0 : ℝ) 1).indicator h) (p := -1) (by norm_num)
  rw [setIntegral_congr_fun measurableSet_Ioi key] at hcv
  rw [setIntegral_indicator measurableSet_Ici, setIntegral_indicator measurableSet_Ioc] at hcv
  have e1 : Ioi (0 : ℝ) ∩ Ici 1 = Ici 1 := by
    ext x; simp only [mem_inter_iff, mem_Ioi, mem_Ici]; constructor
    · exact fun h => h.2
    · exact fun h => ⟨lt_of_lt_of_le one_pos h, h⟩
  have e2 : Ioi (0 : ℝ) ∩ Ioc 0 1 = Ioc 0 1 := by
    ext x; simp only [mem_inter_iff, mem_Ioi, mem_Ioc]; constructor
    · exact fun h => h.2
    · exact fun h => ⟨h.1, h⟩
  rw [e1, e2, integral_Ici_eq_integral_Ioi] at hcv
  have hsplit : ∫ t in Ioi (0 : ℝ), h t = (∫ t in Ioc (0 : ℝ) 1, h t) + ∫ t in Ioi (1 : ℝ), h t := by
    rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ)]
    exact setIntegral_union (Ioc_disjoint_Ioi_same) measurableSet_Ioi
      (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi zero_le_one))
  show ∫ t in Ioi (0 : ℝ), h t = 2 * ∫ t in Ioi (1 : ℝ), h t
  rw [hsplit, ← hcv]
  ring



/-- The one-term weight is integrable and small, any rate b > 0: t ↦ log t · e^{-b t} is integrable on (1,∞) and its
    absolute integral is at most 1/b² (log t ≤ t and ∫_0^∞ t e^{-bt} = 1/b²). -/
theorem logexp_integrable (b : ℝ) (hb : 0 < b) :
    IntegrableOn (fun t => Real.log t * Real.exp (-(b * t))) (Ioi 1) := by
  have hg : IntegrableOn (fun t : ℝ => t ^ (1 : ℝ) * Real.exp (-b * t)) (Ioi 0) := by
    have := integrableOn_rpow_mul_exp_neg_mul_rpow (s := 1) (p := 1) (b := b) (by norm_num) (by norm_num) hb
    simpa using this
  have hg1 : IntegrableOn (fun t : ℝ => t ^ (1 : ℝ) * Real.exp (-b * t)) (Ioi 1) :=
    hg.mono_set (Ioi_subset_Ioi zero_le_one)
  refine hg1.mono' ?_ ?_
  · exact ((Real.continuousOn_log.mono (fun x hx => (lt_trans one_pos hx).ne')).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn).aestronglyMeasurable
      measurableSet_Ioi
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht => ?_)
    have ht1 : 1 < t := ht
    have hl0 : 0 ≤ Real.log t := Real.log_nonneg ht1.le
    have hlt : Real.log t ≤ t := le_trans (Real.log_le_sub_one_of_pos (by linarith)) (by linarith)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hl0, abs_of_pos (Real.exp_pos _), Real.rpow_one,
      show -(b * t) = -b * t by ring]
    exact mul_le_mul_of_nonneg_right hlt (Real.exp_pos _).le

/-- SWAP for the W1 log-moment, any coefficients and any per-term functions: if each term is integrable on (1,∞)
    and the absolute integrals are summable, ∫_(1,∞) Σ' f_k = Σ' ∫_(1,∞) f_k. -/
theorem logmoment_swap (f : ℕ → ℝ → ℝ) (hi : ∀ k, IntegrableOn (f k) (Ioi 1))
    (hs : Summable fun k => ∫ t in Ioi (1 : ℝ), ‖f k t‖) :
    ∫ t in Ioi (1 : ℝ), ∑' k, f k t = ∑' k, ∫ t in Ioi (1 : ℝ), f k t :=
  (integral_tsum_of_summable_integral_norm hi hs).symm



/-- W1 WEIGHT ENVELOPE, any rate b > 0: ∫_(1,∞) log t · e^{-bt} ≤ 4 e^{-b} / b². (log t ≤ t - 1 ≤ (2/b) e^{(b/2)(t-1)},
    then one exponential integral.) With b = c(k+1) and |a_k| ≤ k+1 the W1 tail is geometric. -/
theorem logexp_weight_le (b : ℝ) (hb : 0 < b) :
    ∫ t in Ioi (1 : ℝ), Real.log t * Real.exp (-(b * t)) ≤ 4 * Real.exp (-b) / b ^ 2 := by
  set g : ℝ → ℝ := fun t => (2 / b) * Real.exp (-(b / 2)) * Real.exp ((-(b / 2)) * t) with hg
  have hdom : ∀ t ∈ Ioi (1 : ℝ), Real.log t * Real.exp (-(b * t)) ≤ g t := by
    intro t ht
    have ht1 : 1 < t := ht
    have hl : Real.log t ≤ t - 1 := Real.log_le_sub_one_of_pos (by linarith)
    have hy : (b / 2) * (t - 1) ≤ Real.exp ((b / 2) * (t - 1)) := by
      have := Real.add_one_le_exp ((b / 2) * (t - 1)); linarith
    have hl2 : Real.log t ≤ (2 / b) * Real.exp ((b / 2) * (t - 1)) := by
      have h2b : 0 < 2 / b := by positivity
      calc Real.log t ≤ t - 1 := hl
        _ = (2 / b) * ((b / 2) * (t - 1)) := by field_simp
        _ ≤ (2 / b) * Real.exp ((b / 2) * (t - 1)) := mul_le_mul_of_nonneg_left hy h2b.le
    calc Real.log t * Real.exp (-(b * t))
        ≤ (2 / b) * Real.exp ((b / 2) * (t - 1)) * Real.exp (-(b * t)) :=
          mul_le_mul_of_nonneg_right hl2 (Real.exp_pos _).le
      _ = g t := by
          simp only [hg]
          rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
          congr 2; ring
  have hgI : IntegrableOn g (Ioi 1) := by
    have h := integrableOn_exp_mul_Ioi (a := -(b / 2)) (by linarith) 1
    exact h.const_mul _
  have hfI : IntegrableOn (fun t => Real.log t * Real.exp (-(b * t))) (Ioi 1) := by
    refine hgI.mono' ?_ ?_
    · exact ((Real.continuousOn_log.mono (fun x hx => (lt_trans one_pos hx).ne')).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn).aestronglyMeasurable
        measurableSet_Ioi
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht => ?_)
      have ht1 : 1 < t := ht
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.log_nonneg ht1.le), abs_of_pos (Real.exp_pos _)]
      exact hdom t ht
  refine le_trans (setIntegral_mono_on hfI hgI measurableSet_Ioi hdom) (le_of_eq ?_)
  simp only [hg]
  rw [integral_const_mul, integral_exp_mul_Ioi (by linarith : -(b / 2) < 0) 1]
  have : Real.exp (-(b / 2)) * Real.exp (-(b / 2) * 1) = Real.exp (-b) := by
    rw [← Real.exp_add]; ring_nf
  field_simp
  have e2 : Real.exp (-(b / 2)) ^ 2 = Real.exp (-b) := by
    rw [sq, ← Real.exp_add]; ring_nf
  rw [e2]; norm_num


/-- W1 CERTIFICATE SHAPE (rank-1 L'(1) ≠ 0), any coefficients a and any nonnegative weights w: if the weighted head
    Σ_{n<K} a n · w n is at least lo, and the weighted tail beyond K is bounded by |a n| ≤ n+1 against a geometric
    envelope w n ≤ C r^(n+1) with closed form C (r^(K+1)(K+1)/(1-r) + r^(K+2)/(1-r)^2) < lo, then Σ' a n · w n > 0.
    This is exactly certify_T.py's shape: head computed, tail <= e^{-c(K+1)}/(c^2 (K+1)(1-e^{-c})). -/
theorem tsum_pos_of_head_and_tail (a w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n)
    (hs : Summable (fun n => a n * w n)) (K : ℕ) (lo T : ℝ)
    (hhead : lo ≤ ∑ n ∈ Finset.range K, a n * w n)
    (htail : ∀ M, ∑ n ∈ Finset.range M, |a (n + K)| * w (n + K) ≤ T)
    (hlt : T < lo) :
    0 < ∑' n, a n * w n := by
  rw [← hs.sum_add_tsum_nat_add K]
  have hs' : Summable (fun n => a (n + K) * w (n + K)) := (summable_nat_add_iff K).2 hs
  have habs : Summable (fun n => |a (n + K)| * w (n + K)) := by
    refine Summable.of_norm ?_
    have : (fun n => ‖|a (n + K)| * w (n + K)‖) = fun n => ‖a (n + K) * w (n + K)‖ := by
      funext n; rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_abs]
    rw [this]
    -- summability of the absolute tail follows from the partial-sum bound
    refine summable_of_sum_range_le (fun n => norm_nonneg _) (c := T) (fun M => ?_)
    refine le_trans (le_of_eq ?_) (htail M)
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw _)]
  have hle : ∑' n, -(a (n + K) * w (n + K)) ≤ ∑' n, |a (n + K)| * w (n + K) := by
    refine hs'.neg.tsum_le_tsum (fun n => ?_) habs
    have := neg_abs_le (a (n + K))
    have h := mul_le_mul_of_nonneg_right (neg_le.mp (le_trans (neg_le_abs (a (n + K))) le_rfl)) (hw (n + K))
    nlinarith [abs_nonneg (a (n + K)), hw (n + K), neg_abs_le (a (n + K)), le_abs_self (a (n + K)),
      neg_le_abs (a (n + K))]
  have hT : ∑' n, |a (n + K)| * w (n + K) ≤ T := habs.tsum_le_of_sum_range_le htail
  rw [tsum_neg] at hle
  linarith



/-- envelope: |a k| w_k ≤ (4/c²) e^{-c}^(k+1) when |a k| ≤ (k+1)^2, w_k = ∫_(1,∞) log t e^{-c(k+1)t}. -/
theorem w1_env (a : ℕ → ℝ) (c : ℝ) (hc : 0 < c) (ha : ∀ k, |a k| ≤ ((k : ℝ) + 1) ^ 2) (k : ℕ) :
    |a k| * (∫ t in Ioi (1 : ℝ), Real.log t * Real.exp (-(c * (k + 1) * t)))
      ≤ (4 / c ^ 2) * Real.exp (-c) ^ (k + 1) := by
  have hb : 0 < c * ((k : ℝ) + 1) := by positivity
  have hw := logexp_weight_le (c * (k + 1)) hb
  have hw0 : 0 ≤ ∫ t in Ioi (1 : ℝ), Real.log t * Real.exp (-(c * (k + 1) * t)) :=
    setIntegral_nonneg measurableSet_Ioi fun t ht =>
      mul_nonneg (Real.log_nonneg (le_of_lt ht)) (Real.exp_pos _).le
  have hpow : Real.exp (-c) ^ (k + 1) = Real.exp (-(c * (k + 1))) := by
    rw [← Real.exp_nat_mul]; push_cast; ring_nf
  rw [hpow]
  have hk1 : (1 : ℝ) ≤ k + 1 := by have := (Nat.cast_nonneg k : (0 : ℝ) ≤ k); linarith
  calc |a k| * (∫ t in Ioi (1 : ℝ), Real.log t * Real.exp (-(c * (k + 1) * t)))
      ≤ ((k : ℝ) + 1) ^ 2 * (4 * Real.exp (-(c * (k + 1))) / (c * (k + 1)) ^ 2) :=
        mul_le_mul (ha k) hw hw0 (by positivity)
    _ = (4 / c ^ 2) * Real.exp (-(c * (k + 1))) := by field_simp

/-- THE RANK-ONE ANALYTIC CLOSE FROM THE T_n CERTIFICATE, any self-dual ε = -1 weight-2 pair whose real kernel is a
    q-series Σ a_k e^{-c(k+1)t} on (1,∞) with |a_k| ≤ k+1: a head lower bound lo on Σ_{k<K} a_k w_k and a tail bound
    T < lo (w_k = ∫_(1,∞) log t e^{-c(k+1)t}) give analytic order EXACTLY 1 at s = 1. This is certify_T.py, in the kernel. -/
theorem rank_one_of_T_cert (P : WeakFEPair ℂ) (hfg : P.g = P.f) (h0 : P.f₀ = 0) (hg : P.g₀ = 0)
    (hk : P.k = 2) (he : P.ε = -1) (F : ℝ → ℝ) (hF : ∀ x, P.f x = (F x : ℂ))
    (hFE : ∀ x : ℝ, 0 < x → F (1 / x) = -(x ^ 2) * F x)
    (hint : IntegrableOn (fun t => Real.log t * F t) (Ioi 0))
    (a : ℕ → ℝ) (c : ℝ) (hc : 0 < c) (ha : ∀ k, |a k| ≤ ((k : ℝ) + 1) ^ 2)
    (hser : ∀ t : ℝ, 1 < t → F t = ∑' k : ℕ, a k * Real.exp (-(c * (k + 1) * t)))
    (K : ℕ) (lo T : ℝ)
    (hhead : lo ≤ ∑ k ∈ Finset.range K,
      a k * ∫ t in Ioi (1 : ℝ), Real.log t * Real.exp (-(c * (k + 1) * t)))
    (htail : ∀ M, ∑ n ∈ Finset.range M,
      |a (n + K)| * ∫ t in Ioi (1 : ℝ), Real.log t * Real.exp (-(c * ((n + K : ℕ) + 1) * t)) ≤ T)
    (hlt : T < lo) :
    meromorphicOrderAt P.Λ 1 = 1 := by
  set w : ℕ → ℝ := fun k => ∫ t in Ioi (1 : ℝ), Real.log t * Real.exp (-(c * (k + 1) * t)) with hwdef
  have hw0 : ∀ k, 0 ≤ w k := fun k =>
    setIntegral_nonneg measurableSet_Ioi fun t ht => mul_nonneg (Real.log_nonneg (le_of_lt ht)) (Real.exp_pos _).le
  have hgeo : Summable (fun k : ℕ => (4 / c ^ 2) * Real.exp (-c) ^ (k + 1)) := by
    have h1 : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have := (summable_geometric_of_lt_one (Real.exp_pos _).le h1).mul_left (4 / c ^ 2 * Real.exp (-c))
    refine this.congr fun k => ?_
    ring
  have habs : Summable (fun k => |a k| * w k) :=
    Summable.of_nonneg_of_le (fun k => mul_nonneg (abs_nonneg _) (hw0 k)) (fun k => w1_env a c hc ha k) hgeo
  have hs : Summable (fun k => a k * w k) := by
    refine Summable.of_norm ?_
    refine habs.congr fun k => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw0 k)]
  -- the per-term functions and the swap
  set f : ℕ → ℝ → ℝ := fun k t => a k * (Real.log t * Real.exp (-(c * (k + 1) * t))) with hfdef
  have hi : ∀ k, IntegrableOn (f k) (Ioi 1) := fun k =>
    (logexp_integrable (c * (k + 1)) (by positivity)).const_mul (a k)
  have hnorm : ∀ k, ∫ t in Ioi (1 : ℝ), ‖f k t‖ = |a k| * w k := by
    intro k
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    simp only [hfdef, Real.norm_eq_abs, abs_mul]
    rw [abs_of_nonneg (Real.log_nonneg (le_of_lt ht)), abs_of_pos (Real.exp_pos _)]
  have hsn : Summable fun k => ∫ t in Ioi (1 : ℝ), ‖f k t‖ := by
    simp_rw [hnorm]; exact habs
  have hswap := logmoment_swap f hi hsn
  have hint1 : ∫ t in Ioi (1 : ℝ), Real.log t * F t = ∑' k, a k * w k := by
    have e1 : ∫ t in Ioi (1 : ℝ), Real.log t * F t = ∫ t in Ioi (1 : ℝ), ∑' k, f k t := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      simp only [hfdef]
      rw [hser t ht, ← tsum_mul_left]
      congr 1; funext k; ring
    rw [e1, hswap]
    congr 1; funext k
    simp only [hfdef]
    rw [integral_const_mul]
  have hpos : 0 < ∫ t in Ioi (1 : ℝ), Real.log t * F t := by
    rw [hint1]
    exact tsum_pos_of_head_and_tail a w hw0 hs K lo T hhead (fun M => by
      refine le_trans (le_of_eq ?_) (htail M)
      refine Finset.sum_congr rfl fun n _ => ?_
      simp only [hwdef]) hlt
  refine selfdual_order_one_of_logint P hfg h0 hg hk he F hF ?_
  rw [logmoment_half F hFE hint]
  positivity

#print axioms rank_one_of_T_cert


/-- W1 HEAD LOWER BOUND, any rate b > 0 and any cut X ≥ 1: ∫_(1,∞) log t e^{-bt} ≥ log X · e^{-bX} / b
    (drop (1,X], use log t ≥ log X beyond X). For E_5 (b = c = 2π/√800, X = 4) this gives w_0 ≥ 2.566. -/
theorem logexp_weight_ge (b X : ℝ) (hb : 0 < b) (hX : 1 ≤ X) :
    Real.log X * Real.exp (-(b * X)) / b ≤ ∫ t in Ioi (1 : ℝ), Real.log t * Real.exp (-(b * t)) := by
  have hdomI : IntegrableOn (fun t : ℝ => t ^ (1 : ℝ) * Real.exp (-b * t)) (Ioi 1) := by
    have := (integrableOn_rpow_mul_exp_neg_mul_rpow (s := 1) (p := 1) (b := b) (by norm_num) (by norm_num)
      hb).mono_set (Ioi_subset_Ioi zero_le_one)
    simpa [Real.rpow_one] using this
  have hfI : IntegrableOn (fun t => Real.log t * Real.exp (-(b * t))) (Ioi 1) := by
    refine hdomI.mono' ?_ ?_
    · exact ((Real.continuousOn_log.mono (fun x hx => (lt_trans one_pos hx).ne')).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn).aestronglyMeasurable
        measurableSet_Ioi
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht => ?_)
      have ht1 : 1 < t := ht
      have hlt : Real.log t ≤ t := le_trans (Real.log_le_sub_one_of_pos (by linarith)) (by linarith)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.log_nonneg ht1.le), abs_of_pos (Real.exp_pos _),
        Real.rpow_one, show -(b * t) = -b * t by ring]
      exact mul_le_mul_of_nonneg_right hlt (Real.exp_pos _).le
  -- ∫_(1,∞) ≥ ∫_(X,∞) ≥ ∫_(X,∞) log X e^{-bt} = log X e^{-bX}/b
  have hnn : ∀ t ∈ Ioi (1 : ℝ), 0 ≤ Real.log t * Real.exp (-(b * t)) := fun t ht =>
    mul_nonneg (Real.log_nonneg (le_of_lt ht)) (Real.exp_pos _).le
  have hsub : ∫ t in Ioi X, Real.log t * Real.exp (-(b * t)) ≤ ∫ t in Ioi (1 : ℝ), Real.log t * Real.exp (-(b * t)) :=
    setIntegral_mono_set hfI (ae_restrict_of_forall_mem measurableSet_Ioi hnn)
      (Filter.Eventually.of_forall (Ioi_subset_Ioi hX))
  refine le_trans ?_ hsub
  have hexpI : IntegrableOn (fun t => Real.log X * Real.exp (-b * t)) (Ioi X) :=
    (integrableOn_exp_mul_Ioi (a := -b) (by linarith) X).const_mul _
  have hfX : IntegrableOn (fun t => Real.log t * Real.exp (-(b * t))) (Ioi X) := hfI.mono_set (Ioi_subset_Ioi hX)
  have hmono := setIntegral_mono_on hexpI hfX measurableSet_Ioi (fun t ht => by
    have htX : X < t := ht
    rw [show -(b * t) = -b * t by ring]
    exact mul_le_mul_of_nonneg_right (Real.log_le_log (by linarith) htX.le) (Real.exp_pos _).le)
  refine le_trans (le_of_eq ?_) hmono
  rw [integral_const_mul, integral_exp_mul_Ioi (by linarith : -b < 0) X]
  rw [show -(b * X) = -b * X by ring]
  field_simp



theorem expneg_le_quad (x : ℝ) (hx : 0 ≤ x) : Real.exp (-x) ≤ 1 / (1 + x + x ^ 2 / 2) := by
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by positivity) (Real.quadratic_le_exp_of_nonneg hx)

/-- envelope at a rational floor: for b ≥ b0 > 0, 4 e^{-b}/b² ≤ 4 / (b0² (1 + b0 + b0²/2)). -/
theorem env_num (b b0 : ℝ) (hb0 : 0 < b0) (h : b0 ≤ b) :
    4 * Real.exp (-b) / b ^ 2 ≤ 4 / (b0 ^ 2 * (1 + b0 + b0 ^ 2 / 2)) := by
  have hb : 0 < b := lt_of_lt_of_le hb0 h
  have he : Real.exp (-b) ≤ 1 / (1 + b0 + b0 ^ 2 / 2) := by
    refine le_trans (expneg_le_quad b hb.le) ?_
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hq : 0 < 1 + b0 + b0 ^ 2 / 2 := by positivity
  have he' : Real.exp (-b) * (1 + b0 + b0 ^ 2 / 2) ≤ 1 := by
    rw [le_div_iff₀ hq] at he; linarith
  have hsq : b0 ^ 2 ≤ b ^ 2 := by nlinarith
  nlinarith [Real.exp_pos (-b), sq_nonneg b0]

/-- THE T_5 NUMERIC CERTIFICATE + RANK-ONE CLOSE, any self-dual ε = -1 weight-2 pair whose kernel is
    Σ a_k e^{-c(k+1)t} with c ∈ [0.2221, 0.2222] (E_5: c = 2π/√800 = 0.22214...) and coefficient sign pattern of E_5
    below index 30 (a_0 = 1; only a_8 ≥ -3, a_12 ≥ -6, a_16 ≥ -2 may be negative): analytic order EXACTLY 1. -/
theorem rank_one_of_E5_pattern (P : WeakFEPair ℂ) (hfg : P.g = P.f) (h0 : P.f₀ = 0) (hg : P.g₀ = 0)
    (hk : P.k = 2) (he : P.ε = -1) (F : ℝ → ℝ) (hF : ∀ x, P.f x = (F x : ℂ))
    (hFE : ∀ x : ℝ, 0 < x → F (1 / x) = -(x ^ 2) * F x)
    (hint : IntegrableOn (fun t => Real.log t * F t) (Ioi 0))
    (a : ℕ → ℝ) (c : ℝ) (hc1 : 2221 / 10000 ≤ c) (hc2 : c ≤ 2222 / 10000) (ha : ∀ k, |a k| ≤ ((k : ℝ) + 1) ^ 2)
    (hser : ∀ t : ℝ, 1 < t → F t = ∑' k : ℕ, a k * Real.exp (-(c * (k + 1) * t)))
    (ha0 : a 0 = 1) (ha8 : -3 ≤ a 8) (ha12 : -6 ≤ a 12) (ha16 : -2 ≤ a 16) (ha28 : -10 ≤ a 28)
    (hsign : ∀ k, k < 30 → k ≠ 0 → k ≠ 8 → k ≠ 12 → k ≠ 16 → k ≠ 28 → 0 ≤ a k) :
    meromorphicOrderAt P.Λ 1 = 1 := by
  have hc : 0 < c := by linarith
  set w : ℕ → ℝ := fun k => ∫ t in Ioi (1 : ℝ), Real.log t * Real.exp (-(c * (k + 1) * t)) with hwdef
  have hw0 : ∀ k, 0 ≤ w k := fun k =>
    setIntegral_nonneg measurableSet_Ioi fun t ht => mul_nonneg (Real.log_nonneg (le_of_lt ht)) (Real.exp_pos _).le
  -- weight bounds
  have hwle : ∀ k : ℕ, w k ≤ 4 * Real.exp (-(c * (k + 1))) / (c * (k + 1)) ^ 2 := fun k =>
    logexp_weight_le (c * (k + 1)) (by positivity)
  have W0 : 17 / 10 ≤ w 0 := by
    have h := logexp_weight_ge (c * ((0 : ℕ) + 1)) 2 (by positivity) (by norm_num)
    simp only [Nat.cast_zero, zero_add, mul_one] at h
    have hl : (6931 / 10000 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
    have hE : 1 - 2 * c ≤ Real.exp (-(c * 2)) := by
      have := Real.add_one_le_exp (-(c * 2)); linarith
    have hpos : (0 : ℝ) < 1 - 2 * c := by linarith
    have key : 17 / 10 ≤ Real.log 2 * Real.exp (-(c * 2)) / c := by
      rw [le_div_iff₀ hc]
      nlinarith [mul_le_mul hl.le hE hpos.le (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))]
    simpa [w] using le_trans key h
  have W8 : w 8 ≤ 21 / 100 := by
    refine le_trans (hwle 8) (le_trans (env_num _ (9 * (2221 / 10000)) (by norm_num) (by push_cast; nlinarith)) ?_)
    norm_num
  have W12 : w 12 ≤ 6 / 100 := by
    refine le_trans (hwle 12) (le_trans (env_num _ (13 * (2221 / 10000)) (by norm_num) (by push_cast; nlinarith)) ?_)
    norm_num
  have W16 : w 16 ≤ 24 / 1000 := by
    refine le_trans (hwle 16) (le_trans (env_num _ (17 * (2221 / 10000)) (by norm_num) (by push_cast; nlinarith)) ?_)
    norm_num
  have W28 : w 28 ≤ 35 / 10000 := by
    refine le_trans (hwle 28) (le_trans (env_num _ (29 * (2221 / 10000)) (by norm_num) (by push_cast; nlinarith)) ?_)
    norm_num
  -- head
  set L : ℕ → ℝ := fun k => if k = 0 then w 0 else if k = 8 then -3 * w 8 else if k = 12 then -6 * w 12
    else if k = 16 then -2 * w 16 else if k = 28 then -10 * w 28 else 0 with hL
  have hterm : ∀ k ∈ Finset.range 30, L k ≤ a k * w k := by
    intro k hk
    have hk30 : k < 30 := Finset.mem_range.mp hk
    simp only [hL]
    by_cases e0 : k = 0
    · subst e0; simp [ha0]
    by_cases e8 : k = 8
    · subst e8; simp; nlinarith [hw0 8]
    by_cases e12 : k = 12
    · subst e12; simp; nlinarith [hw0 12]
    by_cases e16 : k = 16
    · subst e16; simp; nlinarith [hw0 16]
    by_cases e28 : k = 28
    · subst e28; simp; nlinarith [hw0 28]
    simp only [e0, e8, e12, e16, e28, if_false]
    exact mul_nonneg (hsign k hk30 e0 e8 e12 e16 e28) (hw0 k)
  have hLsum : ∑ k ∈ Finset.range 30, L k = w 0 - 3 * w 8 - 6 * w 12 - 2 * w 16 - 10 * w 28 := by
    simp [hL, Finset.sum_range_succ]; ring
  have hhead : (31 / 50 : ℝ) ≤ ∑ k ∈ Finset.range 30,
      a k * ∫ t in Ioi (1 : ℝ), Real.log t * Real.exp (-(c * (k + 1) * t)) := by
    have := Finset.sum_le_sum hterm
    rw [hLsum] at this
    show (31 / 50 : ℝ) ≤ ∑ k ∈ Finset.range 30, a k * w k
    linarith
  -- tail
  set r := Real.exp (-c) with hr
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hrq : r ≤ 1 / (1 + 2221 / 10000 + (2221 / 10000) ^ 2 / 2) := by
    refine le_trans (expneg_le_quad c hc.le) ?_
    apply one_div_le_one_div_of_le (by positivity); nlinarith
  have hr1 : r < 1 := lt_of_le_of_lt hrq (by norm_num)
  have hC : 4 / c ^ 2 ≤ 4 / (2221 / 10000) ^ 2 := by
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num); nlinarith
  have htail : ∀ M, ∑ n ∈ Finset.range M,
      |a (n + 30)| * ∫ t in Ioi (1 : ℝ), Real.log t * Real.exp (-(c * ((n + 30 : ℕ) + 1) * t)) ≤ 9 / 20 := by
    intro M
    have hgeo : Summable (fun n : ℕ => r ^ n) := summable_geometric_of_lt_one hr0 hr1
    calc ∑ n ∈ Finset.range M, |a (n + 30)| * ∫ t in Ioi (1 : ℝ), Real.log t * Real.exp (-(c * ((n + 30 : ℕ) + 1) * t))
        ≤ ∑ n ∈ Finset.range M, (4 / c ^ 2) * r ^ 31 * r ^ n := by
          refine Finset.sum_le_sum fun n _ => ?_
          have := w1_env a c hc ha (n + 30)
          refine le_trans this (le_of_eq ?_)
          rw [hr, mul_assoc, ← pow_add]; ring_nf
      _ = (4 / c ^ 2) * r ^ 31 * ∑ n ∈ Finset.range M, r ^ n := by rw [Finset.mul_sum]
      _ ≤ (4 / c ^ 2) * r ^ 31 * (1 - r)⁻¹ := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [← tsum_geometric_of_lt_one hr0 hr1]
          exact hgeo.sum_le_tsum _ (fun n _ => pow_nonneg hr0 n)
      _ ≤ (4 / (2221 / 10000) ^ 2) * (1 / (1 + 2221 / 10000 + (2221 / 10000) ^ 2 / 2)) ^ 31 *
            (1 - 1 / (1 + 2221 / 10000 + (2221 / 10000) ^ 2 / 2))⁻¹ := by
          have h1 : (1 - 1 / (1 + 2221 / 10000 + (2221 / 10000) ^ 2 / 2) : ℝ) ≤ 1 - r := by linarith
          have hpos : (0 : ℝ) < 1 - 1 / (1 + 2221 / 10000 + (2221 / 10000) ^ 2 / 2) := by norm_num
          gcongr
      _ ≤ 9 / 20 := by norm_num
  exact rank_one_of_T_cert P hfg h0 hg hk he F hF hFE hint a c hc ha hser 30 (31 / 50) (9 / 20) hhead htail
    (by norm_num)

#print axioms rank_one_of_E5_pattern


/-- THE RANK-ONE CLOSE FOR ANY CURVE, any W over ℚ: a self-dual ε = -1 weight-2 pair whose completed function times an
    entire G (G 1 ≠ 0) is W's L-series past Re s = 3/2, with real kernel F obeying the FE, log-moment integrability
    and the q-series of W's own coefficients a k = W.LFunction (k+1) (|a k| ≤ (k+1)²), plus ONE numeric head/tail
    certificate and rank 1 ⇒ WeakBSD W. Per curve: the pair, the certificate numbers, the rank. -/
theorem weakBSD_of_T_cert (W : WeierstrassCurve ℚ) (P : WeakFEPair ℂ) (G : ℂ → ℂ)
    (hfg : P.g = P.f) (h0 : P.f₀ = 0) (hg : P.g₀ = 0) (hk : P.k = 2) (he : P.ε = -1)
    (hG : Differentiable ℂ G) (hG1 : G 1 ≠ 0)
    (hmatch : ∀ s : ℂ, 3 / 2 < s.re → P.Λ s * G s = W.toAffine.LSeries s)
    (F : ℝ → ℝ) (hF : ∀ x, P.f x = (F x : ℂ))
    (hFE : ∀ x : ℝ, 0 < x → F (1 / x) = -(x ^ 2) * F x)
    (hint : MeasureTheory.IntegrableOn (fun t => Real.log t * F t) (Set.Ioi 0))
    (c : ℝ) (hc : 0 < c)
    (ha : ∀ k : ℕ, |((W.LFunction (k + 1) : ℤ) : ℝ)| ≤ ((k : ℝ) + 1) ^ 2)
    (hser : ∀ t : ℝ, 1 < t → F t = ∑' k : ℕ, ((W.LFunction (k + 1) : ℤ) : ℝ) * Real.exp (-(c * (k + 1) * t)))
    (K : ℕ) (lo T : ℝ)
    (hhead : lo ≤ ∑ k ∈ Finset.range K, ((W.LFunction (k + 1) : ℤ) : ℝ) *
      ∫ t in Set.Ioi (1 : ℝ), Real.log t * Real.exp (-(c * (k + 1) * t)))
    (htail : ∀ M, ∑ n ∈ Finset.range M, |((W.LFunction (n + K + 1) : ℤ) : ℝ)| *
      ∫ t in Set.Ioi (1 : ℝ), Real.log t * Real.exp (-(c * ((n + K : ℕ) + 1) * t)) ≤ T)
    (hlt : T < lo)
    (hrank : Module.finrank ℤ W.toAffine.Point = 1) :
    WeierstrassCurve.Affine.NumberField.WeakBSD W.toAffine := by
  have hord : meromorphicOrderAt P.Λ 1 = 1 :=
    rank_one_of_T_cert P hfg h0 hg hk he F hF hFE hint (fun k => ((W.LFunction (k + 1) : ℤ) : ℝ)) c hc ha hser
      K lo T hhead htail hlt
  have hΛ : Differentiable ℂ P.Λ := fun s => P.differentiableAt_Λ (Or.inr h0) (Or.inr hg)
  refine ⟨fun s => P.Λ s * G s, ⟨fun z => ((hΛ.mul hG).analyticAt z).meromorphicAt, hmatch⟩, ?_⟩
  have hGo : meromorphicOrderAt G 1 = 0 := by
    rw [(hG.analyticAt 1).meromorphicOrderAt_eq, (hG.analyticAt 1).analyticOrderAt_eq_zero.mpr hG1]
    all_goals rfl
  have hmul : meromorphicOrderAt (fun s => P.Λ s * G s) 1 = meromorphicOrderAt P.Λ 1 + meromorphicOrderAt G 1 :=
    meromorphicOrderAt_mul (hΛ.analyticAt 1).meromorphicAt (hG.analyticAt 1).meromorphicAt
  rw [hmul, hord, hGo, hrank]
  all_goals rfl

#print axioms weakBSD_of_T_cert

section KBridge
open Filter Asymptotics MeasureTheory Set Real
/-! e5p_bridge: a general self-dual eps = -1 weight-2 WeakFEPair from any real kernel with the
    functional equation F(1/x) = -x^2 F(x) and exponential decay, plus the log-moment integrability. -/

theorem kernel_top_bigO (F : ℝ → ℝ) {c : ℝ} (hc : 0 < c)
    (hdec : (fun x => F x) =O[atTop] (fun x => Real.exp (-c * x))) (r : ℝ) :
    (fun x : ℝ => ((F x : ℂ) - 0)) =O[atTop] (fun x : ℝ => x ^ r) := by
  have h1 : (fun x : ℝ => ((F x : ℂ) - 0)) =O[atTop] (fun x => F x) := by
    refine IsBigO.of_bound 1 (Eventually.of_forall fun x => ?_)
    simp [Complex.norm_real]
  exact h1.trans (hdec.trans (isLittleO_exp_neg_mul_rpow_atTop hc r).isBigO)

noncomputable def selfDualPair (F : ℝ → ℝ) (hcont : ContinuousOn F (Ioi 0))
    (hFE : ∀ x : ℝ, 0 < x → F (1 / x) = -(x ^ 2) * F x) {c : ℝ} (hc : 0 < c)
    (hdec : (fun x => F x) =O[atTop] (fun x => Real.exp (-c * x))) : WeakFEPair ℂ where
  f x := (F x : ℂ)
  g x := (F x : ℂ)
  k := 2
  ε := -1
  f₀ := 0
  g₀ := 0
  hf_int := (Complex.continuous_ofReal.comp_continuousOn hcont).locallyIntegrableOn measurableSet_Ioi
  hg_int := (Complex.continuous_ofReal.comp_continuousOn hcont).locallyIntegrableOn measurableSet_Ioi
  hk := by norm_num
  hε := by norm_num
  h_feq x hx := by
    have hx' : (0 : ℝ) < x := hx
    rw [hFE x hx', smul_eq_mul, show (x ^ (2 : ℝ)) = x ^ (2 : ℕ) by norm_cast]
    push_cast; ring
  hf_top r := kernel_top_bigO F hc hdec r
  hg_top r := kernel_top_bigO F hc hdec r

theorem selfDualPair_f (F : ℝ → ℝ) (hcont : ContinuousOn F (Ioi 0))
    (hFE : ∀ x : ℝ, 0 < x → F (1 / x) = -(x ^ 2) * F x) {c : ℝ} (hc : 0 < c)
    (hdec : (fun x => F x) =O[atTop] (fun x => Real.exp (-c * x))) :
    (selfDualPair F hcont hFE hc hdec).g = (selfDualPair F hcont hFE hc hdec).f ∧
    (selfDualPair F hcont hFE hc hdec).f₀ = 0 ∧ (selfDualPair F hcont hFE hc hdec).g₀ = 0 ∧
    (selfDualPair F hcont hFE hc hdec).k = 2 ∧ (selfDualPair F hcont hFE hc hdec).ε = -1 ∧
    ∀ x, (selfDualPair F hcont hFE hc hdec).f x = (F x : ℂ) :=
  ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

theorem logF_integrableOn_Ioi_one (F : ℝ → ℝ) (hcont : ContinuousOn F (Ioi 0)) {c : ℝ} (hc : 0 < c)
    (hdec : (fun x => F x) =O[atTop] (fun x => Real.exp (-c * x))) :
    IntegrableOn (fun t => Real.log t * F t) (Ioi 1) := by
  have hco : ContinuousOn (fun t => Real.log t * F t) (Ici 1) := by
    refine ContinuousOn.mul ?_ (hcont.mono fun x (hx : 1 ≤ x) => show 0 < x by linarith)
    exact Real.continuousOn_log.mono fun x (hx : 1 ≤ x) => by
      simp only [mem_compl_iff, mem_singleton_iff]; linarith
  refine integrable_of_isBigO_exp_neg (b := c / 2) (by linarith) hco ?_
  have hl : (fun t => Real.log t) =O[atTop] (fun t => Real.exp (c / 2 * t)) :=
    isLittleO_log_id_atTop.isBigO.trans
      (((isLittleO_pow_exp_pos_mul_atTop 1 (by linarith : 0 < c / 2)).isBigO).congr_left fun t => pow_one t)
  refine (hl.mul hdec).congr_right fun t => ?_
  rw [← Real.exp_add]; ring_nf

theorem logF_integrableOn (F : ℝ → ℝ) (hcont : ContinuousOn F (Ioi 0))
    (hFE : ∀ x : ℝ, 0 < x → F (1 / x) = -(x ^ 2) * F x) {c : ℝ} (hc : 0 < c)
    (hdec : (fun x => F x) =O[atTop] (fun x => Real.exp (-c * x))) :
    IntegrableOn (fun t => Real.log t * F t) (Ioi 0) := by
  set g : ℝ → ℝ := fun t => Real.log t * F t with hg
  have hi1 := logF_integrableOn_Ioi_one F hcont hc hdec
  set h : ℝ → ℝ := (Ioi (1 : ℝ)).indicator g with hh
  have hhI : IntegrableOn h (Ioi 0) := by
    have : Integrable h := (integrable_indicator_iff measurableSet_Ioi).2 hi1
    exact this.integrableOn
  have ht := (integrableOn_Ioi_comp_rpow_iff' h (p := -1) (by norm_num)).2 hhI
  have hlow : IntegrableOn g (Ioc 0 1) := by
    have ht' : IntegrableOn (fun x : ℝ => x ^ ((-1 : ℝ) - 1) • h (x ^ (-1 : ℝ))) (Ioc 0 1) :=
      ht.mono_set Ioc_subset_Ioi_self
    refine ht'.congr_fun (fun x hx => ?_) measurableSet_Ioc
    obtain ⟨hx0, hx1⟩ := hx
    have hinv : x ^ (-1 : ℝ) = 1 / x := by rw [Real.rpow_neg_one, one_div]
    have hp : x ^ ((-1 : ℝ) - 1) = 1 / x ^ 2 := by
      rw [show (-1 : ℝ) - 1 = -(2 : ℕ) by norm_num, Real.rpow_neg hx0.le, Real.rpow_natCast, one_div]
    simp only [smul_eq_mul, hinv, hp, hh, hg]
    rcases eq_or_lt_of_le hx1 with rfl | hlt
    · simp
    · have hm : (1 / x) ∈ Ioi (1 : ℝ) := by
        show 1 < 1 / x; rw [lt_div_iff₀ hx0]; linarith
      rw [Set.indicator_of_mem hm, hFE x hx0, one_div x, Real.log_inv]
      have : x ^ 2 ≠ 0 := by positivity
      field_simp
  have := hlow.union hi1
  rwa [Ioc_union_Ioi_eq_Ioi zero_le_one] at this

/-- THE E_5 PAIR WIRING, any kernel in race normalization: a real kernel Fr with the root-number -1 law
    Fr(1/x) = -(M x²) Fr(M x) (from G(x) = -M F(M x) and the cmFEPair FE), continuous, exponentially decaying, with
    q-series Fr(x) = κ Σ a_k e^{-(c/√M)(k+1) x} and Mellin match mellin Fr · Gr = L on Re s > 3/2, yields every
    PAIR hypothesis of E5_weakBSD_of_pair (for the normalized kernel F t = κ⁻¹ Fr(√M t)). -/
theorem pair_of_scaled_kernel (Fr : ℝ → ℝ) (M κ c : ℝ) (hM : 0 < M) (hκ : κ ≠ 0) (hc : 0 < c)
    (a : ℕ → ℝ) (Lfun Gr : ℂ → ℂ)
    (hcont : ContinuousOn Fr (Ioi 0))
    (hFE : ∀ x : ℝ, 0 < x → Fr (1 / x) = -(M * x ^ 2) * Fr (M * x))
    {d : ℝ} (hd : 0 < d) (hdec : (fun x => Fr x) =O[atTop] (fun x => Real.exp (-d * x)))
    (hser : ∀ x : ℝ, 0 < x → Fr x = κ * ∑' k : ℕ, a k * Real.exp (-(c / Real.sqrt M * (k + 1) * x)))
    (hGr : Differentiable ℂ Gr) (hGr1 : Gr 1 ≠ 0)
    (hmatch : ∀ s : ℂ, 3 / 2 < s.re → mellin (fun x => (Fr x : ℂ)) s * Gr s = Lfun s) :
    ∃ (P : WeakFEPair ℂ) (G : ℂ → ℂ) (F : ℝ → ℝ),
      P.g = P.f ∧ P.f₀ = 0 ∧ P.g₀ = 0 ∧ P.k = 2 ∧ P.ε = -1 ∧
      Differentiable ℂ G ∧ G 1 ≠ 0 ∧ (∀ s : ℂ, 3 / 2 < s.re → P.Λ s * G s = Lfun s) ∧
      (∀ x, P.f x = (F x : ℂ)) ∧ (∀ x : ℝ, 0 < x → F (1 / x) = -(x ^ 2) * F x) ∧
      IntegrableOn (fun t => Real.log t * F t) (Ioi 0) ∧
      (∀ t : ℝ, 1 < t → F t = ∑' k : ℕ, a k * Real.exp (-(c * (k + 1) * t))) := by
  set u := Real.sqrt M with hu
  have hu0 : 0 < u := Real.sqrt_pos.mpr hM
  have huu : u * u = M := Real.mul_self_sqrt hM.le
  set F : ℝ → ℝ := fun t => κ⁻¹ * Fr (u * t) with hFdef
  -- continuity
  have hmap : Set.MapsTo (fun t : ℝ => u * t) (Ioi 0) (Ioi 0) := fun t ht => by
    have : (0 : ℝ) < t := ht
    show 0 < u * t; positivity
  have hcF : ContinuousOn F (Ioi 0) :=
    continuousOn_const.mul (hcont.comp (continuous_const.mul continuous_id).continuousOn hmap)
  -- unit FE
  have hFEF : ∀ x : ℝ, 0 < x → F (1 / x) = -(x ^ 2) * F x := by
    intro x hx
    have hy : 0 < x / u := by positivity
    have h := hFE (x / u) hy
    have e1 : 1 / (x / u) = u * (1 / x) := by field_simp
    have e2 : M * (x / u) = u * x := by rw [← huu]; field_simp
    have e3 : M * (x / u) ^ 2 = x ^ 2 := by rw [← huu]; field_simp
    rw [e1, e2, e3] at h
    simp only [hFdef]
    rw [h]; ring
  -- decay
  have hdecF : (fun x => F x) =O[atTop] (fun x => Real.exp (-(d * u) * x)) := by
    have ht : Tendsto (fun x : ℝ => u * x) atTop atTop := tendsto_id.const_mul_atTop hu0
    have h1 := (hdec.comp_tendsto ht).const_mul_left κ⁻¹
    refine h1.congr_left (fun x => rfl) |>.congr_right (fun x => ?_)
    simp only [Function.comp]; ring_nf
  have hdu : 0 < d * u := by positivity
  -- q-series
  have hserF : ∀ t : ℝ, 1 < t → F t = ∑' k : ℕ, a k * Real.exp (-(c * (k + 1) * t)) := by
    intro t ht
    simp only [hFdef]
    rw [hser (u * t) (by positivity), ← mul_assoc, inv_mul_cancel₀ hκ, one_mul]
    congr 1; funext k; congr 2
    field_simp
  -- the pair
  refine ⟨selfDualPair F hcF hFEF hdu hdecF, fun s => (κ : ℂ) * (u : ℂ) ^ s * Gr s, F, ?_⟩
  obtain ⟨hfg, h0, hg, hk, he, hf⟩ := selfDualPair_f F hcF hFEF hdu hdecF
  have huC : (u : ℂ) ≠ 0 := by exact_mod_cast hu0.ne'
  refine ⟨hfg, h0, hg, hk, he, ?_, ?_, ?_, hf, hFEF, logF_integrableOn F hcF hFEF hdu hdecF, hserF⟩
  · exact (differentiable_const _).mul ((differentiable_id.const_cpow (Or.inl huC))) |>.mul hGr
  · refine mul_ne_zero (mul_ne_zero (by exact_mod_cast hκ) ?_) hGr1
    rw [Complex.cpow_one]; exact huC
  · intro s hs
    rw [WeakFEPair.Λ_eq_mellin_of_zero' _ h0 hg]
    have hfun : (selfDualPair F hcF hFEF hdu hdecF).f = fun x => ((κ⁻¹ : ℝ) : ℂ) • ((Fr (u * x) : ℝ) : ℂ) := by
      funext x; rw [hf x]; simp only [hFdef, smul_eq_mul]; push_cast; ring
    rw [hfun, mellin_const_smul, mellin_comp_mul_left (fun x => ((Fr x : ℝ) : ℂ)) s hu0]
    rw [← hmatch s hs]
    have hcp : (u : ℂ) ^ (-s) * (u : ℂ) ^ s = 1 := by
      rw [Complex.cpow_neg, inv_mul_cancel₀]
      rw [Complex.cpow_def_of_ne_zero huC]; exact Complex.exp_ne_zero _
    simp only [smul_eq_mul]
    push_cast
    have hκC : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ
    calc (κ : ℂ)⁻¹ * ((u : ℂ) ^ (-s) * mellin (fun x => ((Fr x : ℝ) : ℂ)) s) * ((κ : ℂ) * (u : ℂ) ^ s * Gr s)
        = ((κ : ℂ)⁻¹ * κ) * ((u : ℂ) ^ (-s) * (u : ℂ) ^ s) * (mellin (fun x => ((Fr x : ℝ) : ℂ)) s * Gr s) := by
          ring
      _ = mellin (fun x => ((Fr x : ℝ) : ℂ)) s * Gr s := by rw [inv_mul_cancel₀ hκC, hcp]; ring

end KBridge


/-- THE GAP REDUCED TO KERNEL FACTS, any curve W over ℚ: a real theta kernel Fr in race normalization
    (Fr(1/x) = -(M x²) Fr(M x)), continuous, exponentially decaying, whose q-series is κ Σ a_k e^{-(c/√M)(k+1)x} with
    a_k = W.LFunction (k+1) (|a_k| ≤ (k+1)²), whose Mellin transform times an entire Gr (Gr 1 ≠ 0) is W's L-series on
    Re s > 3/2, plus a numeric head/tail certificate at rate c and rank 1 ⇒ WeakBSD W. For each congruent curve the
    remaining input is exactly its kernel's FE and q-series (the n = 5 instance is kernel-CLEAN). -/
theorem weakBSD_of_kernel_cert (W : WeierstrassCurve ℚ) (Fr : ℝ → ℝ) (M κ c : ℝ) (hM : 0 < M) (hκ : κ ≠ 0)
    (hc : 0 < c) (Gr : ℂ → ℂ)
    (hcont : ContinuousOn Fr (Set.Ioi 0))
    (hFE : ∀ x : ℝ, 0 < x → Fr (1 / x) = -(M * x ^ 2) * Fr (M * x))
    {d : ℝ} (hd : 0 < d) (hdec : (fun x => Fr x) =O[Filter.atTop] (fun x => Real.exp (-d * x)))
    (hser : ∀ x : ℝ, 0 < x → Fr x = κ * ∑' k : ℕ, ((W.LFunction (k + 1) : ℤ) : ℝ) *
      Real.exp (-(c / Real.sqrt M * (k + 1) * x)))
    (hGr : Differentiable ℂ Gr) (hGr1 : Gr 1 ≠ 0)
    (hmatch : ∀ s : ℂ, 3 / 2 < s.re → mellin (fun x => (Fr x : ℂ)) s * Gr s = W.toAffine.LSeries s)
    (ha : ∀ k : ℕ, |((W.LFunction (k + 1) : ℤ) : ℝ)| ≤ ((k : ℝ) + 1) ^ 2)
    (K : ℕ) (lo T : ℝ)
    (hhead : lo ≤ ∑ k ∈ Finset.range K, ((W.LFunction (k + 1) : ℤ) : ℝ) *
      ∫ t in Set.Ioi (1 : ℝ), Real.log t * Real.exp (-(c * (k + 1) * t)))
    (htail : ∀ m, ∑ j ∈ Finset.range m, |((W.LFunction (j + K + 1) : ℤ) : ℝ)| *
      ∫ t in Set.Ioi (1 : ℝ), Real.log t * Real.exp (-(c * ((j + K : ℕ) + 1) * t)) ≤ T)
    (hlt : T < lo)
    (hrank : Module.finrank ℤ W.toAffine.Point = 1) :
    WeierstrassCurve.Affine.NumberField.WeakBSD W.toAffine := by
  obtain ⟨P, G, F, hfg, h0, hg, hk, he, hG, hG1, hm, hF, hFEF, hint, hserF⟩ :=
    pair_of_scaled_kernel Fr M κ c hM hκ hc (fun k => ((W.LFunction (k + 1) : ℤ) : ℝ)) W.toAffine.LSeries Gr
      hcont hFE hd hdec hser hGr hGr1 hmatch
  exact weakBSD_of_T_cert W P G hfg h0 hg hk he hG hG1 hm F hF hFEF hint c hc ha hserF K lo T hhead htail hlt hrank

#print axioms weakBSD_of_kernel_cert


/-- THE SHRUNK GAP (per n, kernel facts only): the congruent curve's theta kernel in race normalization with its FE,
    continuity, decay, q-series in W's own coefficients, Mellin match to W's L-series, coefficient bound, and the
    numeric head/tail certificate. No pair, no analytic order, no assembly - all of that is proved. -/
theorem En_kernel_gap (W : WeierstrassCurve ℚ) (n : ℕ) (hW : W = ⟨0, 0, 0, -((n : ℚ) ^ 2), 0⟩) (hn : Squarefree n)
    (h4 : n % 4 = 1) (hrank : Module.finrank ℤ W.toAffine.Point = 1) :
    ∃ (Fr : ℝ → ℝ) (M κ c d : ℝ) (Gr : ℂ → ℂ) (K : ℕ) (lo T : ℝ),
      0 < M ∧ κ ≠ 0 ∧ 0 < c ∧ 0 < d ∧ ContinuousOn Fr (Set.Ioi 0) ∧
      (∀ x : ℝ, 0 < x → Fr (1 / x) = -(M * x ^ 2) * Fr (M * x)) ∧
      ((fun x => Fr x) =O[Filter.atTop] (fun x => Real.exp (-d * x))) ∧
      (∀ x : ℝ, 0 < x → Fr x = κ * ∑' k : ℕ, ((W.LFunction (k + 1) : ℤ) : ℝ) *
        Real.exp (-(c / Real.sqrt M * (k + 1) * x))) ∧
      Differentiable ℂ Gr ∧ Gr 1 ≠ 0 ∧
      (∀ s : ℂ, 3 / 2 < s.re → mellin (fun x => (Fr x : ℂ)) s * Gr s = W.toAffine.LSeries s) ∧
      (∀ k : ℕ, |((W.LFunction (k + 1) : ℤ) : ℝ)| ≤ ((k : ℝ) + 1) ^ 2) ∧
      lo ≤ ∑ k ∈ Finset.range K, ((W.LFunction (k + 1) : ℤ) : ℝ) *
        ∫ t in Set.Ioi (1 : ℝ), Real.log t * Real.exp (-(c * (k + 1) * t)) ∧
      (∀ m, ∑ j ∈ Finset.range m, |((W.LFunction (j + K + 1) : ℤ) : ℝ)| *
        ∫ t in Set.Ioi (1 : ℝ), Real.log t * Real.exp (-(c * ((j + K : ℕ) + 1) * t)) ≤ T) ∧ T < lo := by
  sorry

/-- THE FROZEN FAMILY TARGET, rank-one branch, now reduced to En_kernel_gap (kernel facts only). -/
theorem congruent_family_weakBSD_rank_one' (W : WeierstrassCurve ℚ) (n : ℕ)
    (hW : W = ⟨0, 0, 0, -((n : ℚ) ^ 2), 0⟩) (hn : Squarefree n) (h4 : n % 4 = 1)
    (hrank : Module.finrank ℤ W.toAffine.Point = 1) :
    WeierstrassCurve.Affine.NumberField.WeakBSD W.toAffine := by
  obtain ⟨Fr, M, κ, c, d, Gr, K, lo, T, hM, hκ, hc, hd, hcont, hFE, hdec, hser, hGr, hGr1, hmatch, ha, hhead, htail,
    hlt⟩ := En_kernel_gap W n hW hn h4 hrank
  exact weakBSD_of_kernel_cert W Fr M κ c hM hκ hc Gr hcont hFE hd hdec hser hGr hGr1 hmatch ha K lo T hhead htail hlt
    hrank

#print axioms congruent_family_weakBSD_rank_one'

/- /kbk process r2: THE FAMILY TARGET on the main session's own file, with the gap restricted to the provable
class (n ≡ 5 mod 8, root number -1). Infinitude via Dirichlet is a real proof; per-n work routed through
weakBSD_of_kernel_cert. OPEN only at En_kernel_gap5 (kernel facts per n) and the rank hypothesis. -/
def famP : Set ℕ := {n | n.Prime ∧ n % 8 = 5}

theorem famP_infinite : famP.Infinite := by
  refine Set.infinite_iff_exists_gt.mpr (fun N => ?_)
  obtain ⟨p, hgt, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_eq_mod (q := 8) (a := 5) (by decide) N
  refine ⟨p, ⟨hp, ?_⟩, hgt⟩
  have := congrArg ZMod.val hmod
  rwa [ZMod.val_natCast] at this

/-- THE GAP, corrected: kernel facts for E_n, n prime ≡ 5 mod 8 (ε = -1 class). -/
theorem En_kernel_gap5 (W : WeierstrassCurve ℚ) (n : ℕ) (hW : W = ⟨0, 0, 0, -((n : ℚ) ^ 2), 0⟩)
    (hn : n ∈ famP) (hrank : Module.finrank ℤ W.toAffine.Point = 1) :
    ∃ (Fr : ℝ → ℝ) (M κ c d : ℝ) (Gr : ℂ → ℂ) (K : ℕ) (lo T : ℝ),
      0 < M ∧ κ ≠ 0 ∧ 0 < c ∧ 0 < d ∧ ContinuousOn Fr (Set.Ioi 0) ∧
      (∀ x : ℝ, 0 < x → Fr (1 / x) = -(M * x ^ 2) * Fr (M * x)) ∧
      ((fun x => Fr x) =O[Filter.atTop] (fun x => Real.exp (-d * x))) ∧
      (∀ x : ℝ, 0 < x → Fr x = κ * ∑' k : ℕ, ((W.LFunction (k + 1) : ℤ) : ℝ) *
        Real.exp (-(c / Real.sqrt M * (k + 1) * x))) ∧
      Differentiable ℂ Gr ∧ Gr 1 ≠ 0 ∧
      (∀ s : ℂ, 3 / 2 < s.re → mellin (fun x => (Fr x : ℂ)) s * Gr s = W.toAffine.LSeries s) ∧
      (∀ k : ℕ, |((W.LFunction (k + 1) : ℤ) : ℝ)| ≤ ((k : ℝ) + 1) ^ 2) ∧
      lo ≤ ∑ k ∈ Finset.range K, ((W.LFunction (k + 1) : ℤ) : ℝ) *
        ∫ t in Set.Ioi (1 : ℝ), Real.log t * Real.exp (-(c * (k + 1) * t)) ∧
      (∀ m, ∑ j ∈ Finset.range m, |((W.LFunction (j + K + 1) : ℤ) : ℝ)| *
        ∫ t in Set.Ioi (1 : ℝ), Real.log t * Real.exp (-(c * ((j + K : ℕ) + 1) * t)) ≤ T) ∧ T < lo := by
  obtain ⟨hp, h8⟩ := hn
  have hsq : Squarefree n := hp.squarefree
  have h4 : n % 4 = 1 := by omega
  sorry

/-- **THE FAMILY TARGET (rank-one branch)**: infinitely many primes n ≡ 5 mod 8, and every E_n with rank 1
    satisfies weak BSD. OPEN only at En_kernel_gap5. -/
theorem congruent_family_weakBSD_5mod8 : famP.Infinite ∧
    ∀ n ∈ famP, ∀ W : WeierstrassCurve ℚ, W = ⟨0, 0, 0, -((n : ℚ) ^ 2), 0⟩ →
      Module.finrank ℤ W.toAffine.Point = 1 → WeierstrassCurve.Affine.NumberField.WeakBSD W.toAffine := by
  refine ⟨famP_infinite, fun n hn W hW hrank => ?_⟩
  obtain ⟨Fr, M, κ, c, d, Gr, K, lo, T, hM, hκ, hc, hd, hcont, hFE, hdec, hser, hGr, hGr1, hmatch, ha, hhead, htail,
    hlt⟩ := En_kernel_gap5 W n hW hn hrank
  exact weakBSD_of_kernel_cert W Fr M κ c hM hκ hc Gr hcont hFE hd hdec hser hGr hGr1 hmatch ha K lo T hhead htail hlt
    hrank

#print axioms famP_infinite
#print axioms congruent_family_weakBSD_5mod8
