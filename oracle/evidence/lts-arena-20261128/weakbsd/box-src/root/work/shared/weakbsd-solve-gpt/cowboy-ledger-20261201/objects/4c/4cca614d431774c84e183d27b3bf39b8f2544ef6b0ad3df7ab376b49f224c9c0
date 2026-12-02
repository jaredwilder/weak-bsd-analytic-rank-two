import Mathlib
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



/-- envelope: |a k| w_k ≤ (4/c²) e^{-c}^(k+1) when |a k| ≤ k+1, w_k = ∫_(1,∞) log t e^{-c(k+1)t}. -/
theorem w1_env (a : ℕ → ℝ) (c : ℝ) (hc : 0 < c) (ha : ∀ k, |a k| ≤ k + 1) (k : ℕ) :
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
      ≤ ((k : ℝ) + 1) * (4 * Real.exp (-(c * (k + 1))) / (c * (k + 1)) ^ 2) :=
        mul_le_mul (ha k) hw hw0 (by positivity)
    _ = (4 / c ^ 2) * Real.exp (-(c * (k + 1))) / (k + 1) := by field_simp
    _ ≤ (4 / c ^ 2) * Real.exp (-(c * (k + 1))) := by
        rw [div_le_iff₀ (by positivity)]
        have : 0 ≤ (4 / c ^ 2) * Real.exp (-(c * (k + 1))) := by positivity
        nlinarith

/-- THE RANK-ONE ANALYTIC CLOSE FROM THE T_n CERTIFICATE, any self-dual ε = -1 weight-2 pair whose real kernel is a
    q-series Σ a_k e^{-c(k+1)t} on (1,∞) with |a_k| ≤ k+1: a head lower bound lo on Σ_{k<K} a_k w_k and a tail bound
    T < lo (w_k = ∫_(1,∞) log t e^{-c(k+1)t}) give analytic order EXACTLY 1 at s = 1. This is certify_T.py, in the kernel. -/
theorem rank_one_of_T_cert (P : WeakFEPair ℂ) (hfg : P.g = P.f) (h0 : P.f₀ = 0) (hg : P.g₀ = 0)
    (hk : P.k = 2) (he : P.ε = -1) (F : ℝ → ℝ) (hF : ∀ x, P.f x = (F x : ℂ))
    (hFE : ∀ x : ℝ, 0 < x → F (1 / x) = -(x ^ 2) * F x)
    (hint : IntegrableOn (fun t => Real.log t * F t) (Ioi 0))
    (a : ℕ → ℝ) (c : ℝ) (hc : 0 < c) (ha : ∀ k, |a k| ≤ k + 1)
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
