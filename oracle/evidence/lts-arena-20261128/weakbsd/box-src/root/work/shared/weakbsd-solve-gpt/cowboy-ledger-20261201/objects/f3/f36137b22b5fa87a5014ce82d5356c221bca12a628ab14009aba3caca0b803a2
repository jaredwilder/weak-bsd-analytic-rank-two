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
