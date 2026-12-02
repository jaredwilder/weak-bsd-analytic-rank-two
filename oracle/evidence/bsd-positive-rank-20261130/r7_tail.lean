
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
