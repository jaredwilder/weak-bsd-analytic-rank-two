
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
