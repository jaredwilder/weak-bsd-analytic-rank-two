
/- /solve#2 step 1: THE ANTI-SELF-DUAL FORM. The χ-twisted block sums are WeakFEPairs with ε = +1 and g = -f
(the twist flips the partner, not the sign). Same rank-one analytic close: Λ(1) = 0, Λ'(1) = 2·∫₁^∞ log·F. -/

theorem antiselfdual_symm_Λ (P : WeakFEPair ℂ) (hfg : P.g = -P.f) (h0 : P.f₀ = 0) (hg : P.g₀ = 0) (s : ℂ) :
    P.symm.Λ s = -P.Λ s := by
  rw [WeakFEPair.Λ_eq_mellin_of_zero' P.symm (by simp [hg]) (by simp [h0]),
    WeakFEPair.Λ_eq_mellin_of_zero' P h0 hg]
  show mellin P.g s = -mellin P.f s
  rw [hfg]
  unfold mellin
  rw [← integral_neg]
  congr 1; ext t; simp

theorem antiselfdual_Λ_one_eq_zero (P : WeakFEPair ℂ) (hfg : P.g = -P.f) (h0 : P.f₀ = 0) (hg : P.g₀ = 0)
    (hk : P.k = 2) (he : P.ε = 1) : P.Λ 1 = 0 := by
  have hfe := P.functional_equation 1
  have hk' : ((P.k : ℝ) : ℂ) - 1 = 1 := by rw [hk]; norm_num
  rw [hk', antiselfdual_symm_Λ P hfg h0 hg, he] at hfe
  have : P.Λ 1 = -P.Λ 1 := by simpa using hfe
  have h2 : (2 : ℂ) * P.Λ 1 = 0 := by linear_combination this
  simpa using h2

theorem antiselfdual_deriv_eq_two_tail (P : WeakFEPair ℂ) (hfg : P.g = -P.f) (h0 : P.f₀ = 0) (hg : P.g₀ = 0)
    (hk : P.k = 2) (he : P.ε = 1) (F : ℝ → ℝ) (hF : ∀ x, P.f x = (F x : ℂ)) :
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
    rw [hfg, he, hk, Pi.neg_apply, hF, hF, smul_eq_mul, one_div] at h
    have hr : F x⁻¹ = -(x ^ (2 : ℝ)) * F x := by
      have h' : ((F x⁻¹ : ℝ) : ℂ) = ((-(x ^ (2 : ℝ)) * F x : ℝ) : ℂ) := by rw [h]; push_cast; ring
      exact_mod_cast h'
    rw [hr, Real.log_inv, show x ^ (2 : ℝ) = x ^ 2 by norm_cast]
    ring
  rw [hm, integral_complex_ofReal, fold_total hfe hint]

/-- THE RANK-ONE ANALYTIC CLOSE FOR TWISTED BLOCK SUMS (ε = +1, g = -f): order 1 iff the tail integral ≠ 0. -/
theorem antiselfdual_order_one_of_tail_ne (P : WeakFEPair ℂ) (hfg : P.g = -P.f) (h0 : P.f₀ = 0) (hg : P.g₀ = 0)
    (hk : P.k = 2) (he : P.ε = 1) (F : ℝ → ℝ) (hF : ∀ x, P.f x = (F x : ℂ))
    (hT : (∫ x in Ioi (1 : ℝ), Real.log x * F x) ≠ 0) : meromorphicOrderAt P.Λ 1 = 1 := by
  have hdiff : Differentiable ℂ P.Λ := fun s => P.differentiableAt_Λ (Or.inr h0) (Or.inr hg)
  refine order_one_of_deriv hdiff (antiselfdual_Λ_one_eq_zero P hfg h0 hg hk he) ?_
  rw [antiselfdual_deriv_eq_two_tail P hfg h0 hg hk he F hF]
  exact_mod_cast mul_ne_zero two_ne_zero hT
