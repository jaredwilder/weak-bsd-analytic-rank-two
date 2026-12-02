import Mathlib
/-! e5p_bridge: a general self-dual eps = -1 weight-2 WeakFEPair from any real kernel with the
    functional equation F(1/x) = -x^2 F(x) and exponential decay, plus the log-moment integrability. -/
open Filter Asymptotics MeasureTheory Set Real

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

#print axioms selfDualPair_f
#print axioms logF_integrableOn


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

#print axioms pair_of_scaled_kernel
