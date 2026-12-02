import E41Analytic
/-! E41 BRIDGE, analytic core (sign +1): the E41 analytic package with its constants exposed and its normalizer
nonvanishing on Re s > 0; the sign-PLUS self-dual weight-2 pair; Λ entire with Λ(2 - s) = Λ(s);
Λ''(1) = 2 ∫_(1,∞) log² t · F t; and the meromorphic L / analytic G split Λ = G · L. -/
set_option maxHeartbeats 4000000
open HurwitzZeta Filter Asymptotics MeasureTheory Set
open scoped Topology

namespace B41

/-- P41_En_real_kernel with M and c exposed (same proof). -/
theorem real_kernel_c (n : ℕ) (hn : n.Prime ∧ n % 8 = 1) (W E : WeierstrassCurve ℚ)
    (hW : ∀ m : ℕ, m ≠ 0 → W.LFunction m = jacobiSym (m : ℤ) n * E.LFunction m)
    (hE : ∀ m : ℕ, E.LFunction m = hcE m) :
    ∃ (Fr : ℝ → ℝ) (M κ c : ℝ), M = 2 * ((4 * n : ℕ) : ℝ) ^ 2 ∧ c = 2 * Real.pi / Real.sqrt M ∧
      0 < M ∧ κ ≠ 0 ∧ 0 < c ∧
      (∀ x : ℝ, 0 < x → Fr (1 / x) = (M * x ^ 2) * Fr (M * x)) ∧
      (∀ x : ℝ, 0 < x → Fr x = κ * ∑' k : ℕ, ((W.LFunction (k + 1) : ℤ) : ℝ) *
        Real.exp (-(c / Real.sqrt M * (k + 1) * x))) ∧
      (∀ x : ℝ, 0 < x → blockF (famS n) (famW n) (4 * n) x = (Fr x : ℂ)) := by
  have hN : (0 : ℝ) < ((4 * n : ℕ) : ℝ) := by have := hn.1.pos; exact_mod_cast (show 0 < 4 * n by omega)
  set M : ℝ := 2 * ((4 * n : ℕ) : ℝ) ^ 2 with hMdef
  have hM : 0 < M := by positivity
  set Fr : ℝ → ℝ := fun x => (1 / ((4 * n : ℕ) : ℝ)) * ∑' k : ℕ, ((W.LFunction (k + 1) : ℤ) : ℝ) *
    Real.exp (-(2 * Real.pi * (k + 1) * (x / M))) with hFr
  have key : ∀ y : ℝ, 0 < y → blockF (famS n) (famW n) (4 * n) y = (Fr y : ℂ) := by
    intro y hy
    have h := P41_En_qseries_L n hn W E hW hE (x := y / M) (by positivity)
    rw [show 2 * ((4 * n : ℕ) : ℝ) ^ 2 * (y / M) = y by rw [hMdef]; field_simp] at h
    rw [h, hFr]
    push_cast
    try rfl
  refine ⟨Fr, M, 1 / ((4 * n : ℕ) : ℝ), 2 * Real.pi / Real.sqrt M, hMdef, rfl, hM, by positivity,
    by positivity, ?_, ?_, key⟩
  · intro x hx
    have hFE := P41_fam_kernel_FE_v8 n hn hx
    rw [key _ (by positivity), key _ (by positivity), ← hMdef] at hFE
    have : ((Fr (1 / x) : ℝ) : ℂ) = (((M * x ^ 2) * Fr (M * x) : ℝ) : ℂ) := by
      rw [hFE]; push_cast; ring
    exact_mod_cast this
  · intro x hx
    simp only [hFr]
    congr 1
    refine tsum_congr (fun k => ?_)
    congr 2
    have hs : Real.sqrt M * Real.sqrt M = M := Real.mul_self_sqrt hM.le
    have hs0 : Real.sqrt M ≠ 0 := (Real.sqrt_pos.mpr hM).ne'
    field_simp
    rw [Real.sq_sqrt hM.le]

/-- P41_En_analytic_package with M, c exposed and the normalizer Gr nonvanishing on Re s > 0. -/
theorem package_c (n : ℕ) (hn : n.Prime ∧ n % 8 = 1) (W E : WeierstrassCurve ℚ)
    (hW : ∀ m : ℕ, m ≠ 0 → W.LFunction m = jacobiSym (m : ℤ) n * E.LFunction m)
    (hE : ∀ m : ℕ, E.LFunction m = hcE m) (hL : ∀ m : ℕ, |W.LFunction m| ≤ (m : ℤ) ^ 2) :
    ∃ (Fr : ℝ → ℝ) (M κ c d : ℝ) (Gr : ℂ → ℂ),
      M = 2 * ((4 * n : ℕ) : ℝ) ^ 2 ∧ c = 2 * Real.pi / Real.sqrt M ∧
      0 < M ∧ κ ≠ 0 ∧ 0 < c ∧ 0 < d ∧ ContinuousOn Fr (Set.Ioi 0) ∧
      (∀ x : ℝ, 0 < x → Fr (1 / x) = (M * x ^ 2) * Fr (M * x)) ∧
      ((fun x => Fr x) =O[atTop] (fun x => Real.exp (-d * x))) ∧
      (∀ x : ℝ, 0 < x → Fr x = κ * ∑' k : ℕ, ((W.LFunction (k + 1) : ℤ) : ℝ) *
        Real.exp (-(c / Real.sqrt M * (k + 1) * x))) ∧
      Differentiable ℂ Gr ∧ (∀ s : ℂ, 0 < s.re → Gr s ≠ 0) ∧
      (∀ s : ℂ, 3 / 2 < s.re → mellin (fun x => (Fr x : ℂ)) s * Gr s = W.toAffine.LSeries s) := by
  obtain ⟨Fr, M, κ, c, hMv, hcv, hM, hκ, hc, hFE, hser, key⟩ := real_kernel_c n hn W E hW hE
  have ha : 0 < c / Real.sqrt M := div_pos hc (Real.sqrt_pos.mpr hM)
  have hb : ∀ k : ℕ, |((W.LFunction (k + 1) : ℤ) : ℝ)| ≤ ((k : ℝ) + 1) ^ 2 := by
    intro k
    have h := hL (k + 1)
    have h' : |((W.LFunction (k + 1) : ℤ) : ℝ)| ≤ (((k + 1 : ℕ) : ℤ) : ℝ) ^ 2 := by exact_mod_cast h
    simpa using h'
  have hcont : ContinuousOn Fr (Set.Ioi 0) :=
    (continuousOn_const.mul (series_contOn _ hb _ ha)).congr (fun x hx => hser x hx)
  have hdec : (fun x => Fr x) =O[atTop] (fun x => Real.exp (-(c / Real.sqrt M) * x)) := by
    refine ((series_decay _ hb _ ha).const_mul_left κ).congr' ?_ (Eventually.of_forall fun _ => rfl)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact (hser x hx).symm
  set A : ℂ := (((((4 * (n : ℤ) : ℤ) : ℝ)) ^ 2 : ℝ) : ℂ) with hA
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn.1.pos
  have hN4 : (0 : ℝ) < ((4 * (n : ℤ) : ℤ) : ℝ) := by push_cast; linarith
  have hApos : (0 : ℝ) < (((4 * (n : ℤ) : ℤ) : ℝ)) ^ 2 := by positivity
  have hA0 : A ≠ 0 := by rw [hA]; exact_mod_cast hApos.ne'
  refine ⟨Fr, M, κ, c, c / Real.sqrt M, fun s => A ^ (-s) * GN n s, hMv, hcv, hM, hκ, hc, ha, hcont, hFE, hdec,
    hser, (differentiable_id.neg.const_cpow (Or.inl hA0)).mul (GN_differentiable n), ?_, ?_⟩
  · intro s hs
    refine mul_ne_zero ?_ ?_
    · rw [Complex.cpow_def_of_ne_zero hA0]; exact Complex.exp_ne_zero _
    · unfold GN Gnorm
      have hz : (0 : ℤ) < 4 * (n : ℤ) := by have : (0 : ℤ) < n := by exact_mod_cast hn.1.pos
                                            linarith
      refine mul_ne_zero (by exact_mod_cast hz.ne') (mul_ne_zero (Complex.exp_ne_zero _) ?_)
      exact inv_ne_zero (Complex.Gamma_ne_zero_of_re_pos hs)
  · intro s hs
    have hmel : mellin (fun x => (Fr x : ℂ)) s = mellin (blockF (famS n) (famW n) (4 * n)) s := by
      unfold mellin
      refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
      simp only
      rw [key t ht]
    rw [hmel, blockF_mellin n hn.1.pos s]
    have hc1 : A ^ s * A ^ (-s) = 1 := by rw [← Complex.cpow_add _ _ hA0]; simp
    show A ^ s * LamN n hn.1.pos s * (A ^ (-s) * GN n s) = _root_.LSeries (fun m => ((W.LFunction m : ℤ) : ℂ)) s
    calc A ^ s * LamN n hn.1.pos s * (A ^ (-s) * GN n s)
        = (A ^ s * A ^ (-s)) * (LamN n hn.1.pos s * GN n s) := by ring
      _ = _ := by rw [hc1, one_mul, P41_En_hB n hn W E hW hE hs]

/-- The E41 package, constants exposed: M = 2·164², c = 2π/√M. -/
theorem E41_package_c : ∃ (Fr : ℝ → ℝ) (M κ c d : ℝ) (Gr : ℂ → ℂ),
      M = 2 * ((4 * 41 : ℕ) : ℝ) ^ 2 ∧ c = 2 * Real.pi / Real.sqrt M ∧
      0 < M ∧ κ ≠ 0 ∧ 0 < c ∧ 0 < d ∧ ContinuousOn Fr (Set.Ioi 0) ∧
      (∀ x : ℝ, 0 < x → Fr (1 / x) = (M * x ^ 2) * Fr (M * x)) ∧
      ((fun x => Fr x) =O[atTop] (fun x => Real.exp (-d * x))) ∧
      (∀ x : ℝ, 0 < x → Fr x = κ * ∑' k : ℕ, (((EnT41.EnQ 41).LFunction (k + 1) : ℤ) : ℝ) *
        Real.exp (-(c / Real.sqrt M * (k + 1) * x))) ∧
      Differentiable ℂ Gr ∧ (∀ s : ℂ, 0 < s.re → Gr s ≠ 0) ∧
      (∀ s : ℂ, 3 / 2 < s.re → mellin (fun x => (Fr x : ℂ)) s * Gr s = (EnT41.EnQ 41).toAffine.LSeries s) := by
  haveI : Fact (Nat.Prime 41) := ⟨by norm_num⟩
  have hW : ∀ m : ℕ, m ≠ 0 → (EnT41.EnQ 41).LFunction m = jacobiSym (m : ℤ) 41 * E32Q.LFunction m := by
    intro m hm
    rw [← EnT41.χn_eq_jacobiSym 41 m]
    exact EnT41.En_coeff_match_chi 41 (by norm_num) m hm
  have hE : ∀ m : ℕ, E32Q.LFunction m = hcE m := fun m => E32_LFunction_eq_hc m
  exact package_c 41 ⟨by norm_num, by norm_num⟩ (EnT41.EnQ 41) E32Q hW hE E41_abs_le_sq

/-! ### The sign-plus self-dual pair. -/

noncomputable def plusPair (F : ℝ → ℝ) (hcont : ContinuousOn F (Ioi 0))
    (hFE : ∀ x : ℝ, 0 < x → F (1 / x) = (x ^ 2) * F x) {c : ℝ} (hc : 0 < c)
    (hdec : (fun x => F x) =O[atTop] (fun x => Real.exp (-c * x))) : WeakFEPair ℂ where
  f x := (F x : ℂ)
  g x := (F x : ℂ)
  k := 2
  ε := 1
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

/-- Sign-plus FE: Λ(2 - s) = Λ(s) for a self-dual weight-2 pair with ε = 1. -/
theorem plus_FE (P : WeakFEPair ℂ) (hfg : P.g = P.f) (h0 : P.f₀ = 0) (hg : P.g₀ = 0)
    (hk : P.k = 2) (he : P.ε = 1) (s : ℂ) : P.Λ (2 - s) = P.Λ s := by
  have hfe := P.functional_equation s
  rw [selfdual_symm_Λ P hfg h0 hg, he, one_smul, hk] at hfe
  simpa using hfe

/-- Sign-plus wiring of a scaled kernel (the pair_of_scaled_kernel analogue). -/
theorem plus_pair_of_scaled_kernel (Fr : ℝ → ℝ) (M κ c : ℝ) (hM : 0 < M) (hκ : κ ≠ 0)
    (a : ℕ → ℝ) (Lfun Gr : ℂ → ℂ)
    (hcont : ContinuousOn Fr (Ioi 0))
    (hFE : ∀ x : ℝ, 0 < x → Fr (1 / x) = (M * x ^ 2) * Fr (M * x))
    {d : ℝ} (hd : 0 < d) (hdec : (fun x => Fr x) =O[atTop] (fun x => Real.exp (-d * x)))
    (hser : ∀ x : ℝ, 0 < x → Fr x = κ * ∑' k : ℕ, a k * Real.exp (-(c / Real.sqrt M * (k + 1) * x)))
    (hGr : Differentiable ℂ Gr) (hGr0 : ∀ s : ℂ, 0 < s.re → Gr s ≠ 0)
    (hmatch : ∀ s : ℂ, 3 / 2 < s.re → mellin (fun x => (Fr x : ℂ)) s * Gr s = Lfun s) :
    ∃ (P : WeakFEPair ℂ) (G : ℂ → ℂ) (F : ℝ → ℝ),
      P.g = P.f ∧ P.f₀ = 0 ∧ P.g₀ = 0 ∧ P.k = 2 ∧ P.ε = 1 ∧
      Differentiable ℂ G ∧ (∀ s : ℂ, 0 < s.re → G s ≠ 0) ∧
      (∀ s : ℂ, 3 / 2 < s.re → P.Λ s * G s = Lfun s) ∧
      (∀ x, P.f x = (F x : ℂ)) ∧ ContinuousOn F (Ioi 0) ∧ (∀ x : ℝ, 0 < x → F (1 / x) = (x ^ 2) * F x) ∧
      (∀ t : ℝ, 0 < t → F t = ∑' k : ℕ, a k * Real.exp (-(c * (k + 1) * t))) := by
  set u := Real.sqrt M with hu
  have hu0 : 0 < u := Real.sqrt_pos.mpr hM
  have huu : u * u = M := Real.mul_self_sqrt hM.le
  set F : ℝ → ℝ := fun t => κ⁻¹ * Fr (u * t) with hFdef
  have hmap : Set.MapsTo (fun t : ℝ => u * t) (Ioi 0) (Ioi 0) := fun t ht => by
    have : (0 : ℝ) < t := ht
    show 0 < u * t; positivity
  have hcF : ContinuousOn F (Ioi 0) :=
    continuousOn_const.mul (hcont.comp (continuous_const.mul continuous_id).continuousOn hmap)
  have hFEF : ∀ x : ℝ, 0 < x → F (1 / x) = (x ^ 2) * F x := by
    intro x hx
    have hy : 0 < x / u := by positivity
    have h := hFE (x / u) hy
    have e1 : 1 / (x / u) = u * (1 / x) := by field_simp
    have e2 : M * (x / u) = u * x := by rw [← huu]; field_simp
    have e3 : M * (x / u) ^ 2 = x ^ 2 := by rw [← huu]; field_simp
    rw [e1, e2, e3] at h
    simp only [hFdef]
    rw [h]; ring
  have hdecF : (fun x => F x) =O[atTop] (fun x => Real.exp (-(d * u) * x)) := by
    have ht : Tendsto (fun x : ℝ => u * x) atTop atTop := tendsto_id.const_mul_atTop hu0
    have h1 := (hdec.comp_tendsto ht).const_mul_left κ⁻¹
    refine h1.congr_left (fun x => rfl) |>.congr_right (fun x => ?_)
    simp only [Function.comp]; ring_nf
  have hdu : 0 < d * u := by positivity
  have hserF : ∀ t : ℝ, 0 < t → F t = ∑' k : ℕ, a k * Real.exp (-(c * (k + 1) * t)) := by
    intro t ht
    simp only [hFdef]
    rw [hser (u * t) (by positivity), ← mul_assoc, inv_mul_cancel₀ hκ, one_mul]
    congr 1; funext k; congr 2
    field_simp
  refine ⟨plusPair F hcF hFEF hdu hdecF, fun s => (κ : ℂ) * (u : ℂ) ^ s * Gr s, F,
    rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, fun _ => rfl, hcF, hFEF, hserF⟩
  · exact (differentiable_const _).mul ((differentiable_id.const_cpow (Or.inl (by exact_mod_cast hu0.ne')))) |>.mul hGr
  · intro s hs
    have huC : (u : ℂ) ≠ 0 := by exact_mod_cast hu0.ne'
    refine mul_ne_zero (mul_ne_zero (by exact_mod_cast hκ) ?_) (hGr0 s hs)
    rw [Complex.cpow_def_of_ne_zero huC]; exact Complex.exp_ne_zero _
  · intro s hs
    have huC : (u : ℂ) ≠ 0 := by exact_mod_cast hu0.ne'
    rw [WeakFEPair.Λ_eq_mellin_of_zero' _ rfl rfl]
    have hfun : (plusPair F hcF hFEF hdu hdecF).f = fun x => ((κ⁻¹ : ℝ) : ℂ) • ((Fr (u * x) : ℝ) : ℂ) := by
      funext x; show ((F x : ℝ) : ℂ) = _; simp only [hFdef, smul_eq_mul]; push_cast; ring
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

/-! ### Second derivative of Λ at 1 as a log²-moment. -/

theorem deriv_mellin_eq (P : WeakFEPair ℂ) (h0 : P.f₀ = 0) (hg : P.g₀ = 0) :
    deriv (mellin P.f) = mellin (fun t => (Real.log t : ℝ) • P.f t) := by
  have hP : IsStrongFEPair P := ⟨h0, hg⟩
  funext s
  have hd := mellin_hasDerivAt_of_isBigO_rpow (s := s) (a := s.re + 1) (b := s.re - 1) P.hf_int
    (by simpa using hP.hf_top (-(s.re + 1))) (by linarith) (by simpa using hP.hf_zero (-(s.re - 1))) (by linarith)
  exact hd.2.deriv

theorem iteratedDeriv_two_Λ (P : WeakFEPair ℂ) (h0 : P.f₀ = 0) (hg : P.g₀ = 0)
    (F : ℝ → ℝ) (hF : ∀ x, P.f x = (F x : ℂ)) (hcont : ContinuousOn F (Ioi 0)) :
    IntegrableOn (fun t => Real.log t ^ 2 * F t) (Ioi 0) ∧
    iteratedDeriv 2 P.Λ 1 = ((∫ t in Ioi (0 : ℝ), Real.log t ^ 2 * F t : ℝ) : ℂ) := by
  have hP : IsStrongFEPair P := ⟨h0, hg⟩
  have hΛ : P.Λ = mellin P.f := funext (WeakFEPair.Λ_eq_mellin_of_zero' P h0 hg)
  set g : ℝ → ℂ := fun t => (Real.log t : ℝ) • P.f t with hgdef
  have hPf : ContinuousOn P.f (Ioi 0) :=
    (Complex.continuous_ofReal.comp_continuousOn hcont).congr (fun x _ => hF x)
  have hgc : ContinuousOn g (Ioi 0) :=
    (Real.continuousOn_log.mono (fun x hx => ne_of_gt (show (0 : ℝ) < x from hx))).smul hPf
  have hgtop : g =O[atTop] (· ^ (-(2 : ℝ))) := by
    have h1 : (fun t : ℝ => Real.log t) =O[atTop] (fun t : ℝ => t) := Real.isLittleO_log_id_atTop.isBigO
    have h2 := h1.smul (hP.hf_top (-3))
    refine h2.congr' (Eventually.of_forall fun _ => rfl) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [smul_eq_mul, show (-(2 : ℝ)) = 1 + (-3) by norm_num, Real.rpow_add ht, Real.rpow_one]
  have hgbot : g =O[𝓝[>] 0] (· ^ (-(0 : ℝ))) := by
    have h1 : (fun t : ℝ => Real.log t * t) =O[𝓝[>] 0] (fun _ => (1 : ℝ)) := by
      refine IsBigO.of_bound 1 ?_
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
      rw [Real.norm_eq_abs, norm_one, mul_one]
      exact (Real.abs_log_mul_self_lt t ht.1 ht.2.le).le
    have h2 := (isBigO_refl (fun t : ℝ => Real.log t) (𝓝[>] 0)).smul (hP.hf_zero 1)
    have h3 : (fun t : ℝ => Real.log t • t ^ (1 : ℝ)) =O[𝓝[>] 0] (fun _ => (1 : ℝ)) :=
      h1.congr_left (fun t => by rw [Real.rpow_one, smul_eq_mul])
    have h4 := h2.trans h3
    have e : (fun t : ℝ => t ^ (-(0 : ℝ))) = fun _ => (1 : ℝ) := by funext t; simp
    rw [e]; exact h4
  have hd := mellin_hasDerivAt_of_isBigO_rpow (s := 1) (a := 2) (b := 0)
    (hgc.locallyIntegrableOn measurableSet_Ioi) hgtop (by norm_num) hgbot (by norm_num)
  have hfun : ∀ t ∈ Ioi (0 : ℝ), ((t : ℂ) ^ ((1 : ℂ) - 1) • ((Real.log t : ℝ) • g t)) =
      ((Real.log t ^ 2 * F t : ℝ) : ℂ) := by
    intro t _
    simp only [hgdef, hF, sub_self, Complex.cpow_zero, one_smul, Complex.real_smul]
    push_cast; ring
  have hconv := hd.1
  unfold MellinConvergent at hconv
  have hint : IntegrableOn (fun t => ((Real.log t ^ 2 * F t : ℝ) : ℂ)) (Ioi 0) :=
    hconv.congr_fun hfun measurableSet_Ioi
  refine ⟨hint.re, ?_⟩
  rw [iteratedDeriv_succ, iteratedDeriv_one, hΛ, deriv_mellin_eq P h0 hg, hd.2.deriv]
  unfold mellin
  rw [setIntegral_congr_fun measurableSet_Ioi hfun, integral_complex_ofReal]

/-- Folding with the sign-plus FE: ∫_(0,∞) log² t F t = 2 ∫_(1,∞) log² t F t. -/
theorem logsq_half (F : ℝ → ℝ) (hFE : ∀ x : ℝ, 0 < x → F (1 / x) = (x ^ 2) * F x)
    (hint : IntegrableOn (fun t => Real.log t ^ 2 * F t) (Ioi 0)) :
    ∫ t in Ioi (0 : ℝ), Real.log t ^ 2 * F t = 2 * ∫ t in Ioi (1 : ℝ), Real.log t ^ 2 * F t := by
  set h : ℝ → ℝ := fun t => Real.log t ^ 2 * F t with hh
  have key : ∀ x ∈ Ioi (0 : ℝ), (|(-1 : ℝ)| * x ^ ((-1 : ℝ) - 1)) • (Set.Ioc (0 : ℝ) 1).indicator h (x ^ (-1 : ℝ))
      = (Set.Ici (1 : ℝ)).indicator h x := by
    intro x hx
    have hx0 : 0 < x := hx
    have hinv : x ^ (-1 : ℝ) = x⁻¹ := Real.rpow_neg_one x
    have hm2 : x ^ ((-1 : ℝ) - 1) = (x ^ 2)⁻¹ := by
      rw [show ((-1 : ℝ) - 1) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx0.le, Real.rpow_natCast]
    rw [hinv, hm2, smul_eq_mul]
    by_cases h1 : 1 ≤ x
    · have hmem : x⁻¹ ∈ Set.Ioc (0 : ℝ) 1 := ⟨inv_pos.mpr hx0, inv_le_one_of_one_le₀ h1⟩
      rw [indicator_of_mem hmem, indicator_of_mem (show x ∈ Set.Ici (1 : ℝ) from h1)]
      simp only [hh]
      have hF := hFE x hx0
      rw [one_div] at hF
      rw [hF, Real.log_inv]
      have : x ^ 2 ≠ 0 := by positivity
      field_simp
      ring
    · have hnot : x⁻¹ ∉ Set.Ioc (0 : ℝ) 1 := by
        intro hm
        have := hm.2
        rw [inv_le_one₀ hx0] at this
        exact h1 this
      rw [indicator_of_notMem hnot, indicator_of_notMem (show x ∉ Set.Ici (1 : ℝ) from h1)]
      simp
  have hcv := integral_comp_rpow_Ioi ((Set.Ioc (0 : ℝ) 1).indicator h) (p := -1) (by norm_num)
  rw [setIntegral_congr_fun measurableSet_Ioi key] at hcv
  rw [setIntegral_indicator measurableSet_Ici, setIntegral_indicator measurableSet_Ioc] at hcv
  have e1 : Ioi (0 : ℝ) ∩ Set.Ici 1 = Set.Ici 1 := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ici]; constructor
    · exact fun h => h.2
    · exact fun h => ⟨lt_of_lt_of_le one_pos h, h⟩
  have e2 : Ioi (0 : ℝ) ∩ Set.Ioc 0 1 = Set.Ioc 0 1 := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioc]; constructor
    · exact fun h => h.2
    · exact fun h => ⟨h.1, h⟩
  rw [e1, e2, integral_Ici_eq_integral_Ioi] at hcv
  have hsplit : ∫ t in Ioi (0 : ℝ), h t = (∫ t in Set.Ioc (0 : ℝ) 1, h t) + ∫ t in Ioi (1 : ℝ), h t := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ)]
    exact setIntegral_union (Set.Ioc_disjoint_Ioi_same) measurableSet_Ioi
      (hint.mono_set Set.Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi zero_le_one))
  show ∫ t in Ioi (0 : ℝ), h t = 2 * ∫ t in Ioi (1 : ℝ), h t
  rw [hsplit, ← hcv]
  ring

/-! ### L / G split. -/

/-- From an entire Λ and an entire normalizer Gp (nonzero at 1, nonzero on Re s > 3/2) with Λ·Gp = L-series
there: a meromorphic continuation L, an analytic-at-1 G with G 1 ≠ 0, and Λ = G · L everywhere. -/
theorem split_LG (E : WeierstrassCurve ℚ) (Λ Gp : ℂ → ℂ) (hΛ : Differentiable ℂ Λ) (hG : Differentiable ℂ Gp)
    (hG1 : Gp 1 ≠ 0) (hGre : ∀ s : ℂ, 3 / 2 < s.re → Gp s ≠ 0)
    (hmatch : ∀ s : ℂ, 3 / 2 < s.re → Λ s * Gp s = E.toAffine.LSeries s) :
    ∃ L G : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E.toAffine L ∧ AnalyticAt ℂ L 1 ∧
      AnalyticAt ℂ G 1 ∧ G 1 ≠ 0 ∧ (∀ s, Λ s = G s * L s) := by
  classical
  set L : ℂ → ℂ := fun s => if Gp s = 0 then 1 else Λ s * Gp s with hL
  set G : ℂ → ℂ := fun s => if Gp s = 0 then Λ s else (Gp s)⁻¹ with hGdef
  have hev1 : ∀ᶠ s in nhds (1 : ℂ), Gp s ≠ 0 := (hG 1).continuousAt.eventually_ne hG1
  have hnz : ∀ z : ℂ, ∀ᶠ s in nhdsWithin z {z}ᶜ, Gp s ≠ 0 := by
    intro z
    rcases (hG.analyticAt z).eventually_eq_zero_or_eventually_ne_zero with h | h
    · exfalso
      have hon : AnalyticOnNhd ℂ Gp Set.univ := fun x _ => hG.analyticAt x
      have := hon.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (Set.mem_univ z) h
        (Set.mem_univ 1)
      exact hG1 this
    · exact h
  refine ⟨L, G, ⟨fun z => ?_, fun s hs => ?_⟩, ?_, ?_, ?_, fun s => ?_⟩
  · refine (((hΛ.mul hG).analyticAt z).meromorphicAt).congr ?_
    filter_upwards [hnz z] with s hs
    simp [hL, hs]
  · simp only [hL, if_neg (hGre s hs)]
    exact hmatch s hs
  · refine ((hΛ.mul hG).analyticAt 1).congr ?_
    filter_upwards [hev1] with s hs
    simp [hL, hs]
  · refine ((hG.analyticAt 1).inv hG1).congr ?_
    filter_upwards [hev1] with s hs
    simp [hGdef, hs]
  · simp only [hGdef, if_neg hG1]; exact inv_ne_zero hG1
  · by_cases h : Gp s = 0
    · simp [hL, hGdef, h]
    · simp only [hL, hGdef, if_neg h]
      field_simp

end B41

#print axioms B41.E41_package_c
#print axioms B41.plus_pair_of_scaled_kernel
#print axioms B41.iteratedDeriv_two_Λ
#print axioms B41.logsq_half
#print axioms B41.split_LG
