import E41Analytic
/-! E41 BRIDGE, analytic core (sign +1): the E41 analytic package with its constants exposed and its normalizer
nonvanishing on Re s > 0; the sign-PLUS self-dual weight-2 pair; Λ entire with Λ(2 - s) = Λ(s);
Λ''(1) = 2 ∫_(1,∞) log² t · F t; and the meromorphic L / analytic G split Λ = G · L. -/
set_option maxHeartbeats 4000000
open HurwitzZeta Filter Asymptotics MeasureTheory Set
open scoped Topology

namespace B353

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

/-- |a_m(E_353)| ≤ m² (twist of 32a by the Jacobi symbol mod 353); copy of E41_abs_le_sq. -/
theorem E353_abs_le_sq (m : ℕ) : |(EnT41.EnQ 353).LFunction m| ≤ (m : ℤ) ^ 2 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  haveI : Fact (Nat.Prime 353) := ⟨by norm_num⟩
  have h := EnT41.En_coeff_match_chi 353 (by norm_num) m hm.ne'
  rw [EnT41.χn_eq_jacobiSym 353 m] at h
  change |(EnT41.EnQ 353).LFunction m| ≤ (m : ℤ) ^ 2
  rw [h, abs_mul]
  have hχ : |jacobiSym (m : ℤ) 353| ≤ 1 := by
    rcases jacobiSym.trichotomy (m : ℤ) 353 with h | h | h <;> simp [h]
  have := E32_abs_le_sq m
  calc |jacobiSym (m : ℤ) 353| * |E32Q.LFunction m| ≤ 1 * |E32Q.LFunction m| :=
        mul_le_mul_of_nonneg_right hχ (abs_nonneg _)
    _ ≤ (m : ℤ) ^ 2 := by linarith

/-- The E353 package, constants exposed: M = 2·1412², c = 2π/√M. -/
theorem E353_package_c : ∃ (Fr : ℝ → ℝ) (M κ c d : ℝ) (Gr : ℂ → ℂ),
      M = 2 * ((4 * 353 : ℕ) : ℝ) ^ 2 ∧ c = 2 * Real.pi / Real.sqrt M ∧
      0 < M ∧ κ ≠ 0 ∧ 0 < c ∧ 0 < d ∧ ContinuousOn Fr (Set.Ioi 0) ∧
      (∀ x : ℝ, 0 < x → Fr (1 / x) = (M * x ^ 2) * Fr (M * x)) ∧
      ((fun x => Fr x) =O[atTop] (fun x => Real.exp (-d * x))) ∧
      (∀ x : ℝ, 0 < x → Fr x = κ * ∑' k : ℕ, (((EnT41.EnQ 353).LFunction (k + 1) : ℤ) : ℝ) *
        Real.exp (-(c / Real.sqrt M * (k + 1) * x))) ∧
      Differentiable ℂ Gr ∧ (∀ s : ℂ, 0 < s.re → Gr s ≠ 0) ∧
      (∀ s : ℂ, 3 / 2 < s.re → mellin (fun x => (Fr x : ℂ)) s * Gr s = (EnT41.EnQ 353).toAffine.LSeries s) := by
  haveI : Fact (Nat.Prime 353) := ⟨by norm_num⟩
  have hW : ∀ m : ℕ, m ≠ 0 → (EnT41.EnQ 353).LFunction m = jacobiSym (m : ℤ) 353 * E32Q.LFunction m := by
    intro m hm
    rw [← EnT41.χn_eq_jacobiSym 353 m]
    exact EnT41.En_coeff_match_chi 353 (by norm_num) m hm
  have hE : ∀ m : ℕ, E32Q.LFunction m = hcE m := fun m => E32_LFunction_eq_hc m
  exact package_c 353 ⟨by norm_num, by norm_num⟩ (EnT41.EnQ 353) E32Q hW hE E353_abs_le_sq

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

end B353

#print axioms B353.E353_package_c
#print axioms B353.plus_pair_of_scaled_kernel
#print axioms B353.iteratedDeriv_two_Λ
#print axioms B353.logsq_half
#print axioms B353.split_LG

/-! ### The second-moment weights w2(b) = ∫_(1,∞) log² t · e^{-bt}: integrability, upper and lower bounds. -/
namespace B353

theorem logsq_integrable (b : ℝ) (hb : 0 < b) :
    IntegrableOn (fun t => Real.log t ^ 2 * Real.exp (-(b * t))) (Ioi 1) := by
  have hg : IntegrableOn (fun t : ℝ => t ^ (2 : ℝ) * Real.exp (-b * t ^ (1 : ℝ))) (Ioi 0) :=
    integrableOn_rpow_mul_exp_neg_mul_rpow (by norm_num) (by norm_num) hb
  have hg1 := hg.mono_set (Ioi_subset_Ioi zero_le_one)
  refine hg1.mono' ?_ ?_
  · exact (((Real.continuousOn_log.mono (fun x hx => (lt_trans one_pos hx).ne')).pow 2).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn).aestronglyMeasurable
      measurableSet_Ioi
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht => ?_)
    have ht1 : 1 < t := ht
    have hl0 : 0 ≤ Real.log t := Real.log_nonneg ht1.le
    have hlt : Real.log t ≤ t := le_trans (Real.log_le_sub_one_of_pos (by linarith)) (by linarith)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_pos (Real.exp_pos _), Real.rpow_one,
      show -(b * t) = -b * t by ring, Real.rpow_two]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hl0 hlt 2) (Real.exp_pos _).le

theorem int_exp_Ioi1 (a : ℝ) (ha : a < 0) : ∫ t in Ioi (1 : ℝ), Real.exp (a * t) = Real.exp a / (-a) := by
  rw [integral_exp_mul_Ioi ha 1, mul_one, neg_div, div_neg]

/-- tangent-at-s upper envelope: log t ≤ A + (t-1)/s, A = log s − 1 + 1/s, squared, each power of (t−1)
    dominated by one exponential. -/
theorem w2_upper (b s : ℝ) (hb : 0 < b) (hs : 1 ≤ s) :
    ∫ t in Ioi (1 : ℝ), Real.log t ^ 2 * Real.exp (-(b * t)) ≤
      Real.exp (-b) * ((Real.log s - 1 + 1 / s) ^ 2 / b +
        8 * (Real.log s - 1 + 1 / s) * Real.exp (-1) / (s * b ^ 2) + 27 * Real.exp (-2) / (s ^ 2 * b ^ 3)) := by
  have hs0 : 0 < s := by linarith
  set A := Real.log s - 1 + 1 / s with hA
  have hA0 : 0 ≤ A := by
    have := Real.one_sub_inv_le_log_of_pos hs0
    rw [hA, one_div]; linarith
  set C2 := (4 * A / (s * b)) * Real.exp (-1) * Real.exp (-(b / 2)) with hC2
  set C3 := (9 / (s ^ 2 * b ^ 2)) * Real.exp (-2) * Real.exp (-(2 * b / 3)) with hC3
  set g : ℝ → ℝ := fun t => A ^ 2 * Real.exp ((-b) * t) + C2 * Real.exp ((-(b / 2)) * t)
      + C3 * Real.exp ((-(b / 3)) * t) with hg
  have hdom : ∀ t ∈ Ioi (1 : ℝ), Real.log t ^ 2 * Real.exp (-(b * t)) ≤ g t := by
    intro t ht
    have ht1 : 1 < t := ht
    have ht0 : 0 < t := by linarith
    have hx0 : 0 ≤ t - 1 := by linarith
    have hl0 : 0 ≤ Real.log t := Real.log_nonneg ht1.le
    have hl : Real.log t ≤ A + (t - 1) / s := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos ht0 hs0)
      rw [Real.log_div ht0.ne' hs0.ne'] at h1
      have e : t / s - 1 = (t - 1) / s - 1 + 1 / s := by field_simp; ring
      rw [hA]; linarith
    have hl2 : Real.log t ^ 2 ≤ A ^ 2 + 2 * A * ((t - 1) / s) + ((t - 1) / s) ^ 2 := by
      have := pow_le_pow_left₀ hl0 hl 2
      nlinarith [this]
    have hy1 : t - 1 ≤ (2 / b) * Real.exp ((b / 2) * (t - 1) - 1) := by
      have h := Real.add_one_le_exp ((b / 2) * (t - 1) - 1)
      calc t - 1 = (2 / b) * ((b / 2) * (t - 1)) := by field_simp
        _ ≤ (2 / b) * Real.exp ((b / 2) * (t - 1) - 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hy2 : (t - 1) ^ 2 ≤ (9 / b ^ 2) * Real.exp ((2 * b / 3) * (t - 1) - 2) := by
      have h := Real.add_one_le_exp ((b / 3) * (t - 1) - 1)
      have h3 : (b / 3) * (t - 1) ≤ Real.exp ((b / 3) * (t - 1) - 1) := by linarith
      have h3' := pow_le_pow_left₀ (by positivity) h3 2
      have e : Real.exp ((b / 3) * (t - 1) - 1) ^ 2 = Real.exp ((2 * b / 3) * (t - 1) - 2) := by
        rw [sq, ← Real.exp_add]; ring_nf
      rw [e] at h3'
      calc (t - 1) ^ 2 = (9 / b ^ 2) * ((b / 3) * (t - 1)) ^ 2 := by field_simp; ring
        _ ≤ (9 / b ^ 2) * Real.exp ((2 * b / 3) * (t - 1) - 2) :=
          mul_le_mul_of_nonneg_left h3' (by positivity)
    have hE : 0 < Real.exp (-(b * t)) := Real.exp_pos _
    have E0 : Real.exp ((-b) * t) = Real.exp (-(b * t)) := by ring_nf
    have E1 : Real.exp ((b / 2) * (t - 1) - 1) * Real.exp (-(b * t)) =
        Real.exp (-1) * Real.exp (-(b / 2)) * Real.exp ((-(b / 2)) * t) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have E2 : Real.exp ((2 * b / 3) * (t - 1) - 2) * Real.exp (-(b * t)) =
        Real.exp (-2) * Real.exp (-(2 * b / 3)) * Real.exp ((-(b / 3)) * t) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have t1 : 2 * A * ((t - 1) / s) ≤ 2 * A * ((2 / b) * Real.exp ((b / 2) * (t - 1) - 1) / s) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hy1 hs0.le) (by positivity)
    have t2 : ((t - 1) / s) ^ 2 ≤ (9 / b ^ 2) * Real.exp ((2 * b / 3) * (t - 1) - 2) / s ^ 2 := by
      rw [div_pow]; exact div_le_div_of_nonneg_right hy2 (by positivity)
    calc Real.log t ^ 2 * Real.exp (-(b * t))
        ≤ (A ^ 2 + 2 * A * ((t - 1) / s) + ((t - 1) / s) ^ 2) * Real.exp (-(b * t)) :=
          mul_le_mul_of_nonneg_right hl2 hE.le
      _ ≤ (A ^ 2 + 2 * A * ((2 / b) * Real.exp ((b / 2) * (t - 1) - 1) / s) +
            (9 / b ^ 2) * Real.exp ((2 * b / 3) * (t - 1) - 2) / s ^ 2) * Real.exp (-(b * t)) :=
          mul_le_mul_of_nonneg_right (by linarith) hE.le
      _ = g t := by
          simp only [hg, hC2, hC3]
          rw [E0]
          linear_combination (4 * A / (s * b)) * E1 + (9 / (s ^ 2 * b ^ 2)) * E2
  have hI1 : IntegrableOn (fun t : ℝ => A ^ 2 * Real.exp ((-b) * t)) (Ioi 1) :=
    (integrableOn_exp_mul_Ioi (a := -b) (by linarith) 1).const_mul _
  have hI2 : IntegrableOn (fun t : ℝ => C2 * Real.exp ((-(b / 2)) * t)) (Ioi 1) :=
    (integrableOn_exp_mul_Ioi (a := -(b / 2)) (by linarith) 1).const_mul _
  have hI3 : IntegrableOn (fun t : ℝ => C3 * Real.exp ((-(b / 3)) * t)) (Ioi 1) :=
    (integrableOn_exp_mul_Ioi (a := -(b / 3)) (by linarith) 1).const_mul _
  have hgI : IntegrableOn g (Ioi 1) := (hI1.add hI2).add hI3
  refine le_trans (setIntegral_mono_on (logsq_integrable b hb) hgI measurableSet_Ioi hdom) (le_of_eq ?_)
  simp only [hg]
  have h12 : IntegrableOn (fun t : ℝ => A ^ 2 * Real.exp ((-b) * t) + C2 * Real.exp ((-(b / 2)) * t)) (Ioi 1) :=
    hI1.add hI2
  rw [integral_add h12 hI3, integral_add hI1 hI2, integral_const_mul, integral_const_mul,
    integral_const_mul, int_exp_Ioi1 _ (by linarith), int_exp_Ioi1 _ (by linarith), int_exp_Ioi1 _ (by linarith)]
  have H1 : Real.exp (-(b / 2)) * Real.exp (-(b / 2)) = Real.exp (-b) := by rw [← Real.exp_add]; ring_nf
  have H2 : Real.exp (-(2 * b / 3)) * Real.exp (-(b / 3)) = Real.exp (-b) := by rw [← Real.exp_add]; ring_nf
  have e2 : C2 * (Real.exp (-(b / 2)) / -(-(b / 2))) =
      (8 * A * Real.exp (-1) / (s * b ^ 2)) * (Real.exp (-(b / 2)) * Real.exp (-(b / 2))) := by
    rw [hC2]; field_simp; ring
  have e3 : C3 * (Real.exp (-(b / 3)) / -(-(b / 3))) =
      (27 * Real.exp (-2) / (s ^ 2 * b ^ 3)) * (Real.exp (-(2 * b / 3)) * Real.exp (-(b / 3))) := by
    rw [hC3]; field_simp; ring
  rw [e2, e3, H1, H2, neg_neg]
  field_simp

theorem exp_neg_one_le_38 : Real.exp (-1) ≤ 3 / 8 := by
  have h := Real.exp_one_gt_d9
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
  linarith

theorem exp_neg_two_le : 27 * Real.exp (-2) ≤ 4 := by
  have h : Real.exp (-2) = Real.exp (-1) * Real.exp (-1) := by rw [← Real.exp_add]; norm_num
  have h1 := exp_neg_one_le_38
  have h0 := (Real.exp_pos (-1)).le
  rw [h]; nlinarith

/-- tail envelope: w2(b) ≤ 4 e^{-b} / b³ (s = 1). -/
theorem w2_env (b : ℝ) (hb : 0 < b) :
    ∫ t in Ioi (1 : ℝ), Real.log t ^ 2 * Real.exp (-(b * t)) ≤ 4 * Real.exp (-b) / b ^ 3 := by
  have h := w2_upper b 1 hb le_rfl
  simp only [Real.log_one, div_one, one_pow, mul_one, one_mul] at h
  norm_num at h
  refine le_trans h ?_
  have h4 := exp_neg_two_le
  rw [mul_div_assoc', div_le_div_iff_of_pos_right (by positivity)]
  have := Real.exp_pos (-b)
  nlinarith

/-- numeric upper bound at b ≥ u > 0, s = 2^j. -/
theorem w2_U (b u : ℝ) (j : ℕ) (hu : 0 < u) (h : u ≤ b) :
    ∫ t in Ioi (1 : ℝ), Real.log t ^ 2 * Real.exp (-(b * t)) ≤
      (1 / (1 + u + u ^ 2 / 2)) * ((((j : ℝ) * (6931471808 / 10 ^ 10) - 1 + 1 / 2 ^ j)) ^ 2 / u +
        3 * ((j : ℝ) * (6931471808 / 10 ^ 10) - 1 + 1 / 2 ^ j) / (2 ^ j * u ^ 2) + 4 / ((2 ^ j) ^ 2 * u ^ 3)) := by
  have hb : 0 < b := lt_of_lt_of_le hu h
  have hs : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  have hs0 : (0 : ℝ) < 2 ^ j := by positivity
  have hW := w2_upper b (2 ^ j) hb hs
  set A := Real.log (2 ^ j) - 1 + 1 / 2 ^ j with hA
  set Aj := (j : ℝ) * (6931471808 / 10 ^ 10) - 1 + 1 / 2 ^ j with hAj
  have hA0 : 0 ≤ A := by
    have := Real.one_sub_inv_le_log_of_pos hs0
    rw [hA, one_div]; linarith
  have hAA : A ≤ Aj := by
    rw [hA, hAj, Real.log_pow]
    have := Real.log_two_lt_d9
    norm_num at this
    have : (j : ℝ) * Real.log 2 ≤ (j : ℝ) * (6931471808 / 10 ^ 10) :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg j)
    linarith
  have hq : Real.exp (-b) ≤ 1 / (1 + u + u ^ 2 / 2) :=
    le_trans (Real.exp_le_exp.2 (by linarith)) (expneg_le_quad u hu.le)
  have he1 := exp_neg_one_le_38
  have he10 := (Real.exp_pos (-1)).le
  have he2 := exp_neg_two_le
  have t1 : A ^ 2 / b ≤ Aj ^ 2 / u :=
    div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ hA0 hAA 2) hu h
  have t2 : 8 * A * Real.exp (-1) / (2 ^ j * b ^ 2) ≤ 3 * Aj / (2 ^ j * u ^ 2) := by
    apply div_le_div₀ (by nlinarith) (by nlinarith [mul_le_mul hAA he1 he10 (le_trans hA0 hAA)])
      (by positivity)
    gcongr
  have t3 : 27 * Real.exp (-2) / ((2 ^ j) ^ 2 * b ^ 3) ≤ 4 / ((2 ^ j) ^ 2 * u ^ 3) := by
    apply div_le_div₀ (by norm_num) he2 (by positivity)
    gcongr
  have hS0 : 0 ≤ A ^ 2 / b + 8 * A * Real.exp (-1) / (2 ^ j * b ^ 2) + 27 * Real.exp (-2) / ((2 ^ j) ^ 2 * b ^ 3) := by
    positivity
  refine le_trans hW ?_
  exact mul_le_mul hq (by linarith) hS0 (by positivity)

/-! staircase lower bound: log² t ≥ Σ_{j<J} ℓ²(2j+1)·[2^{j+1} < t] for 0 ≤ ℓ ≤ log 2. -/

noncomputable def stair (ℓ : ℝ) (J : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range J, (Ioi ((2 : ℝ) ^ (j + 1))).indicator (fun _ => ℓ ^ 2 * (2 * (j : ℝ) + 1)) t

theorem stair_le (ℓ : ℝ) (hℓ0 : 0 ≤ ℓ) (hℓ : ℓ ≤ Real.log 2) (t : ℝ) (ht : 0 < t) :
    ∀ J : ℕ, stair ℓ J t ≤ Real.log t ^ 2 ∧ ((2 : ℝ) ^ J < t → stair ℓ J t = ((J : ℝ) * ℓ) ^ 2) := by
  intro J
  induction J with
  | zero => exact ⟨by simp [stair]; positivity, fun _ => by simp [stair]⟩
  | succ J ih =>
    have hs : stair ℓ (J + 1) t = stair ℓ J t +
        (Ioi ((2 : ℝ) ^ (J + 1))).indicator (fun _ => ℓ ^ 2 * (2 * (J : ℝ) + 1)) t := by
      simp only [stair, Finset.sum_range_succ]
    by_cases h : (2 : ℝ) ^ (J + 1) < t
    · have hJ : (2 : ℝ) ^ J < t := lt_of_le_of_lt (pow_le_pow_right₀ (by norm_num) (Nat.le_succ J)) h
      have heq : stair ℓ (J + 1) t = (((J + 1 : ℕ) : ℝ) * ℓ) ^ 2 := by
        rw [hs, ih.2 hJ, indicator_of_mem (show t ∈ Ioi ((2 : ℝ) ^ (J + 1)) from h)]
        push_cast; ring
      refine ⟨?_, fun _ => heq⟩
      rw [heq]
      have h1 : ((J + 1 : ℕ) : ℝ) * ℓ ≤ Real.log ((2 : ℝ) ^ (J + 1)) := by
        rw [Real.log_pow]; exact mul_le_mul_of_nonneg_left hℓ (Nat.cast_nonneg _)
      have h2 : Real.log ((2 : ℝ) ^ (J + 1)) < Real.log t := Real.log_lt_log (by positivity) h
      exact pow_le_pow_left₀ (by positivity) (by linarith) 2
    · rw [hs, indicator_of_notMem (show t ∉ Ioi ((2 : ℝ) ^ (J + 1)) from h), add_zero]
      exact ⟨ih.1, fun h' => absurd h' h⟩

theorem w2_stair (b ℓ : ℝ) (J : ℕ) (hb : 0 < b) (hℓ0 : 0 ≤ ℓ) (hℓ : ℓ ≤ Real.log 2) :
    (∑ j ∈ Finset.range J, ℓ ^ 2 * (2 * (j : ℝ) + 1) * Real.exp (-b * 2 ^ (j + 1))) / b ≤
      ∫ t in Ioi (1 : ℝ), Real.log t ^ 2 * Real.exp (-(b * t)) := by
  have hI : ∀ j ∈ Finset.range J, IntegrableOn
      ((Ioi ((2 : ℝ) ^ (j + 1))).indicator (fun t => ℓ ^ 2 * (2 * (j : ℝ) + 1) * Real.exp (-b * t))) (Ioi 1) :=
    fun j _ => ((integrableOn_exp_mul_Ioi (a := -b) (by linarith) 1).const_mul _).indicator measurableSet_Ioi
  have hfun : ∀ t, stair ℓ J t * Real.exp (-(b * t)) = ∑ j ∈ Finset.range J,
      (Ioi ((2 : ℝ) ^ (j + 1))).indicator (fun t => ℓ ^ 2 * (2 * (j : ℝ) + 1) * Real.exp (-b * t)) t := by
    intro t
    rw [stair, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hm : t ∈ Ioi ((2 : ℝ) ^ (j + 1))
    · rw [indicator_of_mem hm, indicator_of_mem hm, neg_mul]
    · rw [indicator_of_notMem hm, indicator_of_notMem hm, zero_mul]
  have hsI : IntegrableOn (fun t => ∑ j ∈ Finset.range J,
      (Ioi ((2 : ℝ) ^ (j + 1))).indicator (fun t => ℓ ^ 2 * (2 * (j : ℝ) + 1) * Real.exp (-b * t)) t) (Ioi 1) :=
    integrable_finset_sum _ hI
  have hval : ∫ t in Ioi (1 : ℝ), stair ℓ J t * Real.exp (-(b * t)) =
      (∑ j ∈ Finset.range J, ℓ ^ 2 * (2 * (j : ℝ) + 1) * Real.exp (-b * 2 ^ (j + 1))) / b := by
    rw [setIntegral_congr_fun measurableSet_Ioi (fun t _ => hfun t), integral_finset_sum _ hI, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi,
      max_eq_right (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ 2 ^ (j + 1)), integral_const_mul,
      integral_exp_mul_Ioi (by linarith : -b < 0)]
    field_simp
  rw [← hval]
  refine setIntegral_mono_on ?_ (logsq_integrable b hb) measurableSet_Ioi fun t ht => ?_
  · exact hsI.congr_fun (fun t _ => (hfun t).symm) measurableSet_Ioi
  · have ht0 : (0 : ℝ) < t := lt_trans one_pos ht
    exact mul_le_mul_of_nonneg_right (stair_le ℓ hℓ0 hℓ t ht0 J).1 (Real.exp_pos _).le

/-- numeric staircase lower bound for b ≤ v, v·2^J ≤ 8, ℓ = 0.6931471803. -/
theorem w2_L (b v : ℝ) (J : ℕ) (hb : 0 < b) (h : b ≤ v) (hv8 : v * 2 ^ J ≤ 8) :
    (∑ j ∈ Finset.range J, (6931471803 / 10 ^ 10 : ℝ) ^ 2 * (2 * (j : ℝ) + 1) * (1 - v * 2 ^ (j + 1) / 8) ^ 8) / v ≤
      ∫ t in Ioi (1 : ℝ), Real.log t ^ 2 * Real.exp (-(b * t)) := by
  have hv : 0 < v := lt_of_lt_of_le hb h
  have hℓ : (6931471803 / 10 ^ 10 : ℝ) ≤ Real.log 2 := by
    have := Real.log_two_gt_d9; norm_num at this ⊢; linarith
  refine le_trans ?_ (w2_stair b _ J hb (by norm_num) hℓ)
  have hterm : ∀ j ∈ Finset.range J, (6931471803 / 10 ^ 10 : ℝ) ^ 2 * (2 * (j : ℝ) + 1) * (1 - v * 2 ^ (j + 1) / 8) ^ 8
      ≤ (6931471803 / 10 ^ 10 : ℝ) ^ 2 * (2 * (j : ℝ) + 1) * Real.exp (-b * 2 ^ (j + 1)) := by
    intro j hj
    have hjJ : j + 1 ≤ J := Finset.mem_range.mp hj
    have hX0 : (0 : ℝ) < 2 ^ (j + 1) := by positivity
    have hXJ : v * 2 ^ (j + 1) ≤ 8 :=
      le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hjJ) hv.le) hv8
    have hP0 : 0 ≤ 1 - v * 2 ^ (j + 1) / 8 := by linarith
    have e : Real.exp (-b * 2 ^ (j + 1)) = Real.exp (-(b * 2 ^ (j + 1)) / 8) ^ 8 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have h1 : 1 - v * 2 ^ (j + 1) / 8 ≤ Real.exp (-(b * 2 ^ (j + 1)) / 8) := by
      have := Real.add_one_le_exp (-(b * 2 ^ (j + 1)) / 8)
      have : b * 2 ^ (j + 1) ≤ v * 2 ^ (j + 1) := mul_le_mul_of_nonneg_right h hX0.le
      linarith
    rw [e]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hP0 h1 8) (by positivity)
  have hS := Finset.sum_le_sum hterm
  have hS0 : 0 ≤ ∑ j ∈ Finset.range J, (6931471803 / 10 ^ 10 : ℝ) ^ 2 * (2 * (j : ℝ) + 1) * Real.exp (-b * 2 ^ (j + 1)) :=
    Finset.sum_nonneg fun j _ => by positivity
  calc (∑ j ∈ Finset.range J, (6931471803 / 10 ^ 10 : ℝ) ^ 2 * (2 * (j : ℝ) + 1) * (1 - v * 2 ^ (j + 1) / 8) ^ 8) / v
      ≤ (∑ j ∈ Finset.range J, (6931471803 / 10 ^ 10 : ℝ) ^ 2 * (2 * (j : ℝ) + 1) * Real.exp (-b * 2 ^ (j + 1))) / v :=
        div_le_div_of_nonneg_right hS hv.le
    _ ≤ _ := div_le_div_of_nonneg_left hS0 hb h

/-! ### Series swap, envelope, head + tail ⇒ positive second moment. -/

theorem w2_env_k (a : ℕ → ℝ) (c : ℝ) (hc : 0 < c) (ha : ∀ k, |a k| ≤ ((k : ℝ) + 1) ^ 2) (k : ℕ) :
    |a k| * (∫ t in Ioi (1 : ℝ), Real.log t ^ 2 * Real.exp (-(c * (k + 1) * t)))
      ≤ (4 / (c ^ 3 * ((k : ℝ) + 1))) * Real.exp (-c) ^ (k + 1) := by
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hb : 0 < c * ((k : ℝ) + 1) := by positivity
  have hw := w2_env (c * (k + 1)) hb
  have hw0 : 0 ≤ ∫ t in Ioi (1 : ℝ), Real.log t ^ 2 * Real.exp (-(c * (k + 1) * t)) :=
    setIntegral_nonneg measurableSet_Ioi fun t _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have hpow : Real.exp (-c) ^ (k + 1) = Real.exp (-(c * (k + 1))) := by
    rw [← Real.exp_nat_mul]; push_cast; ring_nf
  rw [hpow]
  calc |a k| * (∫ t in Ioi (1 : ℝ), Real.log t ^ 2 * Real.exp (-(c * (k + 1) * t)))
      ≤ ((k : ℝ) + 1) ^ 2 * (4 * Real.exp (-(c * (k + 1))) / (c * (k + 1)) ^ 3) :=
        mul_le_mul (ha k) hw hw0 (by positivity)
    _ = (4 / (c ^ 3 * ((k : ℝ) + 1))) * Real.exp (-(c * (k + 1))) := by field_simp

theorem logsq_tsum (F : ℝ → ℝ) (a : ℕ → ℝ) (c : ℝ) (hc : 0 < c) (ha : ∀ k, |a k| ≤ ((k : ℝ) + 1) ^ 2)
    (hser : ∀ t : ℝ, 1 < t → F t = ∑' k : ℕ, a k * Real.exp (-(c * (k + 1) * t))) :
    Summable (fun k => a k * ∫ t in Ioi (1 : ℝ), Real.log t ^ 2 * Real.exp (-(c * (k + 1) * t))) ∧
    ∫ t in Ioi (1 : ℝ), Real.log t ^ 2 * F t =
      ∑' k, a k * ∫ t in Ioi (1 : ℝ), Real.log t ^ 2 * Real.exp (-(c * (k + 1) * t)) := by
  set w : ℕ → ℝ := fun k => ∫ t in Ioi (1 : ℝ), Real.log t ^ 2 * Real.exp (-(c * (k + 1) * t)) with hwdef
  have hw0 : ∀ k, 0 ≤ w k := fun k =>
    setIntegral_nonneg measurableSet_Ioi fun t _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have hgeo : Summable (fun k : ℕ => (4 / c ^ 3) * Real.exp (-c) ^ (k + 1)) := by
    have h1 : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have := (summable_geometric_of_lt_one (Real.exp_pos _).le h1).mul_left (4 / c ^ 3 * Real.exp (-c))
    refine this.congr fun k => ?_
    ring
  have hle : ∀ k, |a k| * w k ≤ (4 / c ^ 3) * Real.exp (-c) ^ (k + 1) := by
    intro k
    refine le_trans (w2_env_k a c hc ha k) ?_
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    have : (1 : ℝ) ≤ (k : ℝ) + 1 := by have := (Nat.cast_nonneg k : (0 : ℝ) ≤ k); linarith
    nlinarith [pow_pos hc 3]
  have habs : Summable (fun k => |a k| * w k) :=
    Summable.of_nonneg_of_le (fun k => mul_nonneg (abs_nonneg _) (hw0 k)) hle hgeo
  have hs : Summable (fun k => a k * w k) := by
    refine Summable.of_norm ?_
    refine habs.congr fun k => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw0 k)]
  set f : ℕ → ℝ → ℝ := fun k t => a k * (Real.log t ^ 2 * Real.exp (-(c * (k + 1) * t))) with hfdef
  have hi : ∀ k, IntegrableOn (f k) (Ioi 1) := fun k =>
    (logsq_integrable (c * (k + 1)) (by positivity)).const_mul (a k)
  have hnorm : ∀ k, ∫ t in Ioi (1 : ℝ), ‖f k t‖ = |a k| * w k := by
    intro k
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    simp only [hfdef, Real.norm_eq_abs, abs_mul]
    rw [abs_of_nonneg (sq_nonneg (Real.log t)), abs_of_pos (Real.exp_pos _)]
  have hsn : Summable fun k => ∫ t in Ioi (1 : ℝ), ‖f k t‖ := by
    simp_rw [hnorm]; exact habs
  have hswap := logmoment_swap f hi hsn
  refine ⟨hs, ?_⟩
  have e1 : ∫ t in Ioi (1 : ℝ), Real.log t ^ 2 * F t = ∫ t in Ioi (1 : ℝ), ∑' k, f k t := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    simp only [hfdef]
    rw [hser t ht, ← tsum_mul_left]
    congr 1; funext k; ring
  rw [e1, hswap]
  congr 1; funext k
  simp only [hfdef]
  rw [integral_const_mul]

/-- head lower bound + closed-form tail ⇒ ∫_(1,∞) log² t · F t > 0. -/
theorem logsq_pos_of_cert (F : ℝ → ℝ) (a : ℕ → ℝ) (c : ℝ) (hc : 0 < c) (ha : ∀ k, |a k| ≤ ((k : ℝ) + 1) ^ 2)
    (hser : ∀ t : ℝ, 1 < t → F t = ∑' k : ℕ, a k * Real.exp (-(c * (k + 1) * t)))
    (K : ℕ) (lo : ℝ)
    (hhead : lo ≤ ∑ k ∈ Finset.range K,
      a k * ∫ t in Ioi (1 : ℝ), Real.log t ^ 2 * Real.exp (-(c * (k + 1) * t)))
    (hlt : (4 / (c ^ 3 * ((K : ℝ) + 1))) * Real.exp (-c) ^ (K + 1) * (1 - Real.exp (-c))⁻¹ < lo) :
    0 < ∫ t in Ioi (1 : ℝ), Real.log t ^ 2 * F t := by
  obtain ⟨hs, heq⟩ := logsq_tsum F a c hc ha hser
  rw [heq]
  set w : ℕ → ℝ := fun k => ∫ t in Ioi (1 : ℝ), Real.log t ^ 2 * Real.exp (-(c * (k + 1) * t)) with hwdef
  have hw0 : ∀ k, 0 ≤ w k := fun k =>
    setIntegral_nonneg measurableSet_Ioi fun t _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  set r := Real.exp (-c) with hr
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := by rw [hr]; exact Real.exp_lt_one_iff.mpr (by linarith)
  have hK1 : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  refine tsum_pos_of_head_and_tail a w hw0 hs K lo _ hhead (fun m => ?_) hlt
  calc ∑ n ∈ Finset.range m, |a (n + K)| * w (n + K)
      ≤ ∑ n ∈ Finset.range m, (4 / (c ^ 3 * ((K : ℝ) + 1))) * r ^ (K + 1) * r ^ n := by
        refine Finset.sum_le_sum fun n _ => ?_
        refine le_trans (w2_env_k a c hc ha (n + K)) ?_
        have hpow : r ^ (n + K + 1) = r ^ (K + 1) * r ^ n := by rw [← pow_add]; ring_nf
        rw [hpow, ← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
        have : ((K : ℝ) + 1) ≤ ((n + K : ℕ) : ℝ) + 1 := by push_cast; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
        exact mul_le_mul_of_nonneg_left this (by positivity)
    _ = (4 / (c ^ 3 * ((K : ℝ) + 1))) * r ^ (K + 1) * ∑ n ∈ Finset.range m, r ^ n := by rw [Finset.mul_sum]
    _ ≤ (4 / (c ^ 3 * ((K : ℝ) + 1))) * r ^ (K + 1) * (1 - r)⁻¹ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [← tsum_geometric_of_lt_one hr0 hr1]
        exact (summable_geometric_of_lt_one hr0 hr1).sum_le_tsum _ (fun n _ => pow_nonneg hr0 n)

end B353

#print axioms B353.w2_U
#print axioms B353.w2_L
#print axioms B353.logsq_pos_of_cert

/-! ### E353 numeric certificate: Λ''(1)/2 = ∫_(1,∞) log² t · F t ≥ 500 > 0 (head K = 3499, staircase w(0) ≥ 7745,
closed-form tail < 500). Coefficients a_m = (m/353)·a_m(32a) checked by `decide +kernel`. -/
set_option maxRecDepth 400000
set_option synthInstance.maxSize 1000000
set_option synthInstance.maxHeartbeats 0
namespace B353

def hcF (n m : ℕ) : ℤ :=
  ((Finset.Icc (-(m : ℤ)) m ×ˢ Finset.Icc (-(m : ℤ)) m).filter (fun ab =>
      ab.1 ^ 2 + ab.2 ^ 2 = (n : ℤ) ∧ ab.1 % 2 = 1 ∧ ab.2 % 2 = 0 ∧ (ab.1 + ab.2) % 4 = 1)).sum (fun ab => ab.1)

theorem sq_box (a : ℤ) (m n : ℕ) (hn : n < (m + 1) ^ 2) (h : a ^ 2 ≤ (n : ℤ)) : -(m : ℤ) ≤ a ∧ a ≤ m := by
  have hn' : (n : ℤ) < ((m : ℤ) + 1) ^ 2 := by exact_mod_cast hn
  constructor
  · by_contra hc
    push_neg at hc
    have h1 : 0 ≤ -a - (m + 1) := by linarith
    have h2 : 0 ≤ -a + (m + 1) := by linarith
    nlinarith [mul_nonneg h1 h2]
  · by_contra hc
    push_neg at hc
    have h1 : 0 ≤ a - (m + 1) := by linarith
    have h2 : 0 ≤ a + (m + 1) := by linarith
    nlinarith [mul_nonneg h1 h2]

theorem hc_eq_hcF (n m : ℕ) (hmn : m ≤ n) (hn : n < (m + 1) ^ 2) : hc n = hcF n m := by
  unfold hc hcF
  congr 1
  ext ⟨a, b⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨-, hsq, rest⟩
    have ha := sq_box a m n hn (by nlinarith [sq_nonneg b])
    have hb := sq_box b m n hn (by nlinarith [sq_nonneg a])
    exact ⟨⟨ha, hb⟩, hsq, rest⟩
  · rintro ⟨⟨⟨h1, h2⟩, h3, h4⟩, hsq, rest⟩
    have hm : (m : ℤ) ≤ n := by exact_mod_cast hmn
    exact ⟨⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, hsq, rest⟩

theorem hc_fast (m : ℕ) : hc m = hcF m (Nat.sqrt m) :=
  hc_eq_hcF m (Nat.sqrt m) (Nat.sqrt_le_self m) (Nat.lt_succ_sqrt' m)

/-- the two candidate b's for a given a (b² = n − a²). -/
def cand (n : ℕ) (a : ℤ) : Finset ℤ := {Int.sqrt ((n : ℤ) - a ^ 2), -Int.sqrt ((n : ℤ) - a ^ 2)}

/-- O(√n) form of hcF: for each a only the two candidate b's. -/
def hcS (n m : ℕ) : ℤ :=
  (Finset.Icc (-(m : ℤ)) m).sum (fun a => ((cand n a).filter (fun b =>
      a ^ 2 + b ^ 2 = (n : ℤ) ∧ a % 2 = 1 ∧ b % 2 = 0 ∧ (a + b) % 4 = 1)).sum (fun _ => a))

theorem filt_eq (n : ℕ) (a : ℤ) :
    (Finset.Icc (-((Nat.sqrt n : ℕ) : ℤ)) (Nat.sqrt n)).filter (fun b =>
      a ^ 2 + b ^ 2 = (n : ℤ) ∧ a % 2 = 1 ∧ b % 2 = 0 ∧ (a + b) % 4 = 1) =
    (cand n a).filter (fun b => a ^ 2 + b ^ 2 = (n : ℤ) ∧ a % 2 = 1 ∧ b % 2 = 0 ∧ (a + b) % 4 = 1) := by
  ext b
  simp only [cand, Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨-, h⟩
    refine ⟨?_, h⟩
    have hb : (n : ℤ) - a ^ 2 = b * b := by linear_combination h.1.symm
    rw [hb, Int.sqrt_eq]
    rcases Int.natAbs_eq b with e | e
    · exact Or.inl e
    · exact Or.inr e
  · rintro ⟨-, h⟩
    refine ⟨?_, h⟩
    exact sq_box b (Nat.sqrt n) n (Nat.lt_succ_sqrt' n) (by nlinarith [sq_nonneg a, h.1])

theorem hcF_eq_hcS (n : ℕ) : hcF n (Nat.sqrt n) = hcS n (Nat.sqrt n) := by
  unfold hcF hcS
  rw [Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [← filt_eq n a, Finset.sum_filter]

theorem of_chunk (S : List ℕ) (g : ℕ → ℤ) (a B m : ℕ)
    (h : (List.range' a B).all (fun m => S.contains m || decide (0 ≤ g m)) = true)
    (h1 : a ≤ m) (h2 : m < a + B) : m ∈ S ∨ 0 ≤ g m := by
  have := List.all_eq_true.mp h m (List.mem_range'_1.mpr ⟨h1, h2⟩)
  simp only [Bool.or_eq_true, decide_eq_true_eq] at this
  rcases this with h | h
  · left; simpa using h
  · right; exact h

def chiT353 : List ℤ := [0, 1, 1, -1, 1, -1, -1, -1, 1, 1, -1, 1, -1, -1, -1, 1, 1, 1, 1, 1, -1, 1, 1, 1, -1, 1, -1, -1, -1, 1, 1, -1, 1, -1, 1, 1, 1, -1, 1, 1, -1, 1, 1, 1, 1, -1, 1, 1, -1, 1, 1, -1, -1, -1, -1, -1, -1, -1, 1, -1, 1, 1, -1, -1, 1, 1, -1, -1, 1, -1, 1, -1, 1, 1, -1, -1, 1, -1, 1, -1, -1, 1, 1, 1, 1, -1, 1, -1, 1, -1, -1, 1, 1, 1, 1, -1, -1, 1, 1, 1, 1, -1, -1, -1, -1, -1, -1, -1, -1, 1, -1, 1, -1, 1, -1, -1, 1, -1, -1, -1, 1, 1, 1, -1, -1, -1, -1, 1, 1, -1, 1, 1, -1, -1, -1, 1, 1, -1, -1, -1, 1, -1, -1, -1, 1, -1, 1, -1, -1, -1, -1, -1, 1, 1, -1, 1, 1, 1, -1, 1, -1, -1, 1, -1, 1, 1, 1, 1, 1, 1, -1, 1, 1, -1, -1, -1, 1, 1, -1, -1, -1, 1, 1, -1, 1, 1, 1, 1, 1, 1, -1, 1, -1, -1, 1, -1, 1, 1, 1, -1, 1, 1, -1, -1, -1, -1, -1, 1, -1, 1, -1, -1, -1, 1, -1, -1, -1, 1, 1, -1, -1, -1, 1, 1, -1, 1, 1, -1, -1, -1, -1, 1, 1, 1, -1, -1, -1, 1, -1, -1, 1, -1, 1, -1, 1, -1, -1, -1, -1, -1, -1, -1, -1, 1, 1, 1, 1, -1, -1, 1, 1, 1, 1, -1, -1, 1, -1, 1, -1, 1, 1, 1, 1, -1, -1, 1, -1, 1, -1, -1, 1, 1, -1, 1, -1, 1, -1, -1, 1, 1, -1, -1, 1, 1, -1, 1, -1, -1, -1, -1, -1, -1, -1, 1, 1, -1, 1, 1, -1, 1, 1, 1, 1, -1, 1, 1, -1, 1, 1, 1, -1, 1, -1, 1, 1, -1, -1, -1, 1, -1, 1, 1, 1, -1, 1, 1, 1, 1, 1, -1, -1, -1, 1, -1, 1, 1, -1, -1, -1, 1, -1, 1, 1]
def chi353 (m : ℕ) : ℤ := chiT353.getD (m % 353) 0
def cF353 (m : ℕ) : ℤ := chi353 m * hcS m (Nat.sqrt m)

theorem jac353 (m : ℕ) : jacobiSym (m : ℤ) 353 = chi353 m := by
  rw [jacobiSym.mod_left]
  have e : ((m : ℤ) % ((353 : ℕ) : ℤ)) = ((m % 353 : ℕ) : ℤ) := by omega
  have e2 : chi353 m = chi353 (m % 353) := by simp only [chi353, Nat.mod_mod]
  rw [e, e2]
  have hr := Nat.mod_lt m (by norm_num : 353 > 0)
  generalize m % 353 = r at hr ⊢
  interval_cases r <;> norm_num [chi353, chiT353]

theorem aval353 (m : ℕ) (hm : m ≠ 0) : (EnT41.EnQ 353).LFunction m = cF353 m := by
  haveI : Fact (Nat.Prime 353) := ⟨by norm_num⟩
  have h : (EnT41.EnQ 353).LFunction m = jacobiSym (m : ℤ) 353 * E32Q.LFunction m := by
    rw [← EnT41.χn_eq_jacobiSym 353 m]
    exact EnT41.En_coeff_match_chi 353 (by norm_num) m hm
  rw [h, E32_LFunction_eq_hc, jac353, hc_fast, hcF_eq_hcS]
  rfl

theorem cv353_1 : cF353 1 = 1 := by decide +kernel
theorem cv353_9 : cF353 9 = -3 := by decide +kernel
theorem cv353_13 : cF353 13 = -6 := by decide +kernel
theorem cv353_25 : cF353 25 = -1 := by decide +kernel
theorem cv353_29 : cF353 29 = -10 := by decide +kernel
theorem cv353_45 : cF353 45 = -6 := by decide +kernel
theorem cv353_49 : cF353 49 = -7 := by decide +kernel
theorem cv353_53 : cF353 53 = -14 := by decide +kernel
theorem cv353_61 : cF353 61 = -10 := by decide +kernel
theorem cv353_65 : cF353 65 = -12 := by decide +kernel
theorem cv353_73 : cF353 73 = -6 := by decide +kernel
theorem cv353_89 : cF353 89 = -10 := by decide +kernel
theorem cv353_113 : cF353 113 = -14 := by decide +kernel
theorem cv353_121 : cF353 121 = -11 := by decide +kernel
theorem cv353_125 : cF353 125 = -12 := by decide +kernel
theorem cv353_145 : cF353 145 = -20 := by decide +kernel
theorem cv353_149 : cF353 149 = -14 := by decide +kernel
theorem cv353_153 : cF353 153 = -6 := by decide +kernel
theorem cv353_181 : cF353 181 = -18 := by decide +kernel
theorem cv353_197 : cF353 197 = -2 := by decide +kernel
theorem cv353_221 : cF353 221 = -12 := by decide +kernel
theorem cv353_229 : cF353 229 = -30 := by decide +kernel
theorem cv353_245 : cF353 245 = -14 := by decide +kernel
theorem cv353_257 : cF353 257 = -2 := by decide +kernel
theorem cv353_265 : cF353 265 = -28 := by decide +kernel
theorem cv353_269 : cF353 269 = -26 := by decide +kernel
theorem cv353_277 : cF353 277 = -18 := by decide +kernel
theorem cv353_289 : cF353 289 = -13 := by decide +kernel
theorem cv353_293 : cF353 293 = -34 := by decide +kernel
theorem cv353_305 : cF353 305 = -20 := by decide +kernel
theorem cv353_313 : cF353 313 = -26 := by decide +kernel
theorem cv353_333 : cF353 333 = -6 := by decide +kernel
theorem cv353_349 : cF353 349 = -10 := by decide +kernel
theorem cv353_361 : cF353 361 = -19 := by decide +kernel
theorem cv353_365 : cF353 365 = -12 := by decide +kernel
theorem cv353_369 : cF353 369 = -30 := by decide +kernel
theorem cv353_373 : cF353 373 = -14 := by decide +kernel
theorem cv353_389 : cF353 389 = -34 := by decide +kernel
theorem cv353_401 : cF353 401 = -2 := by decide +kernel
theorem cv353_425 : cF353 425 = -2 := by decide +kernel
theorem cv353_433 : cF353 433 = -34 := by decide +kernel
theorem cv353_445 : cF353 445 = -20 := by decide +kernel
theorem cv353_457 : cF353 457 = -42 := by decide +kernel
theorem cv353_461 : cF353 461 = -38 := by decide +kernel
theorem cv353_481 : cF353 481 = -12 := by decide +kernel
theorem cv353_493 : cF353 493 = -20 := by decide +kernel
theorem cv353_509 : cF353 509 = -10 := by decide +kernel
theorem cv353_521 : cF353 521 = -22 := by decide +kernel
theorem cv353_529 : cF353 529 = -23 := by decide +kernel
theorem cv353_533 : cF353 533 = -60 := by decide +kernel
theorem cv353_541 : cF353 541 = -42 := by decide +kernel
theorem cv353_557 : cF353 557 = -38 := by decide +kernel
theorem cv353_565 : cF353 565 = -28 := by decide +kernel
theorem cv353_569 : cF353 569 = -26 := by decide +kernel
theorem cv353_577 : cF353 577 = -2 := by decide +kernel
theorem cv353_593 : cF353 593 = -46 := by decide +kernel
theorem cv353_601 : cF353 601 = -10 := by decide +kernel
theorem cv353_605 : cF353 605 = -22 := by decide +kernel
theorem cv353_613 : cF353 613 = -34 := by decide +kernel
theorem cv353_625 : cF353 625 = -19 := by decide +kernel
theorem cv353_677 : cF353 677 = -2 := by decide +kernel
theorem cv353_709 : cF353 709 = -30 := by decide +kernel
theorem cv353_729 : cF353 729 = -27 := by decide +kernel
theorem cv353_733 : cF353 733 = -54 := by decide +kernel
theorem cv353_745 : cF353 745 = -28 := by decide +kernel
theorem cv353_765 : cF353 765 = -12 := by decide +kernel
theorem cv353_769 : cF353 769 = -50 := by decide +kernel
theorem cv353_809 : cF353 809 = -10 := by decide +kernel
theorem cv353_829 : cF353 829 = -54 := by decide +kernel
theorem cv353_833 : cF353 833 = -14 := by decide +kernel
theorem cv353_853 : cF353 853 = -46 := by decide +kernel
theorem cv353_857 : cF353 857 = -58 := by decide +kernel
theorem cv353_873 : cF353 873 = -54 := by decide +kernel
theorem cv353_877 : cF353 877 = -58 := by decide +kernel
theorem cv353_881 : cF353 881 = -50 := by decide +kernel
theorem cv353_901 : cF353 901 = -28 := by decide +kernel
theorem cv353_905 : cF353 905 = -36 := by decide +kernel
theorem cv353_909 : cF353 909 = -6 := by decide +kernel
theorem cv353_925 : cF353 925 = -2 := by decide +kernel
theorem cv353_929 : cF353 929 = -46 := by decide +kernel
theorem cv353_937 : cF353 937 = -38 := by decide +kernel
theorem cv353_953 : cF353 953 = -26 := by decide +kernel
theorem cv353_961 : cF353 961 = -31 := by decide +kernel
theorem cv353_977 : cF353 977 = -62 := by decide +kernel
theorem cv353_981 : cF353 981 = -18 := by decide +kernel
theorem cv353_985 : cF353 985 = -4 := by decide +kernel
theorem cv353_997 : cF353 997 = -62 := by decide +kernel
theorem cv353_1009 : cF353 1009 = -30 := by decide +kernel
theorem cv353_1025 : cF353 1025 = -10 := by decide +kernel
theorem cv353_1037 : cF353 1037 = -20 := by decide +kernel
theorem cv353_1049 : cF353 1049 = -10 := by decide +kernel
theorem cv353_1053 : cF353 1053 = -54 := by decide +kernel
theorem cv353_1073 : cF353 1073 = -20 := by decide +kernel
theorem cv353_1093 : cF353 1093 = -66 := by decide +kernel
theorem cv353_1105 : cF353 1105 = -24 := by decide +kernel
theorem cv353_1109 : cF353 1109 = -50 := by decide +kernel
theorem cv353_1117 : cF353 1117 = -42 := by decide +kernel
theorem cv353_1129 : cF353 1129 = -54 := by decide +kernel
theorem cv353_1145 : cF353 1145 = -60 := by decide +kernel
theorem cv353_1181 : cF353 1181 = -10 := by decide +kernel
theorem cv353_1189 : cF353 1189 = -100 := by decide +kernel
theorem cv353_1193 : cF353 1193 = -26 := by decide +kernel
theorem cv353_1201 : cF353 1201 = -50 := by decide +kernel
theorem cv353_1213 : cF353 1213 = -54 := by decide +kernel
theorem cv353_1229 : cF353 1229 = -70 := by decide +kernel
theorem cv353_1233 : cF353 1233 = -66 := by decide +kernel
theorem cv353_1241 : cF353 1241 = -12 := by decide +kernel
theorem cv353_1261 : cF353 1261 = -108 := by decide +kernel
theorem cv353_1285 : cF353 1285 = -4 := by decide +kernel
theorem cv353_1297 : cF353 1297 = -2 := by decide +kernel
theorem cv353_1301 : cF353 1301 = -50 := by decide +kernel
theorem cv353_1313 : cF353 1313 = -12 := by decide +kernel
theorem cv353_1345 : cF353 1345 = -52 := by decide +kernel
theorem cv353_1369 : cF353 1369 = -33 := by decide +kernel
theorem cv353_1373 : cF353 1373 = -74 := by decide +kernel
theorem cv353_1381 : cF353 1381 = -30 := by decide +kernel
theorem cv353_1385 : cF353 1385 = -36 := by decide +kernel
theorem cv353_1409 : cF353 1409 = -50 := by decide +kernel
theorem cv353_1413 : cF353 1413 = -66 := by decide +kernel
theorem cv353_1417 : cF353 1417 = -36 := by decide +kernel
theorem cv353_1445 : cF353 1445 = -26 := by decide +kernel
theorem cv353_1465 : cF353 1465 = -68 := by decide +kernel
theorem cv353_1489 : cF353 1489 = -66 := by decide +kernel
theorem cv353_1513 : cF353 1513 = -20 := by decide +kernel
theorem cv353_1521 : cF353 1521 = -69 := by decide +kernel
theorem cv353_1549 : cF353 1549 = -70 := by decide +kernel
theorem cv353_1557 : cF353 1557 = -78 := by decide +kernel
theorem cv353_1565 : cF353 1565 = -52 := by decide +kernel
theorem cv353_1597 : cF353 1597 = -42 := by decide +kernel
theorem cv353_1609 : cF353 1609 = -6 := by decide +kernel
theorem cv353_1613 : cF353 1613 = -26 := by decide +kernel
theorem cv353_1665 : cF353 1665 = -12 := by decide +kernel
theorem cv353_1669 : cF353 1669 = -30 := by decide +kernel
theorem cv353_1693 : cF353 1693 = -74 := by decide +kernel
theorem cv353_1709 : cF353 1709 = -70 := by decide +kernel
theorem cv353_1721 : cF353 1721 = -22 := by decide +kernel
theorem cv353_1733 : cF353 1733 = -34 := by decide +kernel
theorem cv353_1737 : cF353 1737 = -42 := by decide +kernel
theorem cv353_1745 : cF353 1745 = -20 := by decide +kernel
theorem cv353_1781 : cF353 1781 = -132 := by decide +kernel
theorem cv353_1801 : cF353 1801 = -70 := by decide +kernel
theorem cv353_1805 : cF353 1805 = -38 := by decide +kernel
theorem cv353_1813 : cF353 1813 = -14 := by decide +kernel
theorem cv353_1845 : cF353 1845 = -60 := by decide +kernel
theorem cv353_1849 : cF353 1849 = -43 := by decide +kernel
theorem cv353_1861 : cF353 1861 = -62 := by decide +kernel
theorem cv353_1865 : cF353 1865 = -28 := by decide +kernel
theorem cv353_1873 : cF353 1873 = -66 := by decide +kernel
theorem cv353_1889 : cF353 1889 = -34 := by decide +kernel
theorem cv353_1921 : cF353 1921 = -28 := by decide +kernel
theorem cv353_1933 : cF353 1933 = -26 := by decide +kernel
theorem cv353_1945 : cF353 1945 = -68 := by decide +kernel
theorem cv353_1961 : cF353 1961 = -28 := by decide +kernel
theorem cv353_1973 : cF353 1973 = -46 := by decide +kernel
theorem cv353_1997 : cF353 1997 = -58 := by decide +kernel
theorem cv353_2005 : cF353 2005 = -4 := by decide +kernel
theorem cv353_2009 : cF353 2009 = -70 := by decide +kernel
theorem cv353_2017 : cF353 2017 = -18 := by decide +kernel
theorem cv353_2025 : cF353 2025 = -9 := by decide +kernel
theorem cv353_2041 : cF353 2041 = -132 := by decide +kernel
theorem cv353_2053 : cF353 2053 = -34 := by decide +kernel
theorem cv353_2057 : cF353 2057 = -22 := by decide +kernel
theorem cv353_2069 : cF353 2069 = -50 := by decide +kernel
theorem cv353_2081 : cF353 2081 = -82 := by decide +kernel
theorem cv353_2097 : cF353 2097 = -78 := by decide +kernel
theorem cv353_2113 : cF353 2113 = -66 := by decide +kernel
theorem cv353_2125 : cF353 2125 = -24 := by decide +kernel
theorem cv353_2129 : cF353 2129 = -46 := by decide +kernel
theorem cv353_2141 : cF353 2141 = -10 := by decide +kernel
theorem cv353_2161 : cF353 2161 = -30 := by decide +kernel
theorem cv353_2165 : cF353 2165 = -68 := by decide +kernel
theorem cv353_2169 : cF353 2169 = -90 := by decide +kernel
theorem cv353_2173 : cF353 2173 = -140 := by decide +kernel
theorem cv353_2197 : cF353 2197 = -60 := by decide +kernel
theorem cv353_2209 : cF353 2209 = -47 := by decide +kernel
theorem cv353_2213 : cF353 2213 = -94 := by decide +kernel
theorem cv353_2237 : cF353 2237 = -22 := by decide +kernel
theorem cv353_2249 : cF353 2249 = -156 := by decide +kernel
theorem cv353_2257 : cF353 2257 = -20 := by decide +kernel
theorem cv353_2273 : cF353 2273 = -94 := by decide +kernel
theorem cv353_2281 : cF353 2281 = -90 := by decide +kernel
theorem cv353_2285 : cF353 2285 = -84 := by decide +kernel
theorem cv353_2293 : cF353 2293 = -46 := by decide +kernel
theorem cv353_2305 : cF353 2305 = -76 := by decide +kernel
theorem cv353_2333 : cF353 2333 = -86 := by decide +kernel
theorem cv353_2349 : cF353 2349 = -90 := by decide +kernel
theorem cv353_2381 : cF353 2381 = -70 := by decide +kernel
theorem cv353_2389 : cF353 2389 = -50 := by decide +kernel
theorem cv353_2405 : cF353 2405 = -24 := by decide +kernel
theorem cv353_2417 : cF353 2417 = -98 := by decide +kernel
theorem cv353_2425 : cF353 2425 = -18 := by decide +kernel
theorem cv353_2437 : cF353 2437 = -98 := by decide +kernel
theorem cv353_2465 : cF353 2465 = -40 := by decide +kernel
theorem cv353_2477 : cF353 2477 = -38 := by decide +kernel
theorem cv353_2501 : cF353 2501 = -100 := by decide +kernel
theorem cv353_2509 : cF353 2509 = -84 := by decide +kernel
theorem cv353_2521 : cF353 2521 = -70 := by decide +kernel
theorem cv353_2525 : cF353 2525 = -2 := by decide +kernel
theorem cv353_2529 : cF353 2529 = -30 := by decide +kernel
theorem cv353_2533 : cF353 2533 = -28 := by decide +kernel
theorem cv353_2545 : cF353 2545 = -20 := by decide +kernel
theorem cv353_2557 : cF353 2557 = -42 := by decide +kernel
theorem cv353_2605 : cF353 2605 = -44 := by decide +kernel
theorem cv353_2617 : cF353 2617 = -102 := by decide +kernel
theorem cv353_2621 : cF353 2621 = -22 := by decide +kernel
theorem cv353_2633 : cF353 2633 = -86 := by decide +kernel
theorem cv353_2645 : cF353 2645 = -46 := by decide +kernel
theorem cv353_2665 : cF353 2665 = -120 := by decide +kernel
theorem cv353_2677 : cF353 2677 = -78 := by decide +kernel
theorem cv353_2701 : cF353 2701 = -12 := by decide +kernel
theorem cv353_2705 : cF353 2705 = -84 := by decide +kernel
theorem cv353_2713 : cF353 2713 = -6 := by decide +kernel
theorem cv353_2725 : cF353 2725 = -6 := by decide +kernel
theorem cv353_2729 : cF353 2729 = -10 := by decide +kernel
theorem cv353_2741 : cF353 2741 = -50 := by decide +kernel
theorem cv353_2749 : cF353 2749 = -86 := by decide +kernel
theorem cv353_2785 : cF353 2785 = -76 := by decide +kernel
theorem cv353_2789 : cF353 2789 = -34 := by decide +kernel
theorem cv353_2797 : cF353 2797 = -102 := by decide +kernel
theorem cv353_2813 : cF353 2813 = -180 := by decide +kernel
theorem cv353_2833 : cF353 2833 = -46 := by decide +kernel
theorem cv353_2845 : cF353 2845 = -52 := by decide +kernel
theorem cv353_2853 : cF353 2853 = -66 := by decide +kernel
theorem cv353_2861 : cF353 2861 = -38 := by decide +kernel
theorem cv353_2885 : cF353 2885 = -4 := by decide +kernel
theorem cv353_2897 : cF353 2897 = -62 := by decide +kernel
theorem cv353_2917 : cF353 2917 = -2 := by decide +kernel
theorem cv353_2925 : cF353 2925 = -18 := by decide +kernel
theorem cv353_2929 : cF353 2929 = -20 := by decide +kernel
theorem cv353_2953 : cF353 2953 = -106 := by decide +kernel
theorem cv353_2965 : cF353 2965 = -92 := by decide +kernel
theorem cv353_2969 : cF353 2969 = -74 := by decide +kernel
theorem cv353_2993 : cF353 2993 = -60 := by decide +kernel
theorem cv353_3001 : cF353 3001 = -102 := by decide +kernel
theorem cv353_3005 : cF353 3005 = -20 := by decide +kernel
theorem cv353_3029 : cF353 3029 = -156 := by decide +kernel
theorem cv353_3033 : cF353 3033 = -54 := by decide +kernel
theorem cv353_3041 : cF353 3041 = -110 := by decide +kernel
theorem cv353_3065 : cF353 3065 = -68 := by decide +kernel
theorem cv353_3077 : cF353 3077 = -36 := by decide +kernel
theorem cv353_3089 : cF353 3089 = -110 := by decide +kernel
theorem cv353_3133 : cF353 3133 = -180 := by decide +kernel
theorem cv353_3137 : cF353 3137 = -2 := by decide +kernel
theorem cv353_3161 : cF353 3161 = -60 := by decide +kernel
theorem cv353_3169 : cF353 3169 = -110 := by decide +kernel
theorem cv353_3181 : cF353 3181 = -90 := by decide +kernel
theorem cv353_3217 : cF353 3217 = -18 := by decide +kernel
theorem cv353_3229 : cF353 3229 = -54 := by decide +kernel
theorem cv353_3253 : cF353 3253 = -114 := by decide +kernel
theorem cv353_3293 : cF353 3293 = -20 := by decide +kernel
theorem cv353_3349 : cF353 3349 = -4 := by decide +kernel
theorem cv353_3361 : cF353 3361 = -30 := by decide +kernel
theorem cv353_3385 : cF353 3385 = -4 := by decide +kernel
theorem cv353_3393 : cF353 3393 = -180 := by decide +kernel
theorem cv353_3413 : cF353 3413 = -14 := by decide +kernel
theorem cv353_3425 : cF353 3425 = -22 := by decide +kernel
theorem cv353_3433 : cF353 3433 = -54 := by decide +kernel
theorem cv353_3449 : cF353 3449 = -86 := by decide +kernel
theorem cv353_3457 : cF353 3457 = -78 := by decide +kernel
theorem cv353_3461 : cF353 3461 = -62 := by decide +kernel
theorem cv353_3469 : cF353 3469 = -90 := by decide +kernel
theorem cv353_3481 : cF353 3481 = -59 := by decide +kernel
theorem cv353 : cF353 1 = 1 ∧ cF353 9 = -3 ∧ cF353 13 = -6 ∧ cF353 25 = -1 ∧ cF353 29 = -10 ∧ cF353 45 = -6 ∧ cF353 49 = -7 ∧ cF353 53 = -14 ∧ cF353 61 = -10 ∧ cF353 65 = -12 ∧ cF353 73 = -6 ∧ cF353 89 = -10 ∧ cF353 113 = -14 ∧ cF353 121 = -11 ∧ cF353 125 = -12 ∧ cF353 145 = -20 ∧ cF353 149 = -14 ∧ cF353 153 = -6 ∧ cF353 181 = -18 ∧ cF353 197 = -2 ∧ cF353 221 = -12 ∧ cF353 229 = -30 ∧ cF353 245 = -14 ∧ cF353 257 = -2 ∧ cF353 265 = -28 ∧ cF353 269 = -26 ∧ cF353 277 = -18 ∧ cF353 289 = -13 ∧ cF353 293 = -34 ∧ cF353 305 = -20 ∧ cF353 313 = -26 ∧ cF353 333 = -6 ∧ cF353 349 = -10 ∧ cF353 361 = -19 ∧ cF353 365 = -12 ∧ cF353 369 = -30 ∧ cF353 373 = -14 ∧ cF353 389 = -34 ∧ cF353 401 = -2 ∧ cF353 425 = -2 ∧ cF353 433 = -34 ∧ cF353 445 = -20 ∧ cF353 457 = -42 ∧ cF353 461 = -38 ∧ cF353 481 = -12 ∧ cF353 493 = -20 ∧ cF353 509 = -10 ∧ cF353 521 = -22 ∧ cF353 529 = -23 ∧ cF353 533 = -60 ∧ cF353 541 = -42 ∧ cF353 557 = -38 ∧ cF353 565 = -28 ∧ cF353 569 = -26 ∧ cF353 577 = -2 ∧ cF353 593 = -46 ∧ cF353 601 = -10 ∧ cF353 605 = -22 ∧ cF353 613 = -34 ∧ cF353 625 = -19 ∧ cF353 677 = -2 ∧ cF353 709 = -30 ∧ cF353 729 = -27 ∧ cF353 733 = -54 ∧ cF353 745 = -28 ∧ cF353 765 = -12 ∧ cF353 769 = -50 ∧ cF353 809 = -10 ∧ cF353 829 = -54 ∧ cF353 833 = -14 ∧ cF353 853 = -46 ∧ cF353 857 = -58 ∧ cF353 873 = -54 ∧ cF353 877 = -58 ∧ cF353 881 = -50 ∧ cF353 901 = -28 ∧ cF353 905 = -36 ∧ cF353 909 = -6 ∧ cF353 925 = -2 ∧ cF353 929 = -46 ∧ cF353 937 = -38 ∧ cF353 953 = -26 ∧ cF353 961 = -31 ∧ cF353 977 = -62 ∧ cF353 981 = -18 ∧ cF353 985 = -4 ∧ cF353 997 = -62 ∧ cF353 1009 = -30 ∧ cF353 1025 = -10 ∧ cF353 1037 = -20 ∧ cF353 1049 = -10 ∧ cF353 1053 = -54 ∧ cF353 1073 = -20 ∧ cF353 1093 = -66 ∧ cF353 1105 = -24 ∧ cF353 1109 = -50 ∧ cF353 1117 = -42 ∧ cF353 1129 = -54 ∧ cF353 1145 = -60 ∧ cF353 1181 = -10 ∧ cF353 1189 = -100 ∧ cF353 1193 = -26 ∧ cF353 1201 = -50 ∧ cF353 1213 = -54 ∧ cF353 1229 = -70 ∧ cF353 1233 = -66 ∧ cF353 1241 = -12 ∧ cF353 1261 = -108 ∧ cF353 1285 = -4 ∧ cF353 1297 = -2 ∧ cF353 1301 = -50 ∧ cF353 1313 = -12 ∧ cF353 1345 = -52 ∧ cF353 1369 = -33 ∧ cF353 1373 = -74 ∧ cF353 1381 = -30 ∧ cF353 1385 = -36 ∧ cF353 1409 = -50 ∧ cF353 1413 = -66 ∧ cF353 1417 = -36 ∧ cF353 1445 = -26 ∧ cF353 1465 = -68 ∧ cF353 1489 = -66 ∧ cF353 1513 = -20 ∧ cF353 1521 = -69 ∧ cF353 1549 = -70 ∧ cF353 1557 = -78 ∧ cF353 1565 = -52 ∧ cF353 1597 = -42 ∧ cF353 1609 = -6 ∧ cF353 1613 = -26 ∧ cF353 1665 = -12 ∧ cF353 1669 = -30 ∧ cF353 1693 = -74 ∧ cF353 1709 = -70 ∧ cF353 1721 = -22 ∧ cF353 1733 = -34 ∧ cF353 1737 = -42 ∧ cF353 1745 = -20 ∧ cF353 1781 = -132 ∧ cF353 1801 = -70 ∧ cF353 1805 = -38 ∧ cF353 1813 = -14 ∧ cF353 1845 = -60 ∧ cF353 1849 = -43 ∧ cF353 1861 = -62 ∧ cF353 1865 = -28 ∧ cF353 1873 = -66 ∧ cF353 1889 = -34 ∧ cF353 1921 = -28 ∧ cF353 1933 = -26 ∧ cF353 1945 = -68 ∧ cF353 1961 = -28 ∧ cF353 1973 = -46 ∧ cF353 1997 = -58 ∧ cF353 2005 = -4 ∧ cF353 2009 = -70 ∧ cF353 2017 = -18 ∧ cF353 2025 = -9 ∧ cF353 2041 = -132 ∧ cF353 2053 = -34 ∧ cF353 2057 = -22 ∧ cF353 2069 = -50 ∧ cF353 2081 = -82 ∧ cF353 2097 = -78 ∧ cF353 2113 = -66 ∧ cF353 2125 = -24 ∧ cF353 2129 = -46 ∧ cF353 2141 = -10 ∧ cF353 2161 = -30 ∧ cF353 2165 = -68 ∧ cF353 2169 = -90 ∧ cF353 2173 = -140 ∧ cF353 2197 = -60 ∧ cF353 2209 = -47 ∧ cF353 2213 = -94 ∧ cF353 2237 = -22 ∧ cF353 2249 = -156 ∧ cF353 2257 = -20 ∧ cF353 2273 = -94 ∧ cF353 2281 = -90 ∧ cF353 2285 = -84 ∧ cF353 2293 = -46 ∧ cF353 2305 = -76 ∧ cF353 2333 = -86 ∧ cF353 2349 = -90 ∧ cF353 2381 = -70 ∧ cF353 2389 = -50 ∧ cF353 2405 = -24 ∧ cF353 2417 = -98 ∧ cF353 2425 = -18 ∧ cF353 2437 = -98 ∧ cF353 2465 = -40 ∧ cF353 2477 = -38 ∧ cF353 2501 = -100 ∧ cF353 2509 = -84 ∧ cF353 2521 = -70 ∧ cF353 2525 = -2 ∧ cF353 2529 = -30 ∧ cF353 2533 = -28 ∧ cF353 2545 = -20 ∧ cF353 2557 = -42 ∧ cF353 2605 = -44 ∧ cF353 2617 = -102 ∧ cF353 2621 = -22 ∧ cF353 2633 = -86 ∧ cF353 2645 = -46 ∧ cF353 2665 = -120 ∧ cF353 2677 = -78 ∧ cF353 2701 = -12 ∧ cF353 2705 = -84 ∧ cF353 2713 = -6 ∧ cF353 2725 = -6 ∧ cF353 2729 = -10 ∧ cF353 2741 = -50 ∧ cF353 2749 = -86 ∧ cF353 2785 = -76 ∧ cF353 2789 = -34 ∧ cF353 2797 = -102 ∧ cF353 2813 = -180 ∧ cF353 2833 = -46 ∧ cF353 2845 = -52 ∧ cF353 2853 = -66 ∧ cF353 2861 = -38 ∧ cF353 2885 = -4 ∧ cF353 2897 = -62 ∧ cF353 2917 = -2 ∧ cF353 2925 = -18 ∧ cF353 2929 = -20 ∧ cF353 2953 = -106 ∧ cF353 2965 = -92 ∧ cF353 2969 = -74 ∧ cF353 2993 = -60 ∧ cF353 3001 = -102 ∧ cF353 3005 = -20 ∧ cF353 3029 = -156 ∧ cF353 3033 = -54 ∧ cF353 3041 = -110 ∧ cF353 3065 = -68 ∧ cF353 3077 = -36 ∧ cF353 3089 = -110 ∧ cF353 3133 = -180 ∧ cF353 3137 = -2 ∧ cF353 3161 = -60 ∧ cF353 3169 = -110 ∧ cF353 3181 = -90 ∧ cF353 3217 = -18 ∧ cF353 3229 = -54 ∧ cF353 3253 = -114 ∧ cF353 3293 = -20 ∧ cF353 3349 = -4 ∧ cF353 3361 = -30 ∧ cF353 3385 = -4 ∧ cF353 3393 = -180 ∧ cF353 3413 = -14 ∧ cF353 3425 = -22 ∧ cF353 3433 = -54 ∧ cF353 3449 = -86 ∧ cF353 3457 = -78 ∧ cF353 3461 = -62 ∧ cF353 3469 = -90 ∧ cF353 3481 = -59 :=
  ⟨cv353_1, cv353_9, cv353_13, cv353_25, cv353_29, cv353_45, cv353_49, cv353_53, cv353_61, cv353_65, cv353_73, cv353_89, cv353_113, cv353_121, cv353_125, cv353_145, cv353_149, cv353_153, cv353_181, cv353_197, cv353_221, cv353_229, cv353_245, cv353_257, cv353_265, cv353_269, cv353_277, cv353_289, cv353_293, cv353_305, cv353_313, cv353_333, cv353_349, cv353_361, cv353_365, cv353_369, cv353_373, cv353_389, cv353_401, cv353_425, cv353_433, cv353_445, cv353_457, cv353_461, cv353_481, cv353_493, cv353_509, cv353_521, cv353_529, cv353_533, cv353_541, cv353_557, cv353_565, cv353_569, cv353_577, cv353_593, cv353_601, cv353_605, cv353_613, cv353_625, cv353_677, cv353_709, cv353_729, cv353_733, cv353_745, cv353_765, cv353_769, cv353_809, cv353_829, cv353_833, cv353_853, cv353_857, cv353_873, cv353_877, cv353_881, cv353_901, cv353_905, cv353_909, cv353_925, cv353_929, cv353_937, cv353_953, cv353_961, cv353_977, cv353_981, cv353_985, cv353_997, cv353_1009, cv353_1025, cv353_1037, cv353_1049, cv353_1053, cv353_1073, cv353_1093, cv353_1105, cv353_1109, cv353_1117, cv353_1129, cv353_1145, cv353_1181, cv353_1189, cv353_1193, cv353_1201, cv353_1213, cv353_1229, cv353_1233, cv353_1241, cv353_1261, cv353_1285, cv353_1297, cv353_1301, cv353_1313, cv353_1345, cv353_1369, cv353_1373, cv353_1381, cv353_1385, cv353_1409, cv353_1413, cv353_1417, cv353_1445, cv353_1465, cv353_1489, cv353_1513, cv353_1521, cv353_1549, cv353_1557, cv353_1565, cv353_1597, cv353_1609, cv353_1613, cv353_1665, cv353_1669, cv353_1693, cv353_1709, cv353_1721, cv353_1733, cv353_1737, cv353_1745, cv353_1781, cv353_1801, cv353_1805, cv353_1813, cv353_1845, cv353_1849, cv353_1861, cv353_1865, cv353_1873, cv353_1889, cv353_1921, cv353_1933, cv353_1945, cv353_1961, cv353_1973, cv353_1997, cv353_2005, cv353_2009, cv353_2017, cv353_2025, cv353_2041, cv353_2053, cv353_2057, cv353_2069, cv353_2081, cv353_2097, cv353_2113, cv353_2125, cv353_2129, cv353_2141, cv353_2161, cv353_2165, cv353_2169, cv353_2173, cv353_2197, cv353_2209, cv353_2213, cv353_2237, cv353_2249, cv353_2257, cv353_2273, cv353_2281, cv353_2285, cv353_2293, cv353_2305, cv353_2333, cv353_2349, cv353_2381, cv353_2389, cv353_2405, cv353_2417, cv353_2425, cv353_2437, cv353_2465, cv353_2477, cv353_2501, cv353_2509, cv353_2521, cv353_2525, cv353_2529, cv353_2533, cv353_2545, cv353_2557, cv353_2605, cv353_2617, cv353_2621, cv353_2633, cv353_2645, cv353_2665, cv353_2677, cv353_2701, cv353_2705, cv353_2713, cv353_2725, cv353_2729, cv353_2741, cv353_2749, cv353_2785, cv353_2789, cv353_2797, cv353_2813, cv353_2833, cv353_2845, cv353_2853, cv353_2861, cv353_2885, cv353_2897, cv353_2917, cv353_2925, cv353_2929, cv353_2953, cv353_2965, cv353_2969, cv353_2993, cv353_3001, cv353_3005, cv353_3029, cv353_3033, cv353_3041, cv353_3065, cv353_3077, cv353_3089, cv353_3133, cv353_3137, cv353_3161, cv353_3169, cv353_3181, cv353_3217, cv353_3229, cv353_3253, cv353_3293, cv353_3349, cv353_3361, cv353_3385, cv353_3393, cv353_3413, cv353_3425, cv353_3433, cv353_3449, cv353_3457, cv353_3461, cv353_3469, cv353_3481⟩
def spec353 : List ℕ := [9, 13, 25, 29, 45, 49, 53, 61, 65, 73, 89, 113, 121, 125, 145, 149, 153, 181, 197, 221, 229, 245, 257, 265, 269, 277, 289, 293, 305, 313, 333, 349, 361, 365, 369, 373, 389, 401, 425, 433, 445, 457, 461, 481, 493, 509, 521, 529, 533, 541, 557, 565, 569, 577, 593, 601, 605, 613, 625, 677, 709, 729, 733, 745, 765, 769, 809, 829, 833, 853, 857, 873, 877, 881, 901, 905, 909, 925, 929, 937, 953, 961, 977, 981, 985, 997, 1009, 1025, 1037, 1049, 1053, 1073, 1093, 1105, 1109, 1117, 1129, 1145, 1181, 1189, 1193, 1201, 1213, 1229, 1233, 1241, 1261, 1285, 1297, 1301, 1313, 1345, 1369, 1373, 1381, 1385, 1409, 1413, 1417, 1445, 1465, 1489, 1513, 1521, 1549, 1557, 1565, 1597, 1609, 1613, 1665, 1669, 1693, 1709, 1721, 1733, 1737, 1745, 1781, 1801, 1805, 1813, 1845, 1849, 1861, 1865, 1873, 1889, 1921, 1933, 1945, 1961, 1973, 1997, 2005, 2009, 2017, 2025, 2041, 2053, 2057, 2069, 2081, 2097, 2113, 2125, 2129, 2141, 2161, 2165, 2169, 2173, 2197, 2209, 2213, 2237, 2249, 2257, 2273, 2281, 2285, 2293, 2305, 2333, 2349, 2381, 2389, 2405, 2417, 2425, 2437, 2465, 2477, 2501, 2509, 2521, 2525, 2529, 2533, 2545, 2557, 2605, 2617, 2621, 2633, 2645, 2665, 2677, 2701, 2705, 2713, 2725, 2729, 2741, 2749, 2785, 2789, 2797, 2813, 2833, 2845, 2853, 2861, 2885, 2897, 2917, 2925, 2929, 2953, 2965, 2969, 2993, 3001, 3005, 3029, 3033, 3041, 3065, 3077, 3089, 3133, 3137, 3161, 3169, 3181, 3217, 3229, 3253, 3293, 3349, 3361, 3385, 3393, 3413, 3425, 3433, 3449, 3457, 3461, 3469, 3481]
theorem cnC353_0 : (List.range' 0 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_1 : (List.range' 25 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_2 : (List.range' 50 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_3 : (List.range' 75 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_4 : (List.range' 100 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_5 : (List.range' 125 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_6 : (List.range' 150 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_7 : (List.range' 175 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_8 : (List.range' 200 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_9 : (List.range' 225 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_10 : (List.range' 250 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_11 : (List.range' 275 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_12 : (List.range' 300 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_13 : (List.range' 325 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_14 : (List.range' 350 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_15 : (List.range' 375 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_16 : (List.range' 400 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_17 : (List.range' 425 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_18 : (List.range' 450 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_19 : (List.range' 475 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_20 : (List.range' 500 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_21 : (List.range' 525 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_22 : (List.range' 550 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_23 : (List.range' 575 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_24 : (List.range' 600 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_25 : (List.range' 625 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_26 : (List.range' 650 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_27 : (List.range' 675 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_28 : (List.range' 700 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_29 : (List.range' 725 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_30 : (List.range' 750 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_31 : (List.range' 775 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_32 : (List.range' 800 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_33 : (List.range' 825 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_34 : (List.range' 850 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_35 : (List.range' 875 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_36 : (List.range' 900 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_37 : (List.range' 925 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_38 : (List.range' 950 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_39 : (List.range' 975 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_40 : (List.range' 1000 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_41 : (List.range' 1025 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_42 : (List.range' 1050 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_43 : (List.range' 1075 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_44 : (List.range' 1100 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_45 : (List.range' 1125 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_46 : (List.range' 1150 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_47 : (List.range' 1175 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_48 : (List.range' 1200 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_49 : (List.range' 1225 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_50 : (List.range' 1250 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_51 : (List.range' 1275 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_52 : (List.range' 1300 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_53 : (List.range' 1325 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_54 : (List.range' 1350 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_55 : (List.range' 1375 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_56 : (List.range' 1400 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_57 : (List.range' 1425 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_58 : (List.range' 1450 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_59 : (List.range' 1475 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_60 : (List.range' 1500 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_61 : (List.range' 1525 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_62 : (List.range' 1550 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_63 : (List.range' 1575 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_64 : (List.range' 1600 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_65 : (List.range' 1625 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_66 : (List.range' 1650 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_67 : (List.range' 1675 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_68 : (List.range' 1700 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_69 : (List.range' 1725 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_70 : (List.range' 1750 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_71 : (List.range' 1775 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_72 : (List.range' 1800 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_73 : (List.range' 1825 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_74 : (List.range' 1850 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_75 : (List.range' 1875 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_76 : (List.range' 1900 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_77 : (List.range' 1925 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_78 : (List.range' 1950 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_79 : (List.range' 1975 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_80 : (List.range' 2000 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_81 : (List.range' 2025 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_82 : (List.range' 2050 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_83 : (List.range' 2075 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_84 : (List.range' 2100 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_85 : (List.range' 2125 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_86 : (List.range' 2150 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_87 : (List.range' 2175 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_88 : (List.range' 2200 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_89 : (List.range' 2225 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_90 : (List.range' 2250 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_91 : (List.range' 2275 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_92 : (List.range' 2300 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_93 : (List.range' 2325 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_94 : (List.range' 2350 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_95 : (List.range' 2375 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_96 : (List.range' 2400 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_97 : (List.range' 2425 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_98 : (List.range' 2450 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_99 : (List.range' 2475 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_100 : (List.range' 2500 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_101 : (List.range' 2525 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_102 : (List.range' 2550 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_103 : (List.range' 2575 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_104 : (List.range' 2600 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_105 : (List.range' 2625 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_106 : (List.range' 2650 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_107 : (List.range' 2675 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_108 : (List.range' 2700 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_109 : (List.range' 2725 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_110 : (List.range' 2750 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_111 : (List.range' 2775 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_112 : (List.range' 2800 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_113 : (List.range' 2825 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_114 : (List.range' 2850 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_115 : (List.range' 2875 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_116 : (List.range' 2900 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_117 : (List.range' 2925 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_118 : (List.range' 2950 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_119 : (List.range' 2975 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_120 : (List.range' 3000 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_121 : (List.range' 3025 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_122 : (List.range' 3050 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_123 : (List.range' 3075 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_124 : (List.range' 3100 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_125 : (List.range' 3125 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_126 : (List.range' 3150 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_127 : (List.range' 3175 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_128 : (List.range' 3200 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_129 : (List.range' 3225 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_130 : (List.range' 3250 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_131 : (List.range' 3275 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_132 : (List.range' 3300 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_133 : (List.range' 3325 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_134 : (List.range' 3350 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_135 : (List.range' 3375 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_136 : (List.range' 3400 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_137 : (List.range' 3425 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_138 : (List.range' 3450 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cnC353_139 : (List.range' 3475 25).all (fun m => spec353.contains m || decide (0 ≤ cF353 m)) = true := by
  decide +kernel
theorem cn3530 : ∀ m < 3500, m ∈ spec353 ∨ 0 ≤ cF353 m := by
  intro m hm
  have h1 : m / 25 * 25 ≤ m := by omega
  have h2 : m < m / 25 * 25 + 25 := by omega
  have hi : m / 25 < 140 := by omega
  generalize m / 25 = i at h1 h2 hi
  interval_cases i
  · exact of_chunk spec353 cF353 0 25 m cnC353_0 (by omega) (by omega)
  · exact of_chunk spec353 cF353 25 25 m cnC353_1 (by omega) (by omega)
  · exact of_chunk spec353 cF353 50 25 m cnC353_2 (by omega) (by omega)
  · exact of_chunk spec353 cF353 75 25 m cnC353_3 (by omega) (by omega)
  · exact of_chunk spec353 cF353 100 25 m cnC353_4 (by omega) (by omega)
  · exact of_chunk spec353 cF353 125 25 m cnC353_5 (by omega) (by omega)
  · exact of_chunk spec353 cF353 150 25 m cnC353_6 (by omega) (by omega)
  · exact of_chunk spec353 cF353 175 25 m cnC353_7 (by omega) (by omega)
  · exact of_chunk spec353 cF353 200 25 m cnC353_8 (by omega) (by omega)
  · exact of_chunk spec353 cF353 225 25 m cnC353_9 (by omega) (by omega)
  · exact of_chunk spec353 cF353 250 25 m cnC353_10 (by omega) (by omega)
  · exact of_chunk spec353 cF353 275 25 m cnC353_11 (by omega) (by omega)
  · exact of_chunk spec353 cF353 300 25 m cnC353_12 (by omega) (by omega)
  · exact of_chunk spec353 cF353 325 25 m cnC353_13 (by omega) (by omega)
  · exact of_chunk spec353 cF353 350 25 m cnC353_14 (by omega) (by omega)
  · exact of_chunk spec353 cF353 375 25 m cnC353_15 (by omega) (by omega)
  · exact of_chunk spec353 cF353 400 25 m cnC353_16 (by omega) (by omega)
  · exact of_chunk spec353 cF353 425 25 m cnC353_17 (by omega) (by omega)
  · exact of_chunk spec353 cF353 450 25 m cnC353_18 (by omega) (by omega)
  · exact of_chunk spec353 cF353 475 25 m cnC353_19 (by omega) (by omega)
  · exact of_chunk spec353 cF353 500 25 m cnC353_20 (by omega) (by omega)
  · exact of_chunk spec353 cF353 525 25 m cnC353_21 (by omega) (by omega)
  · exact of_chunk spec353 cF353 550 25 m cnC353_22 (by omega) (by omega)
  · exact of_chunk spec353 cF353 575 25 m cnC353_23 (by omega) (by omega)
  · exact of_chunk spec353 cF353 600 25 m cnC353_24 (by omega) (by omega)
  · exact of_chunk spec353 cF353 625 25 m cnC353_25 (by omega) (by omega)
  · exact of_chunk spec353 cF353 650 25 m cnC353_26 (by omega) (by omega)
  · exact of_chunk spec353 cF353 675 25 m cnC353_27 (by omega) (by omega)
  · exact of_chunk spec353 cF353 700 25 m cnC353_28 (by omega) (by omega)
  · exact of_chunk spec353 cF353 725 25 m cnC353_29 (by omega) (by omega)
  · exact of_chunk spec353 cF353 750 25 m cnC353_30 (by omega) (by omega)
  · exact of_chunk spec353 cF353 775 25 m cnC353_31 (by omega) (by omega)
  · exact of_chunk spec353 cF353 800 25 m cnC353_32 (by omega) (by omega)
  · exact of_chunk spec353 cF353 825 25 m cnC353_33 (by omega) (by omega)
  · exact of_chunk spec353 cF353 850 25 m cnC353_34 (by omega) (by omega)
  · exact of_chunk spec353 cF353 875 25 m cnC353_35 (by omega) (by omega)
  · exact of_chunk spec353 cF353 900 25 m cnC353_36 (by omega) (by omega)
  · exact of_chunk spec353 cF353 925 25 m cnC353_37 (by omega) (by omega)
  · exact of_chunk spec353 cF353 950 25 m cnC353_38 (by omega) (by omega)
  · exact of_chunk spec353 cF353 975 25 m cnC353_39 (by omega) (by omega)
  · exact of_chunk spec353 cF353 1000 25 m cnC353_40 (by omega) (by omega)
  · exact of_chunk spec353 cF353 1025 25 m cnC353_41 (by omega) (by omega)
  · exact of_chunk spec353 cF353 1050 25 m cnC353_42 (by omega) (by omega)
  · exact of_chunk spec353 cF353 1075 25 m cnC353_43 (by omega) (by omega)
  · exact of_chunk spec353 cF353 1100 25 m cnC353_44 (by omega) (by omega)
  · exact of_chunk spec353 cF353 1125 25 m cnC353_45 (by omega) (by omega)
  · exact of_chunk spec353 cF353 1150 25 m cnC353_46 (by omega) (by omega)
  · exact of_chunk spec353 cF353 1175 25 m cnC353_47 (by omega) (by omega)
  · exact of_chunk spec353 cF353 1200 25 m cnC353_48 (by omega) (by omega)
  · exact of_chunk spec353 cF353 1225 25 m cnC353_49 (by omega) (by omega)
  · exact of_chunk spec353 cF353 1250 25 m cnC353_50 (by omega) (by omega)
  · exact of_chunk spec353 cF353 1275 25 m cnC353_51 (by omega) (by omega)
  · exact of_chunk spec353 cF353 1300 25 m cnC353_52 (by omega) (by omega)
  · exact of_chunk spec353 cF353 1325 25 m cnC353_53 (by omega) (by omega)
  · exact of_chunk spec353 cF353 1350 25 m cnC353_54 (by omega) (by omega)
  · exact of_chunk spec353 cF353 1375 25 m cnC353_55 (by omega) (by omega)
  · exact of_chunk spec353 cF353 1400 25 m cnC353_56 (by omega) (by omega)
  · exact of_chunk spec353 cF353 1425 25 m cnC353_57 (by omega) (by omega)
  · exact of_chunk spec353 cF353 1450 25 m cnC353_58 (by omega) (by omega)
  · exact of_chunk spec353 cF353 1475 25 m cnC353_59 (by omega) (by omega)
  · exact of_chunk spec353 cF353 1500 25 m cnC353_60 (by omega) (by omega)
  · exact of_chunk spec353 cF353 1525 25 m cnC353_61 (by omega) (by omega)
  · exact of_chunk spec353 cF353 1550 25 m cnC353_62 (by omega) (by omega)
  · exact of_chunk spec353 cF353 1575 25 m cnC353_63 (by omega) (by omega)
  · exact of_chunk spec353 cF353 1600 25 m cnC353_64 (by omega) (by omega)
  · exact of_chunk spec353 cF353 1625 25 m cnC353_65 (by omega) (by omega)
  · exact of_chunk spec353 cF353 1650 25 m cnC353_66 (by omega) (by omega)
  · exact of_chunk spec353 cF353 1675 25 m cnC353_67 (by omega) (by omega)
  · exact of_chunk spec353 cF353 1700 25 m cnC353_68 (by omega) (by omega)
  · exact of_chunk spec353 cF353 1725 25 m cnC353_69 (by omega) (by omega)
  · exact of_chunk spec353 cF353 1750 25 m cnC353_70 (by omega) (by omega)
  · exact of_chunk spec353 cF353 1775 25 m cnC353_71 (by omega) (by omega)
  · exact of_chunk spec353 cF353 1800 25 m cnC353_72 (by omega) (by omega)
  · exact of_chunk spec353 cF353 1825 25 m cnC353_73 (by omega) (by omega)
  · exact of_chunk spec353 cF353 1850 25 m cnC353_74 (by omega) (by omega)
  · exact of_chunk spec353 cF353 1875 25 m cnC353_75 (by omega) (by omega)
  · exact of_chunk spec353 cF353 1900 25 m cnC353_76 (by omega) (by omega)
  · exact of_chunk spec353 cF353 1925 25 m cnC353_77 (by omega) (by omega)
  · exact of_chunk spec353 cF353 1950 25 m cnC353_78 (by omega) (by omega)
  · exact of_chunk spec353 cF353 1975 25 m cnC353_79 (by omega) (by omega)
  · exact of_chunk spec353 cF353 2000 25 m cnC353_80 (by omega) (by omega)
  · exact of_chunk spec353 cF353 2025 25 m cnC353_81 (by omega) (by omega)
  · exact of_chunk spec353 cF353 2050 25 m cnC353_82 (by omega) (by omega)
  · exact of_chunk spec353 cF353 2075 25 m cnC353_83 (by omega) (by omega)
  · exact of_chunk spec353 cF353 2100 25 m cnC353_84 (by omega) (by omega)
  · exact of_chunk spec353 cF353 2125 25 m cnC353_85 (by omega) (by omega)
  · exact of_chunk spec353 cF353 2150 25 m cnC353_86 (by omega) (by omega)
  · exact of_chunk spec353 cF353 2175 25 m cnC353_87 (by omega) (by omega)
  · exact of_chunk spec353 cF353 2200 25 m cnC353_88 (by omega) (by omega)
  · exact of_chunk spec353 cF353 2225 25 m cnC353_89 (by omega) (by omega)
  · exact of_chunk spec353 cF353 2250 25 m cnC353_90 (by omega) (by omega)
  · exact of_chunk spec353 cF353 2275 25 m cnC353_91 (by omega) (by omega)
  · exact of_chunk spec353 cF353 2300 25 m cnC353_92 (by omega) (by omega)
  · exact of_chunk spec353 cF353 2325 25 m cnC353_93 (by omega) (by omega)
  · exact of_chunk spec353 cF353 2350 25 m cnC353_94 (by omega) (by omega)
  · exact of_chunk spec353 cF353 2375 25 m cnC353_95 (by omega) (by omega)
  · exact of_chunk spec353 cF353 2400 25 m cnC353_96 (by omega) (by omega)
  · exact of_chunk spec353 cF353 2425 25 m cnC353_97 (by omega) (by omega)
  · exact of_chunk spec353 cF353 2450 25 m cnC353_98 (by omega) (by omega)
  · exact of_chunk spec353 cF353 2475 25 m cnC353_99 (by omega) (by omega)
  · exact of_chunk spec353 cF353 2500 25 m cnC353_100 (by omega) (by omega)
  · exact of_chunk spec353 cF353 2525 25 m cnC353_101 (by omega) (by omega)
  · exact of_chunk spec353 cF353 2550 25 m cnC353_102 (by omega) (by omega)
  · exact of_chunk spec353 cF353 2575 25 m cnC353_103 (by omega) (by omega)
  · exact of_chunk spec353 cF353 2600 25 m cnC353_104 (by omega) (by omega)
  · exact of_chunk spec353 cF353 2625 25 m cnC353_105 (by omega) (by omega)
  · exact of_chunk spec353 cF353 2650 25 m cnC353_106 (by omega) (by omega)
  · exact of_chunk spec353 cF353 2675 25 m cnC353_107 (by omega) (by omega)
  · exact of_chunk spec353 cF353 2700 25 m cnC353_108 (by omega) (by omega)
  · exact of_chunk spec353 cF353 2725 25 m cnC353_109 (by omega) (by omega)
  · exact of_chunk spec353 cF353 2750 25 m cnC353_110 (by omega) (by omega)
  · exact of_chunk spec353 cF353 2775 25 m cnC353_111 (by omega) (by omega)
  · exact of_chunk spec353 cF353 2800 25 m cnC353_112 (by omega) (by omega)
  · exact of_chunk spec353 cF353 2825 25 m cnC353_113 (by omega) (by omega)
  · exact of_chunk spec353 cF353 2850 25 m cnC353_114 (by omega) (by omega)
  · exact of_chunk spec353 cF353 2875 25 m cnC353_115 (by omega) (by omega)
  · exact of_chunk spec353 cF353 2900 25 m cnC353_116 (by omega) (by omega)
  · exact of_chunk spec353 cF353 2925 25 m cnC353_117 (by omega) (by omega)
  · exact of_chunk spec353 cF353 2950 25 m cnC353_118 (by omega) (by omega)
  · exact of_chunk spec353 cF353 2975 25 m cnC353_119 (by omega) (by omega)
  · exact of_chunk spec353 cF353 3000 25 m cnC353_120 (by omega) (by omega)
  · exact of_chunk spec353 cF353 3025 25 m cnC353_121 (by omega) (by omega)
  · exact of_chunk spec353 cF353 3050 25 m cnC353_122 (by omega) (by omega)
  · exact of_chunk spec353 cF353 3075 25 m cnC353_123 (by omega) (by omega)
  · exact of_chunk spec353 cF353 3100 25 m cnC353_124 (by omega) (by omega)
  · exact of_chunk spec353 cF353 3125 25 m cnC353_125 (by omega) (by omega)
  · exact of_chunk spec353 cF353 3150 25 m cnC353_126 (by omega) (by omega)
  · exact of_chunk spec353 cF353 3175 25 m cnC353_127 (by omega) (by omega)
  · exact of_chunk spec353 cF353 3200 25 m cnC353_128 (by omega) (by omega)
  · exact of_chunk spec353 cF353 3225 25 m cnC353_129 (by omega) (by omega)
  · exact of_chunk spec353 cF353 3250 25 m cnC353_130 (by omega) (by omega)
  · exact of_chunk spec353 cF353 3275 25 m cnC353_131 (by omega) (by omega)
  · exact of_chunk spec353 cF353 3300 25 m cnC353_132 (by omega) (by omega)
  · exact of_chunk spec353 cF353 3325 25 m cnC353_133 (by omega) (by omega)
  · exact of_chunk spec353 cF353 3350 25 m cnC353_134 (by omega) (by omega)
  · exact of_chunk spec353 cF353 3375 25 m cnC353_135 (by omega) (by omega)
  · exact of_chunk spec353 cF353 3400 25 m cnC353_136 (by omega) (by omega)
  · exact of_chunk spec353 cF353 3425 25 m cnC353_137 (by omega) (by omega)
  · exact of_chunk spec353 cF353 3450 25 m cnC353_138 (by omega) (by omega)
  · exact of_chunk spec353 cF353 3475 25 m cnC353_139 (by omega) (by omega)
theorem cn353 : ∀ m < 3500, m ≠ 9 → m ≠ 13 → m ≠ 25 → m ≠ 29 → m ≠ 45 → m ≠ 49 → m ≠ 53 → m ≠ 61 → m ≠ 65 → m ≠ 73 → m ≠ 89 → m ≠ 113 → m ≠ 121 → m ≠ 125 → m ≠ 145 → m ≠ 149 → m ≠ 153 → m ≠ 181 → m ≠ 197 → m ≠ 221 → m ≠ 229 → m ≠ 245 → m ≠ 257 → m ≠ 265 → m ≠ 269 → m ≠ 277 → m ≠ 289 → m ≠ 293 → m ≠ 305 → m ≠ 313 → m ≠ 333 → m ≠ 349 → m ≠ 361 → m ≠ 365 → m ≠ 369 → m ≠ 373 → m ≠ 389 → m ≠ 401 → m ≠ 425 → m ≠ 433 → m ≠ 445 → m ≠ 457 → m ≠ 461 → m ≠ 481 → m ≠ 493 → m ≠ 509 → m ≠ 521 → m ≠ 529 → m ≠ 533 → m ≠ 541 → m ≠ 557 → m ≠ 565 → m ≠ 569 → m ≠ 577 → m ≠ 593 → m ≠ 601 → m ≠ 605 → m ≠ 613 → m ≠ 625 → m ≠ 677 → m ≠ 709 → m ≠ 729 → m ≠ 733 → m ≠ 745 → m ≠ 765 → m ≠ 769 → m ≠ 809 → m ≠ 829 → m ≠ 833 → m ≠ 853 → m ≠ 857 → m ≠ 873 → m ≠ 877 → m ≠ 881 → m ≠ 901 → m ≠ 905 → m ≠ 909 → m ≠ 925 → m ≠ 929 → m ≠ 937 → m ≠ 953 → m ≠ 961 → m ≠ 977 → m ≠ 981 → m ≠ 985 → m ≠ 997 → m ≠ 1009 → m ≠ 1025 → m ≠ 1037 → m ≠ 1049 → m ≠ 1053 → m ≠ 1073 → m ≠ 1093 → m ≠ 1105 → m ≠ 1109 → m ≠ 1117 → m ≠ 1129 → m ≠ 1145 → m ≠ 1181 → m ≠ 1189 → m ≠ 1193 → m ≠ 1201 → m ≠ 1213 → m ≠ 1229 → m ≠ 1233 → m ≠ 1241 → m ≠ 1261 → m ≠ 1285 → m ≠ 1297 → m ≠ 1301 → m ≠ 1313 → m ≠ 1345 → m ≠ 1369 → m ≠ 1373 → m ≠ 1381 → m ≠ 1385 → m ≠ 1409 → m ≠ 1413 → m ≠ 1417 → m ≠ 1445 → m ≠ 1465 → m ≠ 1489 → m ≠ 1513 → m ≠ 1521 → m ≠ 1549 → m ≠ 1557 → m ≠ 1565 → m ≠ 1597 → m ≠ 1609 → m ≠ 1613 → m ≠ 1665 → m ≠ 1669 → m ≠ 1693 → m ≠ 1709 → m ≠ 1721 → m ≠ 1733 → m ≠ 1737 → m ≠ 1745 → m ≠ 1781 → m ≠ 1801 → m ≠ 1805 → m ≠ 1813 → m ≠ 1845 → m ≠ 1849 → m ≠ 1861 → m ≠ 1865 → m ≠ 1873 → m ≠ 1889 → m ≠ 1921 → m ≠ 1933 → m ≠ 1945 → m ≠ 1961 → m ≠ 1973 → m ≠ 1997 → m ≠ 2005 → m ≠ 2009 → m ≠ 2017 → m ≠ 2025 → m ≠ 2041 → m ≠ 2053 → m ≠ 2057 → m ≠ 2069 → m ≠ 2081 → m ≠ 2097 → m ≠ 2113 → m ≠ 2125 → m ≠ 2129 → m ≠ 2141 → m ≠ 2161 → m ≠ 2165 → m ≠ 2169 → m ≠ 2173 → m ≠ 2197 → m ≠ 2209 → m ≠ 2213 → m ≠ 2237 → m ≠ 2249 → m ≠ 2257 → m ≠ 2273 → m ≠ 2281 → m ≠ 2285 → m ≠ 2293 → m ≠ 2305 → m ≠ 2333 → m ≠ 2349 → m ≠ 2381 → m ≠ 2389 → m ≠ 2405 → m ≠ 2417 → m ≠ 2425 → m ≠ 2437 → m ≠ 2465 → m ≠ 2477 → m ≠ 2501 → m ≠ 2509 → m ≠ 2521 → m ≠ 2525 → m ≠ 2529 → m ≠ 2533 → m ≠ 2545 → m ≠ 2557 → m ≠ 2605 → m ≠ 2617 → m ≠ 2621 → m ≠ 2633 → m ≠ 2645 → m ≠ 2665 → m ≠ 2677 → m ≠ 2701 → m ≠ 2705 → m ≠ 2713 → m ≠ 2725 → m ≠ 2729 → m ≠ 2741 → m ≠ 2749 → m ≠ 2785 → m ≠ 2789 → m ≠ 2797 → m ≠ 2813 → m ≠ 2833 → m ≠ 2845 → m ≠ 2853 → m ≠ 2861 → m ≠ 2885 → m ≠ 2897 → m ≠ 2917 → m ≠ 2925 → m ≠ 2929 → m ≠ 2953 → m ≠ 2965 → m ≠ 2969 → m ≠ 2993 → m ≠ 3001 → m ≠ 3005 → m ≠ 3029 → m ≠ 3033 → m ≠ 3041 → m ≠ 3065 → m ≠ 3077 → m ≠ 3089 → m ≠ 3133 → m ≠ 3137 → m ≠ 3161 → m ≠ 3169 → m ≠ 3181 → m ≠ 3217 → m ≠ 3229 → m ≠ 3253 → m ≠ 3293 → m ≠ 3349 → m ≠ 3361 → m ≠ 3385 → m ≠ 3393 → m ≠ 3413 → m ≠ 3425 → m ≠ 3433 → m ≠ 3449 → m ≠ 3457 → m ≠ 3461 → m ≠ 3469 → m ≠ 3481 → 0 ≤ cF353 m := by
  intro m hm h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35 h36 h37 h38 h39 h40 h41 h42 h43 h44 h45 h46 h47 h48 h49 h50 h51 h52 h53 h54 h55 h56 h57 h58 h59 h60 h61 h62 h63 h64 h65 h66 h67 h68 h69 h70 h71 h72 h73 h74 h75 h76 h77 h78 h79 h80 h81 h82 h83 h84 h85 h86 h87 h88 h89 h90 h91 h92 h93 h94 h95 h96 h97 h98 h99 h100 h101 h102 h103 h104 h105 h106 h107 h108 h109 h110 h111 h112 h113 h114 h115 h116 h117 h118 h119 h120 h121 h122 h123 h124 h125 h126 h127 h128 h129 h130 h131 h132 h133 h134 h135 h136 h137 h138 h139 h140 h141 h142 h143 h144 h145 h146 h147 h148 h149 h150 h151 h152 h153 h154 h155 h156 h157 h158 h159 h160 h161 h162 h163 h164 h165 h166 h167 h168 h169 h170 h171 h172 h173 h174 h175 h176 h177 h178 h179 h180 h181 h182 h183 h184 h185 h186 h187 h188 h189 h190 h191 h192 h193 h194 h195 h196 h197 h198 h199 h200 h201 h202 h203 h204 h205 h206 h207 h208 h209 h210 h211 h212 h213 h214 h215 h216 h217 h218 h219 h220 h221 h222 h223 h224 h225 h226 h227 h228 h229 h230 h231 h232 h233 h234 h235 h236 h237 h238 h239 h240 h241 h242 h243 h244 h245 h246 h247 h248 h249 h250 h251 h252 h253 h254 h255 h256 h257 h258 h259 h260
  rcases cn3530 m hm with h | h
  · simp only [spec353, List.mem_cons, List.not_mem_nil, or_false] at h
    omega
  · exact h
def Lq353 (k : ℕ) : ℚ := if k = 0 then (7745 : ℚ) else if k = 8 then (-1704305481 / 1000000 : ℚ) else if k = 12 then (-1006221819 / 500000 : ℚ) else if k = 24 then (-115661441 / 1000000 : ℚ) else if k = 28 then (-90189293 / 100000 : ℚ) else if k = 44 then (-121002867 / 500000 : ℚ) else if k = 48 then (-48720693 / 200000 : ℚ) else if k = 52 then (-213049991 / 500000 : ℚ) else if k = 60 then (-23676667 / 100000 : ℚ) else if k = 64 then (-3855174 / 15625 : ℚ) else if k = 72 then (-4784829 / 50000 : ℚ) else if k = 88 then (-326548 / 3125 : ℚ) else if k = 112 then (-5577243 / 62500 : ℚ) else if k = 120 then (-30499997 / 500000 : ℚ) else if k = 124 then (-15575121 / 250000 : ℚ) else if k = 144 then (-3725083 / 50000 : ℚ) else if k = 148 then (-6053117 / 125000 : ℚ) else if k = 152 then (-4827609 / 250000 : ℚ) else if k = 180 then (-18375111 / 500000 : ℚ) else if k = 196 then (-203151 / 62500 : ℚ) else if k = 220 then (-1790733 / 125000 : ℚ) else if k = 228 then (-203517 / 6250 : ℚ) else if k = 244 then (-1585731 / 125000 : ℚ) else if k = 256 then (-398767 / 250000 : ℚ) else if k = 264 then (-514437 / 25000 : ℚ) else if k = 268 then (-9179651 / 500000 : ℚ) else if k = 276 then (-5877531 / 500000 : ℚ) else if k = 288 then (-3791281 / 500000 : ℚ) else if k = 292 then (-95591 / 5000 : ℚ) else if k = 304 then (-505283 / 50000 : ℚ) else if k = 312 then (-1226199 / 100000 : ℚ) else if k = 332 then (-239937 / 100000 : ℚ) else if k = 348 then (-176451 / 50000 : ℚ) else if k = 360 then (-6127519 / 1000000 : ℚ) else if k = 364 then (-939501 / 250000 : ℚ) else if k = 368 then (-912597 / 100000 : ℚ) else if k = 372 then (-2069053 / 500000 : ℚ) else if k = 388 then (-4398257 / 500000 : ℚ) else if k = 400 then (-28999 / 62500 : ℚ) else if k = 424 then (-94087 / 250000 : ℚ) else if k = 432 then (-1495303 / 250000 : ℚ) else if k = 444 then (-31871 / 10000 : ℚ) else if k = 456 then (-607761 / 100000 : ℚ) else if k = 460 then (-13319 / 2500 : ℚ) else if k = 480 then (-180219 / 125000 : ℚ) else if k = 492 then (-109831 / 50000 : ℚ) else if k = 508 then (-24437 / 25000 : ℚ) else if k = 520 then (-123431 / 62500 : ℚ) else if k = 528 then (-19527 / 10000 : ℚ) else if k = 532 then (-24777 / 5000 : ℚ) else if k = 540 then (-1642263 / 500000 : ℚ) else if k = 556 then (-667603 / 250000 : ℚ) else if k = 564 then (-466823 / 250000 : ℚ) else if k = 568 then (-844779 / 500000 : ℚ) else if k = 576 then (-15433 / 125000 : ℚ) else if k = 592 then (-641953 / 250000 : ℚ) else if k = 600 then (-26567 / 50000 : ℚ) else if k = 604 then (-570361 / 500000 : ℚ) else if k = 612 then (-4199 / 2500 : ℚ) else if k = 624 then (-873829 / 1000000 : ℚ) else if k = 676 then (-34231 / 500000 : ℚ) else if k = 708 then (-86553 / 100000 : ℚ) else if k = 728 then (-28107 / 40000 : ℚ) else if k = 732 then (-344277 / 250000 : ℚ) else if k = 744 then (-42021 / 62500 : ℚ) else if k = 764 then (-16323 / 62500 : ℚ) else if k = 768 then (-21347 / 20000 : ℚ) else if k = 808 then (-3537 / 20000 : ℚ) else if k = 828 then (-436077 / 500000 : ℚ) else if k = 832 then (-22211 / 100000 : ℚ) else if k = 852 then (-334121 / 500000 : ℚ) else if k = 856 then (-414033 / 500000 : ℚ) else if k = 872 then (-359883 / 500000 : ℚ) else if k = 876 then (-23751 / 31250 : ℚ) else if k = 880 then (-2577 / 4000 : ℚ) else if k = 900 then (-41489 / 125000 : ℚ) else if k = 904 then (-104949 / 250000 : ℚ) else if k = 908 then (-34413 / 500000 : ℚ) else if k = 924 then (-10751 / 500000 : ℚ) else if k = 928 then (-12167 / 25000 : ℚ) else if k = 936 then (-194731 / 500000 : ℚ) else if k = 952 then (-15639 / 62500 : ℚ) else if k = 960 then (-28923 / 100000 : ℚ) else if k = 976 then (-10881 / 20000 : ℚ) else if k = 980 then (-77787 / 500000 : ℚ) else if k = 984 then (-4257 / 125000 : ℚ) else if k = 996 then (-12617 / 25000 : ℚ) else if k = 1008 then (-11679 / 50000 : ℚ) else if k = 1024 then (-1469 / 20000 : ℚ) else if k = 1036 then (-1407 / 10000 : ℚ) else if k = 1048 then (-6741 / 100000 : ℚ) else if k = 1052 then (-89721 / 250000 : ℚ) else if k = 1072 then (-6199 / 50000 : ℚ) else if k = 1092 then (-191037 / 500000 : ℚ) else if k = 1104 then (-16677 / 125000 : ℚ) else if k = 1108 then (-2743 / 10000 : ℚ) else if k = 1116 then (-56091 / 250000 : ℚ) else if k = 1128 then (-69309 / 250000 : ℚ) else if k = 1144 then (-7311 / 25000 : ℚ) else if k = 1180 then (-4347 / 100000 : ℚ) else if k = 1188 then (-53 / 125 : ℚ) else if k = 1192 then (-13611 / 125000 : ℚ) else if k = 1200 then (-817 / 4000 : ℚ) else if k = 1212 then (-53163 / 250000 : ℚ) else if k = 1228 then (-3283 / 12500 : ℚ) else if k = 1232 then (-30591 / 125000 : ℚ) else if k = 1240 then (-543 / 12500 : ℚ) else if k = 1260 then (-92151 / 250000 : ℚ) else if k = 1284 then (-199 / 15625 : ℚ) else if k = 1296 then (-3077 / 500000 : ℚ) else if k = 1300 then (-1521 / 10000 : ℚ) else if k = 1312 then (-8823 / 250000 : ℚ) else if k = 1344 then (-8749 / 62500 : ℚ) else if k = 1368 then (-83259 / 1000000 : ℚ) else if k = 1372 then (-2886 / 15625 : ℚ) else if k = 1380 then (-7329 / 100000 : ℚ) else if k = 1384 then (-21753 / 250000 : ℚ) else if k = 1408 then (-227 / 2000 : ℚ) else if k = 1412 then (-37059 / 250000 : ℚ) else if k = 1416 then (-20007 / 250000 : ℚ) else if k = 1444 then (-26897 / 500000 : ℚ) else if k = 1464 then (-2091 / 15625 : ℚ) else if k = 1488 then (-30591 / 250000 : ℚ) else if k = 1512 then (-1749 / 50000 : ℚ) else if k = 1520 then (-29601 / 250000 : ℚ) else if k = 1548 then (-2247 / 20000 : ℚ) else if k = 1556 then (-2457 / 20000 : ℚ) else if k = 1564 then (-10049 / 125000 : ℚ) else if k = 1596 then (-7539 / 125000 : ℚ) else if k = 1608 then (-2097 / 250000 : ℚ) else if k = 1612 then (-3601 / 100000 : ℚ) else if k = 1664 then (-1851 / 125000 : ℚ) else if k = 1668 then (-459 / 12500 : ℚ) else if k = 1692 then (-21497 / 250000 : ℚ) else if k = 1708 then (-7861 / 100000 : ℚ) else if k = 1720 then (-2409 / 100000 : ℚ) else if k = 1732 then (-4539 / 125000 : ℚ) else if k = 1736 then (-22239 / 500000 : ℚ) else if k = 1744 then (-1041 / 50000 : ℚ) else if k = 1780 then (-31911 / 250000 : ℚ) else if k = 1800 then (-6503 / 100000 : ℚ) else if k = 1804 then (-8759 / 250000 : ℚ) else if k = 1812 then (-6349 / 500000 : ℚ) else if k = 1844 then (-639 / 12500 : ℚ) else if k = 1848 then (-7267 / 200000 : ℚ) else if k = 1860 then (-12803 / 250000 : ℚ) else if k = 1864 then (-5733 / 250000 : ℚ) else if k = 1872 then (-13299 / 250000 : ℚ) else if k = 1888 then (-527 / 20000 : ℚ) else if k = 1920 then (-1253 / 62500 : ℚ) else if k = 1932 then (-1131 / 62500 : ℚ) else if k = 1944 then (-2873 / 62500 : ℚ) else if k = 1960 then (-91 / 5000 : ℚ) else if k = 1972 then (-1817 / 62500 : ℚ) else if k = 1996 then (-17313 / 500000 : ℚ) else if k = 2004 then (-293 / 125000 : ℚ) else if k = 2008 then (-4067 / 100000 : ℚ) else if k = 2016 then (-513 / 50000 : ℚ) else if k = 2024 then (-5031 / 1000000 : ℚ) else if k = 2040 then (-17787 / 250000 : ℚ) else if k = 2052 then (-2227 / 125000 : ℚ) else if k = 2056 then (-143 / 12500 : ℚ) else if k = 2068 then (-253 / 10000 : ℚ) else if k = 2080 then (-5043 / 125000 : ℚ) else if k = 2096 then (-741 / 20000 : ℚ) else if k = 2112 then (-7557 / 250000 : ℚ) else if k = 2124 then (-669 / 62500 : ℚ) else if k = 2128 then (-5083 / 250000 : ℚ) else if k = 2140 then (-43 / 10000 : ℚ) else if k = 2160 then (-309 / 25000 : ℚ) else if k = 2164 then (-867 / 31250 : ℚ) else if k = 2168 then (-729 / 20000 : ℚ) else if k = 2172 then (-2807 / 50000 : ℚ) else if k = 2196 then (-1143 / 50000 : ℚ) else if k = 2208 then (-4371 / 250000 : ℚ) else if k = 2212 then (-1081 / 31250 : ℚ) else if k = 2236 then (-77 / 10000 : ℚ) else if k = 2248 then (-13299 / 250000 : ℚ) else if k = 2256 then (-21 / 3125 : ℚ) else if k = 2272 then (-611 / 20000 : ℚ) else if k = 2280 then (-2871 / 100000 : ℚ) else if k = 2284 then (-6657 / 250000 : ℚ) else if k = 2292 then (-897 / 62500 : ℚ) else if k = 2304 then (-361 / 15625 : ℚ) else if k = 2332 then (-12341 / 500000 : ℚ) else if k = 2348 then (-1251 / 50000 : ℚ) else if k = 2380 then (-1827 / 100000 : ℚ) else if k = 2388 then (-257 / 20000 : ℚ) else if k = 2404 then (-747 / 125000 : ℚ) else if k = 2416 then (-11907 / 500000 : ℚ) else if k = 2424 then (-2151 / 500000 : ℚ) else if k = 2436 then (-5733 / 250000 : ℚ) else if k = 2464 then (-221 / 25000 : ℚ) else if k = 2476 then (-513 / 62500 : ℚ) else if k = 2500 then (-207 / 10000 : ℚ) else if k = 2508 then (-4263 / 250000 : ℚ) else if k = 2520 then (-1393 / 100000 : ℚ) else if k = 2524 then (-197 / 500000 : ℚ) else if k = 2528 then (-147 / 25000 : ℚ) else if k = 2532 then (-679 / 125000 : ℚ) else if k = 2544 then (-19 / 5000 : ℚ) else if k = 2556 then (-1953 / 250000 : ℚ) else if k = 2604 then (-187 / 25000 : ℚ) else if k = 2616 then (-8517 / 500000 : ℚ) else if k = 2620 then (-363 / 100000 : ℚ) else if k = 2632 then (-3483 / 250000 : ℚ) else if k = 2644 then (-1817 / 250000 : ℚ) else if k = 2664 then (-459 / 25000 : ℚ) else if k = 2676 then (-117 / 10000 : ℚ) else if k = 2700 then (-429 / 250000 : ℚ) else if k = 2704 then (-1491 / 125000 : ℚ) else if k = 2712 then (-21 / 25000 : ℚ) else if k = 2724 then (-411 / 500000 : ℚ) else if k = 2728 then (-17 / 12500 : ℚ) else if k = 2740 then (-67 / 10000 : ℚ) else if k = 2748 then (-1419 / 125000 : ℚ) else if k = 2784 then (-589 / 62500 : ℚ) else if k = 2788 then (-2091 / 500000 : ℚ) else if k = 2796 then (-6171 / 500000 : ℚ) else if k = 2812 then (-531 / 25000 : ℚ) else if k = 2832 then (-1311 / 250000 : ℚ) else if k = 2844 then (-91 / 15625 : ℚ) else if k = 2852 then (-363 / 50000 : ℚ) else if k = 2860 then (-2071 / 500000 : ℚ) else if k = 2884 then (-21 / 50000 : ℚ) else if k = 2896 then (-3193 / 500000 : ℚ) else if k = 2916 then (-99 / 500000 : ℚ) else if k = 2924 then (-441 / 250000 : ℚ) else if k = 2928 then (-97 / 50000 : ℚ) else if k = 2952 then (-2491 / 250000 : ℚ) else if k = 2964 then (-529 / 62500 : ℚ) else if k = 2968 then (-3367 / 500000 : ℚ) else if k = 2992 then (-33 / 6250 : ℚ) else if k = 3000 then (-4437 / 500000 : ℚ) else if k = 3004 then (-43 / 25000 : ℚ) else if k = 3028 then (-3237 / 250000 : ℚ) else if k = 3032 then (-2241 / 500000 : ℚ) else if k = 3040 then (-451 / 50000 : ℚ) else if k = 3064 then (-1343 / 250000 : ℚ) else if k = 3076 then (-693 / 250000 : ℚ) else if k = 3088 then (-209 / 25000 : ℚ) else if k = 3132 then (-639 / 50000 : ℚ) else if k = 3136 then (-7 / 50000 : ℚ) else if k = 3160 then (-51 / 12500 : ℚ) else if k = 3168 then (-737 / 100000 : ℚ) else if k = 3180 then (-297 / 50000 : ℚ) else if k = 3216 then (-279 / 250000 : ℚ) else if k = 3228 then (-1647 / 500000 : ℚ) else if k = 3252 then (-3363 / 500000 : ℚ) else if k = 3292 then (-7 / 6250 : ℚ) else if k = 3348 then (-51 / 250000 : ℚ) else if k = 3360 then (-153 / 100000 : ℚ) else if k = 3384 then (-49 / 250000 : ℚ) else if k = 3392 then (-27 / 3125 : ℚ) else if k = 3412 then (-329 / 500000 : ℚ) else if k = 3424 then (-253 / 250000 : ℚ) else if k = 3432 then (-621 / 250000 : ℚ) else if k = 3448 then (-387 / 100000 : ℚ) else if k = 3456 then (-429 / 125000 : ℚ) else if k = 3460 then (-341 / 125000 : ℚ) else if k = 3468 then (-99 / 25000 : ℚ) else if k = 3480 then (-2537 / 1000000 : ℚ) else 0
theorem Lsum353 : ∑ k ∈ Finset.range 3499, Lq353 k = (46761521 / 62500 : ℚ) := by
  decide +kernel
set_option maxHeartbeats 0 in
theorem head353 (c : ℝ) (hc1 : (786629 / 250000000 : ℝ) ≤ c) (hc2 : c ≤ (3146519 / 1000000000 : ℝ)) :
    (500 : ℝ) ≤ ∑ k ∈ Finset.range 3499, (((EnT41.EnQ 353).LFunction (k + 1) : ℤ) : ℝ) *
      ∫ t in Ioi (1 : ℝ), Real.log t ^ 2 * Real.exp (-(c * (k + 1) * t)) := by
  have hc : 0 < c := by linarith
  set w : ℕ → ℝ := fun k => ∫ t in Ioi (1 : ℝ), Real.log t ^ 2 * Real.exp (-(c * (k + 1) * t)) with hwdef
  set a : ℕ → ℝ := fun k => (((EnT41.EnQ 353).LFunction (k + 1) : ℤ) : ℝ) with hadef
  have hw0 : ∀ k, 0 ≤ w k := fun k =>
    setIntegral_nonneg measurableSet_Ioi fun t _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have ha : ∀ k, a k = (cF353 (k + 1) : ℝ) := fun k => by
    simp only [hadef]; rw [aval353 (k + 1) (Nat.succ_ne_zero k)]
  obtain ⟨v1, v9, v13, v25, v29, v45, v49, v53, v61, v65, v73, v89, v113, v121, v125, v145, v149, v153, v181, v197, v221, v229, v245, v257, v265, v269, v277, v289, v293, v305, v313, v333, v349, v361, v365, v369, v373, v389, v401, v425, v433, v445, v457, v461, v481, v493, v509, v521, v529, v533, v541, v557, v565, v569, v577, v593, v601, v605, v613, v625, v677, v709, v729, v733, v745, v765, v769, v809, v829, v833, v853, v857, v873, v877, v881, v901, v905, v909, v925, v929, v937, v953, v961, v977, v981, v985, v997, v1009, v1025, v1037, v1049, v1053, v1073, v1093, v1105, v1109, v1117, v1129, v1145, v1181, v1189, v1193, v1201, v1213, v1229, v1233, v1241, v1261, v1285, v1297, v1301, v1313, v1345, v1369, v1373, v1381, v1385, v1409, v1413, v1417, v1445, v1465, v1489, v1513, v1521, v1549, v1557, v1565, v1597, v1609, v1613, v1665, v1669, v1693, v1709, v1721, v1733, v1737, v1745, v1781, v1801, v1805, v1813, v1845, v1849, v1861, v1865, v1873, v1889, v1921, v1933, v1945, v1961, v1973, v1997, v2005, v2009, v2017, v2025, v2041, v2053, v2057, v2069, v2081, v2097, v2113, v2125, v2129, v2141, v2161, v2165, v2169, v2173, v2197, v2209, v2213, v2237, v2249, v2257, v2273, v2281, v2285, v2293, v2305, v2333, v2349, v2381, v2389, v2405, v2417, v2425, v2437, v2465, v2477, v2501, v2509, v2521, v2525, v2529, v2533, v2545, v2557, v2605, v2617, v2621, v2633, v2645, v2665, v2677, v2701, v2705, v2713, v2725, v2729, v2741, v2749, v2785, v2789, v2797, v2813, v2833, v2845, v2853, v2861, v2885, v2897, v2917, v2925, v2929, v2953, v2965, v2969, v2993, v3001, v3005, v3029, v3033, v3041, v3065, v3077, v3089, v3133, v3137, v3161, v3169, v3181, v3217, v3229, v3253, v3293, v3349, v3361, v3385, v3393, v3413, v3425, v3433, v3449, v3457, v3461, v3469, v3481⟩ := cv353
  have Wb : ∀ k j : ℕ, w k ≤ (1 / (1 + ((k : ℝ) + 1) * (786629 / 250000000 : ℝ) + (((k : ℝ) + 1) * (786629 / 250000000 : ℝ)) ^ 2 / 2)) *
      ((((j : ℝ) * (6931471808 / 10 ^ 10) - 1 + 1 / 2 ^ j)) ^ 2 / (((k : ℝ) + 1) * (786629 / 250000000 : ℝ)) +
        3 * ((j : ℝ) * (6931471808 / 10 ^ 10) - 1 + 1 / 2 ^ j) / (2 ^ j * (((k : ℝ) + 1) * (786629 / 250000000 : ℝ)) ^ 2) +
        4 / ((2 ^ j) ^ 2 * (((k : ℝ) + 1) * (786629 / 250000000 : ℝ)) ^ 3)) := by
    intro k j
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    exact w2_U (c * (k + 1)) (((k : ℝ) + 1) * (786629 / 250000000 : ℝ)) j (by positivity) (by nlinarith)
  have Lw : ∀ k J : ℕ, ((k : ℝ) + 1) * (3146519 / 1000000000 : ℝ) * 2 ^ J ≤ 8 →
      (∑ j ∈ Finset.range J, (6931471803 / 10 ^ 10 : ℝ) ^ 2 * (2 * (j : ℝ) + 1) *
        (1 - ((k : ℝ) + 1) * (3146519 / 1000000000 : ℝ) * 2 ^ (j + 1) / 8) ^ 8) / (((k : ℝ) + 1) * (3146519 / 1000000000 : ℝ)) ≤ w k := by
    intro k J hJ
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    exact w2_L (c * (k + 1)) (((k : ℝ) + 1) * (3146519 / 1000000000 : ℝ)) J (by positivity) (by nlinarith) hJ
  have W0 : (7745 : ℝ) ≤ w 0 :=
    le_trans (by norm_num [Finset.sum_range_succ]) (Lw 0 11 (by norm_num))
  have W8 : w 8 ≤ (568101827 / 1000000 : ℝ) := le_trans (Wb 8 6) (by norm_num)
  have W12 : w 12 ≤ (335407273 / 1000000 : ℝ) := le_trans (Wb 12 5) (by norm_num)
  have W24 : w 24 ≤ (115661441 / 1000000 : ℝ) := le_trans (Wb 24 5) (by norm_num)
  have W28 : w 28 ≤ (90189293 / 1000000 : ℝ) := le_trans (Wb 28 4) (by norm_num)
  have W44 : w 44 ≤ (40334289 / 1000000 : ℝ) := le_trans (Wb 44 4) (by norm_num)
  have W48 : w 48 ≤ (6960099 / 200000 : ℝ) := le_trans (Wb 48 4) (by norm_num)
  have W52 : w 52 ≤ (30435713 / 1000000 : ℝ) := le_trans (Wb 52 4) (by norm_num)
  have W60 : w 60 ≤ (23676667 / 1000000 : ℝ) := le_trans (Wb 60 3) (by norm_num)
  have W64 : w 64 ≤ (642529 / 31250 : ℝ) := le_trans (Wb 64 3) (by norm_num)
  have W72 : w 72 ≤ (1594943 / 100000 : ℝ) := le_trans (Wb 72 3) (by norm_num)
  have W88 : w 88 ≤ (163274 / 15625 : ℝ) := le_trans (Wb 88 3) (by norm_num)
  have W112 : w 112 ≤ (796749 / 125000 : ℝ) := le_trans (Wb 112 3) (by norm_num)
  have W120 : w 120 ≤ (2772727 / 500000 : ℝ) := le_trans (Wb 120 3) (by norm_num)
  have W124 : w 124 ≤ (5191707 / 1000000 : ℝ) := le_trans (Wb 124 3) (by norm_num)
  have W144 : w 144 ≤ (3725083 / 1000000 : ℝ) := le_trans (Wb 144 2) (by norm_num)
  have W148 : w 148 ≤ (864731 / 250000 : ℝ) := le_trans (Wb 148 2) (by norm_num)
  have W152 : w 152 ≤ (1609203 / 500000 : ℝ) := le_trans (Wb 152 2) (by norm_num)
  have W180 : w 180 ≤ (2041679 / 1000000 : ℝ) := le_trans (Wb 180 2) (by norm_num)
  have W196 : w 196 ≤ (203151 / 125000 : ℝ) := le_trans (Wb 196 2) (by norm_num)
  have W220 : w 220 ≤ (596911 / 500000 : ℝ) := le_trans (Wb 220 2) (by norm_num)
  have W228 : w 228 ≤ (67839 / 62500 : ℝ) := le_trans (Wb 228 2) (by norm_num)
  have W244 : w 244 ≤ (226533 / 250000 : ℝ) := le_trans (Wb 244 2) (by norm_num)
  have W256 : w 256 ≤ (398767 / 500000 : ℝ) := le_trans (Wb 256 2) (by norm_num)
  have W264 : w 264 ≤ (73491 / 100000 : ℝ) := le_trans (Wb 264 2) (by norm_num)
  have W268 : w 268 ≤ (706127 / 1000000 : ℝ) := le_trans (Wb 268 2) (by norm_num)
  have W276 : w 276 ≤ (653059 / 1000000 : ℝ) := le_trans (Wb 276 2) (by norm_num)
  have W288 : w 288 ≤ (291637 / 500000 : ℝ) := le_trans (Wb 288 2) (by norm_num)
  have W292 : w 292 ≤ (5623 / 10000 : ℝ) := le_trans (Wb 292 2) (by norm_num)
  have W304 : w 304 ≤ (505283 / 1000000 : ℝ) := le_trans (Wb 304 2) (by norm_num)
  have W312 : w 312 ≤ (94323 / 200000 : ℝ) := le_trans (Wb 312 2) (by norm_num)
  have W332 : w 332 ≤ (79979 / 200000 : ℝ) := le_trans (Wb 332 2) (by norm_num)
  have W348 : w 348 ≤ (176451 / 500000 : ℝ) := le_trans (Wb 348 2) (by norm_num)
  have W360 : w 360 ≤ (322501 / 1000000 : ℝ) := le_trans (Wb 360 2) (by norm_num)
  have W364 : w 364 ≤ (313167 / 1000000 : ℝ) := le_trans (Wb 364 2) (by norm_num)
  have W368 : w 368 ≤ (304199 / 1000000 : ℝ) := le_trans (Wb 368 2) (by norm_num)
  have W372 : w 372 ≤ (295579 / 1000000 : ℝ) := le_trans (Wb 372 2) (by norm_num)
  have W388 : w 388 ≤ (258721 / 1000000 : ℝ) := le_trans (Wb 388 1) (by norm_num)
  have W400 : w 400 ≤ (28999 / 125000 : ℝ) := le_trans (Wb 400 1) (by norm_num)
  have W424 : w 424 ≤ (94087 / 500000 : ℝ) := le_trans (Wb 424 1) (by norm_num)
  have W432 : w 432 ≤ (87959 / 500000 : ℝ) := le_trans (Wb 432 1) (by norm_num)
  have W444 : w 444 ≤ (31871 / 200000 : ℝ) := le_trans (Wb 444 1) (by norm_num)
  have W456 : w 456 ≤ (28941 / 200000 : ℝ) := le_trans (Wb 456 1) (by norm_num)
  have W460 : w 460 ≤ (701 / 5000 : ℝ) := le_trans (Wb 460 1) (by norm_num)
  have W480 : w 480 ≤ (60073 / 500000 : ℝ) := le_trans (Wb 480 1) (by norm_num)
  have W492 : w 492 ≤ (109831 / 1000000 : ℝ) := le_trans (Wb 492 1) (by norm_num)
  have W508 : w 508 ≤ (24437 / 250000 : ℝ) := le_trans (Wb 508 1) (by norm_num)
  have W520 : w 520 ≤ (11221 / 125000 : ℝ) := le_trans (Wb 520 1) (by norm_num)
  have W528 : w 528 ≤ (849 / 10000 : ℝ) := le_trans (Wb 528 1) (by norm_num)
  have W532 : w 532 ≤ (8259 / 100000 : ℝ) := le_trans (Wb 532 1) (by norm_num)
  have W540 : w 540 ≤ (78203 / 1000000 : ℝ) := le_trans (Wb 540 1) (by norm_num)
  have W556 : w 556 ≤ (35137 / 500000 : ℝ) := le_trans (Wb 556 1) (by norm_num)
  have W564 : w 564 ≤ (66689 / 1000000 : ℝ) := le_trans (Wb 564 1) (by norm_num)
  have W568 : w 568 ≤ (64983 / 1000000 : ℝ) := le_trans (Wb 568 1) (by norm_num)
  have W576 : w 576 ≤ (15433 / 250000 : ℝ) := le_trans (Wb 576 1) (by norm_num)
  have W592 : w 592 ≤ (27911 / 500000 : ℝ) := le_trans (Wb 592 1) (by norm_num)
  have W600 : w 600 ≤ (26567 / 500000 : ℝ) := le_trans (Wb 600 1) (by norm_num)
  have W604 : w 604 ≤ (51851 / 1000000 : ℝ) := le_trans (Wb 604 1) (by norm_num)
  have W612 : w 612 ≤ (247 / 5000 : ℝ) := le_trans (Wb 612 1) (by norm_num)
  have W624 : w 624 ≤ (45991 / 1000000 : ℝ) := le_trans (Wb 624 1) (by norm_num)
  have W676 : w 676 ≤ (34231 / 1000000 : ℝ) := le_trans (Wb 676 1) (by norm_num)
  have W708 : w 708 ≤ (28851 / 1000000 : ℝ) := le_trans (Wb 708 1) (by norm_num)
  have W728 : w 728 ≤ (1041 / 40000 : ℝ) := le_trans (Wb 728 1) (by norm_num)
  have W732 : w 732 ≤ (12751 / 500000 : ℝ) := le_trans (Wb 732 1) (by norm_num)
  have W744 : w 744 ≤ (6003 / 250000 : ℝ) := le_trans (Wb 744 1) (by norm_num)
  have W764 : w 764 ≤ (5441 / 250000 : ℝ) := le_trans (Wb 764 1) (by norm_num)
  have W768 : w 768 ≤ (21347 / 1000000 : ℝ) := le_trans (Wb 768 1) (by norm_num)
  have W808 : w 808 ≤ (3537 / 200000 : ℝ) := le_trans (Wb 808 1) (by norm_num)
  have W828 : w 828 ≤ (16151 / 1000000 : ℝ) := le_trans (Wb 828 1) (by norm_num)
  have W832 : w 832 ≤ (3173 / 200000 : ℝ) := le_trans (Wb 832 1) (by norm_num)
  have W852 : w 852 ≤ (14527 / 1000000 : ℝ) := le_trans (Wb 852 1) (by norm_num)
  have W856 : w 856 ≤ (14277 / 1000000 : ℝ) := le_trans (Wb 856 1) (by norm_num)
  have W872 : w 872 ≤ (13329 / 1000000 : ℝ) := le_trans (Wb 872 1) (by norm_num)
  have W876 : w 876 ≤ (819 / 62500 : ℝ) := le_trans (Wb 876 1) (by norm_num)
  have W880 : w 880 ≤ (2577 / 200000 : ℝ) := le_trans (Wb 880 1) (by norm_num)
  have W900 : w 900 ≤ (5927 / 500000 : ℝ) := le_trans (Wb 900 1) (by norm_num)
  have W904 : w 904 ≤ (11661 / 1000000 : ℝ) := le_trans (Wb 904 1) (by norm_num)
  have W908 : w 908 ≤ (11471 / 1000000 : ℝ) := le_trans (Wb 908 1) (by norm_num)
  have W924 : w 924 ≤ (10751 / 1000000 : ℝ) := le_trans (Wb 924 1) (by norm_num)
  have W928 : w 928 ≤ (529 / 50000 : ℝ) := le_trans (Wb 928 1) (by norm_num)
  have W936 : w 936 ≤ (10249 / 1000000 : ℝ) := le_trans (Wb 936 1) (by norm_num)
  have W952 : w 952 ≤ (1203 / 125000 : ℝ) := le_trans (Wb 952 1) (by norm_num)
  have W960 : w 960 ≤ (933 / 100000 : ℝ) := le_trans (Wb 960 1) (by norm_num)
  have W976 : w 976 ≤ (351 / 40000 : ℝ) := le_trans (Wb 976 1) (by norm_num)
  have W980 : w 980 ≤ (8643 / 1000000 : ℝ) := le_trans (Wb 980 1) (by norm_num)
  have W984 : w 984 ≤ (4257 / 500000 : ℝ) := le_trans (Wb 984 1) (by norm_num)
  have W996 : w 996 ≤ (407 / 50000 : ℝ) := le_trans (Wb 996 1) (by norm_num)
  have W1008 : w 1008 ≤ (3893 / 500000 : ℝ) := le_trans (Wb 1008 1) (by norm_num)
  have W1024 : w 1024 ≤ (1469 / 200000 : ℝ) := le_trans (Wb 1024 1) (by norm_num)
  have W1036 : w 1036 ≤ (1407 / 200000 : ℝ) := le_trans (Wb 1036 1) (by norm_num)
  have W1048 : w 1048 ≤ (6741 / 1000000 : ℝ) := le_trans (Wb 1048 1) (by norm_num)
  have W1052 : w 1052 ≤ (3323 / 500000 : ℝ) := le_trans (Wb 1052 1) (by norm_num)
  have W1072 : w 1072 ≤ (6199 / 1000000 : ℝ) := le_trans (Wb 1072 1) (by norm_num)
  have W1092 : w 1092 ≤ (5789 / 1000000 : ℝ) := le_trans (Wb 1092 1) (by norm_num)
  have W1104 : w 1104 ≤ (5559 / 1000000 : ℝ) := le_trans (Wb 1104 1) (by norm_num)
  have W1108 : w 1108 ≤ (2743 / 500000 : ℝ) := le_trans (Wb 1108 1) (by norm_num)
  have W1116 : w 1116 ≤ (2671 / 500000 : ℝ) := le_trans (Wb 1116 1) (by norm_num)
  have W1128 : w 1128 ≤ (2567 / 500000 : ℝ) := le_trans (Wb 1128 1) (by norm_num)
  have W1144 : w 1144 ≤ (2437 / 500000 : ℝ) := le_trans (Wb 1144 1) (by norm_num)
  have W1180 : w 1180 ≤ (4347 / 1000000 : ℝ) := le_trans (Wb 1180 1) (by norm_num)
  have W1188 : w 1188 ≤ (53 / 12500 : ℝ) := le_trans (Wb 1188 1) (by norm_num)
  have W1192 : w 1192 ≤ (1047 / 250000 : ℝ) := le_trans (Wb 1192 1) (by norm_num)
  have W1200 : w 1200 ≤ (817 / 200000 : ℝ) := le_trans (Wb 1200 1) (by norm_num)
  have W1212 : w 1212 ≤ (1969 / 500000 : ℝ) := le_trans (Wb 1212 1) (by norm_num)
  have W1228 : w 1228 ≤ (469 / 125000 : ℝ) := le_trans (Wb 1228 1) (by norm_num)
  have W1232 : w 1232 ≤ (927 / 250000 : ℝ) := le_trans (Wb 1232 1) (by norm_num)
  have W1240 : w 1240 ≤ (181 / 50000 : ℝ) := le_trans (Wb 1240 1) (by norm_num)
  have W1260 : w 1260 ≤ (3413 / 1000000 : ℝ) := le_trans (Wb 1260 1) (by norm_num)
  have W1284 : w 1284 ≤ (199 / 62500 : ℝ) := le_trans (Wb 1284 1) (by norm_num)
  have W1296 : w 1296 ≤ (3077 / 1000000 : ℝ) := le_trans (Wb 1296 1) (by norm_num)
  have W1300 : w 1300 ≤ (1521 / 500000 : ℝ) := le_trans (Wb 1300 1) (by norm_num)
  have W1312 : w 1312 ≤ (2941 / 1000000 : ℝ) := le_trans (Wb 1312 1) (by norm_num)
  have W1344 : w 1344 ≤ (673 / 250000 : ℝ) := le_trans (Wb 1344 1) (by norm_num)
  have W1368 : w 1368 ≤ (2523 / 1000000 : ℝ) := le_trans (Wb 1368 1) (by norm_num)
  have W1372 : w 1372 ≤ (39 / 15625 : ℝ) := le_trans (Wb 1372 1) (by norm_num)
  have W1380 : w 1380 ≤ (2443 / 1000000 : ℝ) := le_trans (Wb 1380 1) (by norm_num)
  have W1384 : w 1384 ≤ (2417 / 1000000 : ℝ) := le_trans (Wb 1384 1) (by norm_num)
  have W1408 : w 1408 ≤ (227 / 100000 : ℝ) := le_trans (Wb 1408 1) (by norm_num)
  have W1412 : w 1412 ≤ (1123 / 500000 : ℝ) := le_trans (Wb 1412 1) (by norm_num)
  have W1416 : w 1416 ≤ (2223 / 1000000 : ℝ) := le_trans (Wb 1416 1) (by norm_num)
  have W1444 : w 1444 ≤ (2069 / 1000000 : ℝ) := le_trans (Wb 1444 1) (by norm_num)
  have W1464 : w 1464 ≤ (123 / 62500 : ℝ) := le_trans (Wb 1464 1) (by norm_num)
  have W1488 : w 1488 ≤ (927 / 500000 : ℝ) := le_trans (Wb 1488 1) (by norm_num)
  have W1512 : w 1512 ≤ (1749 / 1000000 : ℝ) := le_trans (Wb 1512 1) (by norm_num)
  have W1520 : w 1520 ≤ (429 / 250000 : ℝ) := le_trans (Wb 1520 1) (by norm_num)
  have W1548 : w 1548 ≤ (321 / 200000 : ℝ) := le_trans (Wb 1548 1) (by norm_num)
  have W1556 : w 1556 ≤ (63 / 40000 : ℝ) := le_trans (Wb 1556 1) (by norm_num)
  have W1564 : w 1564 ≤ (773 / 500000 : ℝ) := le_trans (Wb 1564 1) (by norm_num)
  have W1596 : w 1596 ≤ (359 / 250000 : ℝ) := le_trans (Wb 1596 1) (by norm_num)
  have W1608 : w 1608 ≤ (699 / 500000 : ℝ) := le_trans (Wb 1608 1) (by norm_num)
  have W1612 : w 1612 ≤ (277 / 200000 : ℝ) := le_trans (Wb 1612 1) (by norm_num)
  have W1664 : w 1664 ≤ (617 / 500000 : ℝ) := le_trans (Wb 1664 1) (by norm_num)
  have W1668 : w 1668 ≤ (153 / 125000 : ℝ) := le_trans (Wb 1668 1) (by norm_num)
  have W1692 : w 1692 ≤ (581 / 500000 : ℝ) := le_trans (Wb 1692 1) (by norm_num)
  have W1708 : w 1708 ≤ (1123 / 1000000 : ℝ) := le_trans (Wb 1708 1) (by norm_num)
  have W1720 : w 1720 ≤ (219 / 200000 : ℝ) := le_trans (Wb 1720 1) (by norm_num)
  have W1732 : w 1732 ≤ (267 / 250000 : ℝ) := le_trans (Wb 1732 1) (by norm_num)
  have W1736 : w 1736 ≤ (1059 / 1000000 : ℝ) := le_trans (Wb 1736 1) (by norm_num)
  have W1744 : w 1744 ≤ (1041 / 1000000 : ℝ) := le_trans (Wb 1744 1) (by norm_num)
  have W1780 : w 1780 ≤ (967 / 1000000 : ℝ) := le_trans (Wb 1780 1) (by norm_num)
  have W1800 : w 1800 ≤ (929 / 1000000 : ℝ) := le_trans (Wb 1800 1) (by norm_num)
  have W1804 : w 1804 ≤ (461 / 500000 : ℝ) := le_trans (Wb 1804 1) (by norm_num)
  have W1812 : w 1812 ≤ (907 / 1000000 : ℝ) := le_trans (Wb 1812 1) (by norm_num)
  have W1844 : w 1844 ≤ (213 / 250000 : ℝ) := le_trans (Wb 1844 1) (by norm_num)
  have W1848 : w 1848 ≤ (169 / 200000 : ℝ) := le_trans (Wb 1848 1) (by norm_num)
  have W1860 : w 1860 ≤ (413 / 500000 : ℝ) := le_trans (Wb 1860 1) (by norm_num)
  have W1864 : w 1864 ≤ (819 / 1000000 : ℝ) := le_trans (Wb 1864 1) (by norm_num)
  have W1872 : w 1872 ≤ (403 / 500000 : ℝ) := le_trans (Wb 1872 0) (by norm_num)
  have W1888 : w 1888 ≤ (31 / 40000 : ℝ) := le_trans (Wb 1888 0) (by norm_num)
  have W1920 : w 1920 ≤ (179 / 250000 : ℝ) := le_trans (Wb 1920 0) (by norm_num)
  have W1932 : w 1932 ≤ (87 / 125000 : ℝ) := le_trans (Wb 1932 0) (by norm_num)
  have W1944 : w 1944 ≤ (169 / 250000 : ℝ) := le_trans (Wb 1944 0) (by norm_num)
  have W1960 : w 1960 ≤ (13 / 20000 : ℝ) := le_trans (Wb 1960 0) (by norm_num)
  have W1972 : w 1972 ≤ (79 / 125000 : ℝ) := le_trans (Wb 1972 0) (by norm_num)
  have W1996 : w 1996 ≤ (597 / 1000000 : ℝ) := le_trans (Wb 1996 0) (by norm_num)
  have W2004 : w 2004 ≤ (293 / 500000 : ℝ) := le_trans (Wb 2004 0) (by norm_num)
  have W2008 : w 2008 ≤ (581 / 1000000 : ℝ) := le_trans (Wb 2008 0) (by norm_num)
  have W2016 : w 2016 ≤ (57 / 100000 : ℝ) := le_trans (Wb 2016 0) (by norm_num)
  have W2024 : w 2024 ≤ (559 / 1000000 : ℝ) := le_trans (Wb 2024 0) (by norm_num)
  have W2040 : w 2040 ≤ (539 / 1000000 : ℝ) := le_trans (Wb 2040 0) (by norm_num)
  have W2052 : w 2052 ≤ (131 / 250000 : ℝ) := le_trans (Wb 2052 0) (by norm_num)
  have W2056 : w 2056 ≤ (13 / 25000 : ℝ) := le_trans (Wb 2056 0) (by norm_num)
  have W2068 : w 2068 ≤ (253 / 500000 : ℝ) := le_trans (Wb 2068 0) (by norm_num)
  have W2080 : w 2080 ≤ (123 / 250000 : ℝ) := le_trans (Wb 2080 0) (by norm_num)
  have W2096 : w 2096 ≤ (19 / 40000 : ℝ) := le_trans (Wb 2096 0) (by norm_num)
  have W2112 : w 2112 ≤ (229 / 500000 : ℝ) := le_trans (Wb 2112 0) (by norm_num)
  have W2124 : w 2124 ≤ (223 / 500000 : ℝ) := le_trans (Wb 2124 0) (by norm_num)
  have W2128 : w 2128 ≤ (221 / 500000 : ℝ) := le_trans (Wb 2128 0) (by norm_num)
  have W2140 : w 2140 ≤ (43 / 100000 : ℝ) := le_trans (Wb 2140 0) (by norm_num)
  have W2160 : w 2160 ≤ (103 / 250000 : ℝ) := le_trans (Wb 2160 0) (by norm_num)
  have W2164 : w 2164 ≤ (51 / 125000 : ℝ) := le_trans (Wb 2164 0) (by norm_num)
  have W2168 : w 2168 ≤ (81 / 200000 : ℝ) := le_trans (Wb 2168 0) (by norm_num)
  have W2172 : w 2172 ≤ (401 / 1000000 : ℝ) := le_trans (Wb 2172 0) (by norm_num)
  have W2196 : w 2196 ≤ (381 / 1000000 : ℝ) := le_trans (Wb 2196 0) (by norm_num)
  have W2208 : w 2208 ≤ (93 / 250000 : ℝ) := le_trans (Wb 2208 0) (by norm_num)
  have W2212 : w 2212 ≤ (23 / 62500 : ℝ) := le_trans (Wb 2212 0) (by norm_num)
  have W2236 : w 2236 ≤ (7 / 20000 : ℝ) := le_trans (Wb 2236 0) (by norm_num)
  have W2248 : w 2248 ≤ (341 / 1000000 : ℝ) := le_trans (Wb 2248 0) (by norm_num)
  have W2256 : w 2256 ≤ (21 / 62500 : ℝ) := le_trans (Wb 2256 0) (by norm_num)
  have W2272 : w 2272 ≤ (13 / 40000 : ℝ) := le_trans (Wb 2272 0) (by norm_num)
  have W2280 : w 2280 ≤ (319 / 1000000 : ℝ) := le_trans (Wb 2280 0) (by norm_num)
  have W2284 : w 2284 ≤ (317 / 1000000 : ℝ) := le_trans (Wb 2284 0) (by norm_num)
  have W2292 : w 2292 ≤ (39 / 125000 : ℝ) := le_trans (Wb 2292 0) (by norm_num)
  have W2304 : w 2304 ≤ (19 / 62500 : ℝ) := le_trans (Wb 2304 0) (by norm_num)
  have W2332 : w 2332 ≤ (287 / 1000000 : ℝ) := le_trans (Wb 2332 0) (by norm_num)
  have W2348 : w 2348 ≤ (139 / 500000 : ℝ) := le_trans (Wb 2348 0) (by norm_num)
  have W2380 : w 2380 ≤ (261 / 1000000 : ℝ) := le_trans (Wb 2380 0) (by norm_num)
  have W2388 : w 2388 ≤ (257 / 1000000 : ℝ) := le_trans (Wb 2388 0) (by norm_num)
  have W2404 : w 2404 ≤ (249 / 1000000 : ℝ) := le_trans (Wb 2404 0) (by norm_num)
  have W2416 : w 2416 ≤ (243 / 1000000 : ℝ) := le_trans (Wb 2416 0) (by norm_num)
  have W2424 : w 2424 ≤ (239 / 1000000 : ℝ) := le_trans (Wb 2424 0) (by norm_num)
  have W2436 : w 2436 ≤ (117 / 500000 : ℝ) := le_trans (Wb 2436 0) (by norm_num)
  have W2464 : w 2464 ≤ (221 / 1000000 : ℝ) := le_trans (Wb 2464 0) (by norm_num)
  have W2476 : w 2476 ≤ (27 / 125000 : ℝ) := le_trans (Wb 2476 0) (by norm_num)
  have W2500 : w 2500 ≤ (207 / 1000000 : ℝ) := le_trans (Wb 2500 0) (by norm_num)
  have W2508 : w 2508 ≤ (203 / 1000000 : ℝ) := le_trans (Wb 2508 0) (by norm_num)
  have W2520 : w 2520 ≤ (199 / 1000000 : ℝ) := le_trans (Wb 2520 0) (by norm_num)
  have W2524 : w 2524 ≤ (197 / 1000000 : ℝ) := le_trans (Wb 2524 0) (by norm_num)
  have W2528 : w 2528 ≤ (49 / 250000 : ℝ) := le_trans (Wb 2528 0) (by norm_num)
  have W2532 : w 2532 ≤ (97 / 500000 : ℝ) := le_trans (Wb 2532 0) (by norm_num)
  have W2544 : w 2544 ≤ (19 / 100000 : ℝ) := le_trans (Wb 2544 0) (by norm_num)
  have W2556 : w 2556 ≤ (93 / 500000 : ℝ) := le_trans (Wb 2556 0) (by norm_num)
  have W2604 : w 2604 ≤ (17 / 100000 : ℝ) := le_trans (Wb 2604 0) (by norm_num)
  have W2616 : w 2616 ≤ (167 / 1000000 : ℝ) := le_trans (Wb 2616 0) (by norm_num)
  have W2620 : w 2620 ≤ (33 / 200000 : ℝ) := le_trans (Wb 2620 0) (by norm_num)
  have W2632 : w 2632 ≤ (81 / 500000 : ℝ) := le_trans (Wb 2632 0) (by norm_num)
  have W2644 : w 2644 ≤ (79 / 500000 : ℝ) := le_trans (Wb 2644 0) (by norm_num)
  have W2664 : w 2664 ≤ (153 / 1000000 : ℝ) := le_trans (Wb 2664 0) (by norm_num)
  have W2676 : w 2676 ≤ (3 / 20000 : ℝ) := le_trans (Wb 2676 0) (by norm_num)
  have W2700 : w 2700 ≤ (143 / 1000000 : ℝ) := le_trans (Wb 2700 0) (by norm_num)
  have W2704 : w 2704 ≤ (71 / 500000 : ℝ) := le_trans (Wb 2704 0) (by norm_num)
  have W2712 : w 2712 ≤ (7 / 50000 : ℝ) := le_trans (Wb 2712 0) (by norm_num)
  have W2724 : w 2724 ≤ (137 / 1000000 : ℝ) := le_trans (Wb 2724 0) (by norm_num)
  have W2728 : w 2728 ≤ (17 / 125000 : ℝ) := le_trans (Wb 2728 0) (by norm_num)
  have W2740 : w 2740 ≤ (67 / 500000 : ℝ) := le_trans (Wb 2740 0) (by norm_num)
  have W2748 : w 2748 ≤ (33 / 250000 : ℝ) := le_trans (Wb 2748 0) (by norm_num)
  have W2784 : w 2784 ≤ (31 / 250000 : ℝ) := le_trans (Wb 2784 0) (by norm_num)
  have W2788 : w 2788 ≤ (123 / 1000000 : ℝ) := le_trans (Wb 2788 0) (by norm_num)
  have W2796 : w 2796 ≤ (121 / 1000000 : ℝ) := le_trans (Wb 2796 0) (by norm_num)
  have W2812 : w 2812 ≤ (59 / 500000 : ℝ) := le_trans (Wb 2812 0) (by norm_num)
  have W2832 : w 2832 ≤ (57 / 500000 : ℝ) := le_trans (Wb 2832 0) (by norm_num)
  have W2844 : w 2844 ≤ (7 / 62500 : ℝ) := le_trans (Wb 2844 0) (by norm_num)
  have W2852 : w 2852 ≤ (11 / 100000 : ℝ) := le_trans (Wb 2852 0) (by norm_num)
  have W2860 : w 2860 ≤ (109 / 1000000 : ℝ) := le_trans (Wb 2860 0) (by norm_num)
  have W2884 : w 2884 ≤ (21 / 200000 : ℝ) := le_trans (Wb 2884 0) (by norm_num)
  have W2896 : w 2896 ≤ (103 / 1000000 : ℝ) := le_trans (Wb 2896 0) (by norm_num)
  have W2916 : w 2916 ≤ (99 / 1000000 : ℝ) := le_trans (Wb 2916 0) (by norm_num)
  have W2924 : w 2924 ≤ (49 / 500000 : ℝ) := le_trans (Wb 2924 0) (by norm_num)
  have W2928 : w 2928 ≤ (97 / 1000000 : ℝ) := le_trans (Wb 2928 0) (by norm_num)
  have W2952 : w 2952 ≤ (47 / 500000 : ℝ) := le_trans (Wb 2952 0) (by norm_num)
  have W2964 : w 2964 ≤ (23 / 250000 : ℝ) := le_trans (Wb 2964 0) (by norm_num)
  have W2968 : w 2968 ≤ (91 / 1000000 : ℝ) := le_trans (Wb 2968 0) (by norm_num)
  have W2992 : w 2992 ≤ (11 / 125000 : ℝ) := le_trans (Wb 2992 0) (by norm_num)
  have W3000 : w 3000 ≤ (87 / 1000000 : ℝ) := le_trans (Wb 3000 0) (by norm_num)
  have W3004 : w 3004 ≤ (43 / 500000 : ℝ) := le_trans (Wb 3004 0) (by norm_num)
  have W3028 : w 3028 ≤ (83 / 1000000 : ℝ) := le_trans (Wb 3028 0) (by norm_num)
  have W3032 : w 3032 ≤ (83 / 1000000 : ℝ) := le_trans (Wb 3032 0) (by norm_num)
  have W3040 : w 3040 ≤ (41 / 500000 : ℝ) := le_trans (Wb 3040 0) (by norm_num)
  have W3064 : w 3064 ≤ (79 / 1000000 : ℝ) := le_trans (Wb 3064 0) (by norm_num)
  have W3076 : w 3076 ≤ (77 / 1000000 : ℝ) := le_trans (Wb 3076 0) (by norm_num)
  have W3088 : w 3088 ≤ (19 / 250000 : ℝ) := le_trans (Wb 3088 0) (by norm_num)
  have W3132 : w 3132 ≤ (71 / 1000000 : ℝ) := le_trans (Wb 3132 0) (by norm_num)
  have W3136 : w 3136 ≤ (7 / 100000 : ℝ) := le_trans (Wb 3136 0) (by norm_num)
  have W3160 : w 3160 ≤ (17 / 250000 : ℝ) := le_trans (Wb 3160 0) (by norm_num)
  have W3168 : w 3168 ≤ (67 / 1000000 : ℝ) := le_trans (Wb 3168 0) (by norm_num)
  have W3180 : w 3180 ≤ (33 / 500000 : ℝ) := le_trans (Wb 3180 0) (by norm_num)
  have W3216 : w 3216 ≤ (31 / 500000 : ℝ) := le_trans (Wb 3216 0) (by norm_num)
  have W3228 : w 3228 ≤ (61 / 1000000 : ℝ) := le_trans (Wb 3228 0) (by norm_num)
  have W3252 : w 3252 ≤ (59 / 1000000 : ℝ) := le_trans (Wb 3252 0) (by norm_num)
  have W3292 : w 3292 ≤ (7 / 125000 : ℝ) := le_trans (Wb 3292 0) (by norm_num)
  have W3348 : w 3348 ≤ (51 / 1000000 : ℝ) := le_trans (Wb 3348 0) (by norm_num)
  have W3360 : w 3360 ≤ (51 / 1000000 : ℝ) := le_trans (Wb 3360 0) (by norm_num)
  have W3384 : w 3384 ≤ (49 / 1000000 : ℝ) := le_trans (Wb 3384 0) (by norm_num)
  have W3392 : w 3392 ≤ (3 / 62500 : ℝ) := le_trans (Wb 3392 0) (by norm_num)
  have W3412 : w 3412 ≤ (47 / 1000000 : ℝ) := le_trans (Wb 3412 0) (by norm_num)
  have W3424 : w 3424 ≤ (23 / 500000 : ℝ) := le_trans (Wb 3424 0) (by norm_num)
  have W3432 : w 3432 ≤ (23 / 500000 : ℝ) := le_trans (Wb 3432 0) (by norm_num)
  have W3448 : w 3448 ≤ (9 / 200000 : ℝ) := le_trans (Wb 3448 0) (by norm_num)
  have W3456 : w 3456 ≤ (11 / 250000 : ℝ) := le_trans (Wb 3456 0) (by norm_num)
  have W3460 : w 3460 ≤ (11 / 250000 : ℝ) := le_trans (Wb 3460 0) (by norm_num)
  have W3468 : w 3468 ≤ (11 / 250000 : ℝ) := le_trans (Wb 3468 0) (by norm_num)
  have W3480 : w 3480 ≤ (43 / 1000000 : ℝ) := le_trans (Wb 3480 0) (by norm_num)
  have hterm : ∀ k ∈ Finset.range 3499, ((Lq353 k : ℚ) : ℝ) ≤ a k * w k := by
    intro k hk
    have hkK : k < 3499 := Finset.mem_range.mp hk
    by_cases e0 : k = 0
    · subst e0; rw [ha, v1]; norm_num [Lq353] <;> linarith [W0]
    by_cases e8 : k = 8
    · subst e8; rw [ha, v9]; norm_num [Lq353] <;> linarith [W8]
    by_cases e12 : k = 12
    · subst e12; rw [ha, v13]; norm_num [Lq353] <;> linarith [W12]
    by_cases e24 : k = 24
    · subst e24; rw [ha, v25]; norm_num [Lq353] <;> linarith [W24]
    by_cases e28 : k = 28
    · subst e28; rw [ha, v29]; norm_num [Lq353] <;> linarith [W28]
    by_cases e44 : k = 44
    · subst e44; rw [ha, v45]; norm_num [Lq353] <;> linarith [W44]
    by_cases e48 : k = 48
    · subst e48; rw [ha, v49]; norm_num [Lq353] <;> linarith [W48]
    by_cases e52 : k = 52
    · subst e52; rw [ha, v53]; norm_num [Lq353] <;> linarith [W52]
    by_cases e60 : k = 60
    · subst e60; rw [ha, v61]; norm_num [Lq353] <;> linarith [W60]
    by_cases e64 : k = 64
    · subst e64; rw [ha, v65]; norm_num [Lq353] <;> linarith [W64]
    by_cases e72 : k = 72
    · subst e72; rw [ha, v73]; norm_num [Lq353] <;> linarith [W72]
    by_cases e88 : k = 88
    · subst e88; rw [ha, v89]; norm_num [Lq353] <;> linarith [W88]
    by_cases e112 : k = 112
    · subst e112; rw [ha, v113]; norm_num [Lq353] <;> linarith [W112]
    by_cases e120 : k = 120
    · subst e120; rw [ha, v121]; norm_num [Lq353] <;> linarith [W120]
    by_cases e124 : k = 124
    · subst e124; rw [ha, v125]; norm_num [Lq353] <;> linarith [W124]
    by_cases e144 : k = 144
    · subst e144; rw [ha, v145]; norm_num [Lq353] <;> linarith [W144]
    by_cases e148 : k = 148
    · subst e148; rw [ha, v149]; norm_num [Lq353] <;> linarith [W148]
    by_cases e152 : k = 152
    · subst e152; rw [ha, v153]; norm_num [Lq353] <;> linarith [W152]
    by_cases e180 : k = 180
    · subst e180; rw [ha, v181]; norm_num [Lq353] <;> linarith [W180]
    by_cases e196 : k = 196
    · subst e196; rw [ha, v197]; norm_num [Lq353] <;> linarith [W196]
    by_cases e220 : k = 220
    · subst e220; rw [ha, v221]; norm_num [Lq353] <;> linarith [W220]
    by_cases e228 : k = 228
    · subst e228; rw [ha, v229]; norm_num [Lq353] <;> linarith [W228]
    by_cases e244 : k = 244
    · subst e244; rw [ha, v245]; norm_num [Lq353] <;> linarith [W244]
    by_cases e256 : k = 256
    · subst e256; rw [ha, v257]; norm_num [Lq353] <;> linarith [W256]
    by_cases e264 : k = 264
    · subst e264; rw [ha, v265]; norm_num [Lq353] <;> linarith [W264]
    by_cases e268 : k = 268
    · subst e268; rw [ha, v269]; norm_num [Lq353] <;> linarith [W268]
    by_cases e276 : k = 276
    · subst e276; rw [ha, v277]; norm_num [Lq353] <;> linarith [W276]
    by_cases e288 : k = 288
    · subst e288; rw [ha, v289]; norm_num [Lq353] <;> linarith [W288]
    by_cases e292 : k = 292
    · subst e292; rw [ha, v293]; norm_num [Lq353] <;> linarith [W292]
    by_cases e304 : k = 304
    · subst e304; rw [ha, v305]; norm_num [Lq353] <;> linarith [W304]
    by_cases e312 : k = 312
    · subst e312; rw [ha, v313]; norm_num [Lq353] <;> linarith [W312]
    by_cases e332 : k = 332
    · subst e332; rw [ha, v333]; norm_num [Lq353] <;> linarith [W332]
    by_cases e348 : k = 348
    · subst e348; rw [ha, v349]; norm_num [Lq353] <;> linarith [W348]
    by_cases e360 : k = 360
    · subst e360; rw [ha, v361]; norm_num [Lq353] <;> linarith [W360]
    by_cases e364 : k = 364
    · subst e364; rw [ha, v365]; norm_num [Lq353] <;> linarith [W364]
    by_cases e368 : k = 368
    · subst e368; rw [ha, v369]; norm_num [Lq353] <;> linarith [W368]
    by_cases e372 : k = 372
    · subst e372; rw [ha, v373]; norm_num [Lq353] <;> linarith [W372]
    by_cases e388 : k = 388
    · subst e388; rw [ha, v389]; norm_num [Lq353] <;> linarith [W388]
    by_cases e400 : k = 400
    · subst e400; rw [ha, v401]; norm_num [Lq353] <;> linarith [W400]
    by_cases e424 : k = 424
    · subst e424; rw [ha, v425]; norm_num [Lq353] <;> linarith [W424]
    by_cases e432 : k = 432
    · subst e432; rw [ha, v433]; norm_num [Lq353] <;> linarith [W432]
    by_cases e444 : k = 444
    · subst e444; rw [ha, v445]; norm_num [Lq353] <;> linarith [W444]
    by_cases e456 : k = 456
    · subst e456; rw [ha, v457]; norm_num [Lq353] <;> linarith [W456]
    by_cases e460 : k = 460
    · subst e460; rw [ha, v461]; norm_num [Lq353] <;> linarith [W460]
    by_cases e480 : k = 480
    · subst e480; rw [ha, v481]; norm_num [Lq353] <;> linarith [W480]
    by_cases e492 : k = 492
    · subst e492; rw [ha, v493]; norm_num [Lq353] <;> linarith [W492]
    by_cases e508 : k = 508
    · subst e508; rw [ha, v509]; norm_num [Lq353] <;> linarith [W508]
    by_cases e520 : k = 520
    · subst e520; rw [ha, v521]; norm_num [Lq353] <;> linarith [W520]
    by_cases e528 : k = 528
    · subst e528; rw [ha, v529]; norm_num [Lq353] <;> linarith [W528]
    by_cases e532 : k = 532
    · subst e532; rw [ha, v533]; norm_num [Lq353] <;> linarith [W532]
    by_cases e540 : k = 540
    · subst e540; rw [ha, v541]; norm_num [Lq353] <;> linarith [W540]
    by_cases e556 : k = 556
    · subst e556; rw [ha, v557]; norm_num [Lq353] <;> linarith [W556]
    by_cases e564 : k = 564
    · subst e564; rw [ha, v565]; norm_num [Lq353] <;> linarith [W564]
    by_cases e568 : k = 568
    · subst e568; rw [ha, v569]; norm_num [Lq353] <;> linarith [W568]
    by_cases e576 : k = 576
    · subst e576; rw [ha, v577]; norm_num [Lq353] <;> linarith [W576]
    by_cases e592 : k = 592
    · subst e592; rw [ha, v593]; norm_num [Lq353] <;> linarith [W592]
    by_cases e600 : k = 600
    · subst e600; rw [ha, v601]; norm_num [Lq353] <;> linarith [W600]
    by_cases e604 : k = 604
    · subst e604; rw [ha, v605]; norm_num [Lq353] <;> linarith [W604]
    by_cases e612 : k = 612
    · subst e612; rw [ha, v613]; norm_num [Lq353] <;> linarith [W612]
    by_cases e624 : k = 624
    · subst e624; rw [ha, v625]; norm_num [Lq353] <;> linarith [W624]
    by_cases e676 : k = 676
    · subst e676; rw [ha, v677]; norm_num [Lq353] <;> linarith [W676]
    by_cases e708 : k = 708
    · subst e708; rw [ha, v709]; norm_num [Lq353] <;> linarith [W708]
    by_cases e728 : k = 728
    · subst e728; rw [ha, v729]; norm_num [Lq353] <;> linarith [W728]
    by_cases e732 : k = 732
    · subst e732; rw [ha, v733]; norm_num [Lq353] <;> linarith [W732]
    by_cases e744 : k = 744
    · subst e744; rw [ha, v745]; norm_num [Lq353] <;> linarith [W744]
    by_cases e764 : k = 764
    · subst e764; rw [ha, v765]; norm_num [Lq353] <;> linarith [W764]
    by_cases e768 : k = 768
    · subst e768; rw [ha, v769]; norm_num [Lq353] <;> linarith [W768]
    by_cases e808 : k = 808
    · subst e808; rw [ha, v809]; norm_num [Lq353] <;> linarith [W808]
    by_cases e828 : k = 828
    · subst e828; rw [ha, v829]; norm_num [Lq353] <;> linarith [W828]
    by_cases e832 : k = 832
    · subst e832; rw [ha, v833]; norm_num [Lq353] <;> linarith [W832]
    by_cases e852 : k = 852
    · subst e852; rw [ha, v853]; norm_num [Lq353] <;> linarith [W852]
    by_cases e856 : k = 856
    · subst e856; rw [ha, v857]; norm_num [Lq353] <;> linarith [W856]
    by_cases e872 : k = 872
    · subst e872; rw [ha, v873]; norm_num [Lq353] <;> linarith [W872]
    by_cases e876 : k = 876
    · subst e876; rw [ha, v877]; norm_num [Lq353] <;> linarith [W876]
    by_cases e880 : k = 880
    · subst e880; rw [ha, v881]; norm_num [Lq353] <;> linarith [W880]
    by_cases e900 : k = 900
    · subst e900; rw [ha, v901]; norm_num [Lq353] <;> linarith [W900]
    by_cases e904 : k = 904
    · subst e904; rw [ha, v905]; norm_num [Lq353] <;> linarith [W904]
    by_cases e908 : k = 908
    · subst e908; rw [ha, v909]; norm_num [Lq353] <;> linarith [W908]
    by_cases e924 : k = 924
    · subst e924; rw [ha, v925]; norm_num [Lq353] <;> linarith [W924]
    by_cases e928 : k = 928
    · subst e928; rw [ha, v929]; norm_num [Lq353] <;> linarith [W928]
    by_cases e936 : k = 936
    · subst e936; rw [ha, v937]; norm_num [Lq353] <;> linarith [W936]
    by_cases e952 : k = 952
    · subst e952; rw [ha, v953]; norm_num [Lq353] <;> linarith [W952]
    by_cases e960 : k = 960
    · subst e960; rw [ha, v961]; norm_num [Lq353] <;> linarith [W960]
    by_cases e976 : k = 976
    · subst e976; rw [ha, v977]; norm_num [Lq353] <;> linarith [W976]
    by_cases e980 : k = 980
    · subst e980; rw [ha, v981]; norm_num [Lq353] <;> linarith [W980]
    by_cases e984 : k = 984
    · subst e984; rw [ha, v985]; norm_num [Lq353] <;> linarith [W984]
    by_cases e996 : k = 996
    · subst e996; rw [ha, v997]; norm_num [Lq353] <;> linarith [W996]
    by_cases e1008 : k = 1008
    · subst e1008; rw [ha, v1009]; norm_num [Lq353] <;> linarith [W1008]
    by_cases e1024 : k = 1024
    · subst e1024; rw [ha, v1025]; norm_num [Lq353] <;> linarith [W1024]
    by_cases e1036 : k = 1036
    · subst e1036; rw [ha, v1037]; norm_num [Lq353] <;> linarith [W1036]
    by_cases e1048 : k = 1048
    · subst e1048; rw [ha, v1049]; norm_num [Lq353] <;> linarith [W1048]
    by_cases e1052 : k = 1052
    · subst e1052; rw [ha, v1053]; norm_num [Lq353] <;> linarith [W1052]
    by_cases e1072 : k = 1072
    · subst e1072; rw [ha, v1073]; norm_num [Lq353] <;> linarith [W1072]
    by_cases e1092 : k = 1092
    · subst e1092; rw [ha, v1093]; norm_num [Lq353] <;> linarith [W1092]
    by_cases e1104 : k = 1104
    · subst e1104; rw [ha, v1105]; norm_num [Lq353] <;> linarith [W1104]
    by_cases e1108 : k = 1108
    · subst e1108; rw [ha, v1109]; norm_num [Lq353] <;> linarith [W1108]
    by_cases e1116 : k = 1116
    · subst e1116; rw [ha, v1117]; norm_num [Lq353] <;> linarith [W1116]
    by_cases e1128 : k = 1128
    · subst e1128; rw [ha, v1129]; norm_num [Lq353] <;> linarith [W1128]
    by_cases e1144 : k = 1144
    · subst e1144; rw [ha, v1145]; norm_num [Lq353] <;> linarith [W1144]
    by_cases e1180 : k = 1180
    · subst e1180; rw [ha, v1181]; norm_num [Lq353] <;> linarith [W1180]
    by_cases e1188 : k = 1188
    · subst e1188; rw [ha, v1189]; norm_num [Lq353] <;> linarith [W1188]
    by_cases e1192 : k = 1192
    · subst e1192; rw [ha, v1193]; norm_num [Lq353] <;> linarith [W1192]
    by_cases e1200 : k = 1200
    · subst e1200; rw [ha, v1201]; norm_num [Lq353] <;> linarith [W1200]
    by_cases e1212 : k = 1212
    · subst e1212; rw [ha, v1213]; norm_num [Lq353] <;> linarith [W1212]
    by_cases e1228 : k = 1228
    · subst e1228; rw [ha, v1229]; norm_num [Lq353] <;> linarith [W1228]
    by_cases e1232 : k = 1232
    · subst e1232; rw [ha, v1233]; norm_num [Lq353] <;> linarith [W1232]
    by_cases e1240 : k = 1240
    · subst e1240; rw [ha, v1241]; norm_num [Lq353] <;> linarith [W1240]
    by_cases e1260 : k = 1260
    · subst e1260; rw [ha, v1261]; norm_num [Lq353] <;> linarith [W1260]
    by_cases e1284 : k = 1284
    · subst e1284; rw [ha, v1285]; norm_num [Lq353] <;> linarith [W1284]
    by_cases e1296 : k = 1296
    · subst e1296; rw [ha, v1297]; norm_num [Lq353] <;> linarith [W1296]
    by_cases e1300 : k = 1300
    · subst e1300; rw [ha, v1301]; norm_num [Lq353] <;> linarith [W1300]
    by_cases e1312 : k = 1312
    · subst e1312; rw [ha, v1313]; norm_num [Lq353] <;> linarith [W1312]
    by_cases e1344 : k = 1344
    · subst e1344; rw [ha, v1345]; norm_num [Lq353] <;> linarith [W1344]
    by_cases e1368 : k = 1368
    · subst e1368; rw [ha, v1369]; norm_num [Lq353] <;> linarith [W1368]
    by_cases e1372 : k = 1372
    · subst e1372; rw [ha, v1373]; norm_num [Lq353] <;> linarith [W1372]
    by_cases e1380 : k = 1380
    · subst e1380; rw [ha, v1381]; norm_num [Lq353] <;> linarith [W1380]
    by_cases e1384 : k = 1384
    · subst e1384; rw [ha, v1385]; norm_num [Lq353] <;> linarith [W1384]
    by_cases e1408 : k = 1408
    · subst e1408; rw [ha, v1409]; norm_num [Lq353] <;> linarith [W1408]
    by_cases e1412 : k = 1412
    · subst e1412; rw [ha, v1413]; norm_num [Lq353] <;> linarith [W1412]
    by_cases e1416 : k = 1416
    · subst e1416; rw [ha, v1417]; norm_num [Lq353] <;> linarith [W1416]
    by_cases e1444 : k = 1444
    · subst e1444; rw [ha, v1445]; norm_num [Lq353] <;> linarith [W1444]
    by_cases e1464 : k = 1464
    · subst e1464; rw [ha, v1465]; norm_num [Lq353] <;> linarith [W1464]
    by_cases e1488 : k = 1488
    · subst e1488; rw [ha, v1489]; norm_num [Lq353] <;> linarith [W1488]
    by_cases e1512 : k = 1512
    · subst e1512; rw [ha, v1513]; norm_num [Lq353] <;> linarith [W1512]
    by_cases e1520 : k = 1520
    · subst e1520; rw [ha, v1521]; norm_num [Lq353] <;> linarith [W1520]
    by_cases e1548 : k = 1548
    · subst e1548; rw [ha, v1549]; norm_num [Lq353] <;> linarith [W1548]
    by_cases e1556 : k = 1556
    · subst e1556; rw [ha, v1557]; norm_num [Lq353] <;> linarith [W1556]
    by_cases e1564 : k = 1564
    · subst e1564; rw [ha, v1565]; norm_num [Lq353] <;> linarith [W1564]
    by_cases e1596 : k = 1596
    · subst e1596; rw [ha, v1597]; norm_num [Lq353] <;> linarith [W1596]
    by_cases e1608 : k = 1608
    · subst e1608; rw [ha, v1609]; norm_num [Lq353] <;> linarith [W1608]
    by_cases e1612 : k = 1612
    · subst e1612; rw [ha, v1613]; norm_num [Lq353] <;> linarith [W1612]
    by_cases e1664 : k = 1664
    · subst e1664; rw [ha, v1665]; norm_num [Lq353] <;> linarith [W1664]
    by_cases e1668 : k = 1668
    · subst e1668; rw [ha, v1669]; norm_num [Lq353] <;> linarith [W1668]
    by_cases e1692 : k = 1692
    · subst e1692; rw [ha, v1693]; norm_num [Lq353] <;> linarith [W1692]
    by_cases e1708 : k = 1708
    · subst e1708; rw [ha, v1709]; norm_num [Lq353] <;> linarith [W1708]
    by_cases e1720 : k = 1720
    · subst e1720; rw [ha, v1721]; norm_num [Lq353] <;> linarith [W1720]
    by_cases e1732 : k = 1732
    · subst e1732; rw [ha, v1733]; norm_num [Lq353] <;> linarith [W1732]
    by_cases e1736 : k = 1736
    · subst e1736; rw [ha, v1737]; norm_num [Lq353] <;> linarith [W1736]
    by_cases e1744 : k = 1744
    · subst e1744; rw [ha, v1745]; norm_num [Lq353] <;> linarith [W1744]
    by_cases e1780 : k = 1780
    · subst e1780; rw [ha, v1781]; norm_num [Lq353] <;> linarith [W1780]
    by_cases e1800 : k = 1800
    · subst e1800; rw [ha, v1801]; norm_num [Lq353] <;> linarith [W1800]
    by_cases e1804 : k = 1804
    · subst e1804; rw [ha, v1805]; norm_num [Lq353] <;> linarith [W1804]
    by_cases e1812 : k = 1812
    · subst e1812; rw [ha, v1813]; norm_num [Lq353] <;> linarith [W1812]
    by_cases e1844 : k = 1844
    · subst e1844; rw [ha, v1845]; norm_num [Lq353] <;> linarith [W1844]
    by_cases e1848 : k = 1848
    · subst e1848; rw [ha, v1849]; norm_num [Lq353] <;> linarith [W1848]
    by_cases e1860 : k = 1860
    · subst e1860; rw [ha, v1861]; norm_num [Lq353] <;> linarith [W1860]
    by_cases e1864 : k = 1864
    · subst e1864; rw [ha, v1865]; norm_num [Lq353] <;> linarith [W1864]
    by_cases e1872 : k = 1872
    · subst e1872; rw [ha, v1873]; norm_num [Lq353] <;> linarith [W1872]
    by_cases e1888 : k = 1888
    · subst e1888; rw [ha, v1889]; norm_num [Lq353] <;> linarith [W1888]
    by_cases e1920 : k = 1920
    · subst e1920; rw [ha, v1921]; norm_num [Lq353] <;> linarith [W1920]
    by_cases e1932 : k = 1932
    · subst e1932; rw [ha, v1933]; norm_num [Lq353] <;> linarith [W1932]
    by_cases e1944 : k = 1944
    · subst e1944; rw [ha, v1945]; norm_num [Lq353] <;> linarith [W1944]
    by_cases e1960 : k = 1960
    · subst e1960; rw [ha, v1961]; norm_num [Lq353] <;> linarith [W1960]
    by_cases e1972 : k = 1972
    · subst e1972; rw [ha, v1973]; norm_num [Lq353] <;> linarith [W1972]
    by_cases e1996 : k = 1996
    · subst e1996; rw [ha, v1997]; norm_num [Lq353] <;> linarith [W1996]
    by_cases e2004 : k = 2004
    · subst e2004; rw [ha, v2005]; norm_num [Lq353] <;> linarith [W2004]
    by_cases e2008 : k = 2008
    · subst e2008; rw [ha, v2009]; norm_num [Lq353] <;> linarith [W2008]
    by_cases e2016 : k = 2016
    · subst e2016; rw [ha, v2017]; norm_num [Lq353] <;> linarith [W2016]
    by_cases e2024 : k = 2024
    · subst e2024; rw [ha, v2025]; norm_num [Lq353] <;> linarith [W2024]
    by_cases e2040 : k = 2040
    · subst e2040; rw [ha, v2041]; norm_num [Lq353] <;> linarith [W2040]
    by_cases e2052 : k = 2052
    · subst e2052; rw [ha, v2053]; norm_num [Lq353] <;> linarith [W2052]
    by_cases e2056 : k = 2056
    · subst e2056; rw [ha, v2057]; norm_num [Lq353] <;> linarith [W2056]
    by_cases e2068 : k = 2068
    · subst e2068; rw [ha, v2069]; norm_num [Lq353] <;> linarith [W2068]
    by_cases e2080 : k = 2080
    · subst e2080; rw [ha, v2081]; norm_num [Lq353] <;> linarith [W2080]
    by_cases e2096 : k = 2096
    · subst e2096; rw [ha, v2097]; norm_num [Lq353] <;> linarith [W2096]
    by_cases e2112 : k = 2112
    · subst e2112; rw [ha, v2113]; norm_num [Lq353] <;> linarith [W2112]
    by_cases e2124 : k = 2124
    · subst e2124; rw [ha, v2125]; norm_num [Lq353] <;> linarith [W2124]
    by_cases e2128 : k = 2128
    · subst e2128; rw [ha, v2129]; norm_num [Lq353] <;> linarith [W2128]
    by_cases e2140 : k = 2140
    · subst e2140; rw [ha, v2141]; norm_num [Lq353] <;> linarith [W2140]
    by_cases e2160 : k = 2160
    · subst e2160; rw [ha, v2161]; norm_num [Lq353] <;> linarith [W2160]
    by_cases e2164 : k = 2164
    · subst e2164; rw [ha, v2165]; norm_num [Lq353] <;> linarith [W2164]
    by_cases e2168 : k = 2168
    · subst e2168; rw [ha, v2169]; norm_num [Lq353] <;> linarith [W2168]
    by_cases e2172 : k = 2172
    · subst e2172; rw [ha, v2173]; norm_num [Lq353] <;> linarith [W2172]
    by_cases e2196 : k = 2196
    · subst e2196; rw [ha, v2197]; norm_num [Lq353] <;> linarith [W2196]
    by_cases e2208 : k = 2208
    · subst e2208; rw [ha, v2209]; norm_num [Lq353] <;> linarith [W2208]
    by_cases e2212 : k = 2212
    · subst e2212; rw [ha, v2213]; norm_num [Lq353] <;> linarith [W2212]
    by_cases e2236 : k = 2236
    · subst e2236; rw [ha, v2237]; norm_num [Lq353] <;> linarith [W2236]
    by_cases e2248 : k = 2248
    · subst e2248; rw [ha, v2249]; norm_num [Lq353] <;> linarith [W2248]
    by_cases e2256 : k = 2256
    · subst e2256; rw [ha, v2257]; norm_num [Lq353] <;> linarith [W2256]
    by_cases e2272 : k = 2272
    · subst e2272; rw [ha, v2273]; norm_num [Lq353] <;> linarith [W2272]
    by_cases e2280 : k = 2280
    · subst e2280; rw [ha, v2281]; norm_num [Lq353] <;> linarith [W2280]
    by_cases e2284 : k = 2284
    · subst e2284; rw [ha, v2285]; norm_num [Lq353] <;> linarith [W2284]
    by_cases e2292 : k = 2292
    · subst e2292; rw [ha, v2293]; norm_num [Lq353] <;> linarith [W2292]
    by_cases e2304 : k = 2304
    · subst e2304; rw [ha, v2305]; norm_num [Lq353] <;> linarith [W2304]
    by_cases e2332 : k = 2332
    · subst e2332; rw [ha, v2333]; norm_num [Lq353] <;> linarith [W2332]
    by_cases e2348 : k = 2348
    · subst e2348; rw [ha, v2349]; norm_num [Lq353] <;> linarith [W2348]
    by_cases e2380 : k = 2380
    · subst e2380; rw [ha, v2381]; norm_num [Lq353] <;> linarith [W2380]
    by_cases e2388 : k = 2388
    · subst e2388; rw [ha, v2389]; norm_num [Lq353] <;> linarith [W2388]
    by_cases e2404 : k = 2404
    · subst e2404; rw [ha, v2405]; norm_num [Lq353] <;> linarith [W2404]
    by_cases e2416 : k = 2416
    · subst e2416; rw [ha, v2417]; norm_num [Lq353] <;> linarith [W2416]
    by_cases e2424 : k = 2424
    · subst e2424; rw [ha, v2425]; norm_num [Lq353] <;> linarith [W2424]
    by_cases e2436 : k = 2436
    · subst e2436; rw [ha, v2437]; norm_num [Lq353] <;> linarith [W2436]
    by_cases e2464 : k = 2464
    · subst e2464; rw [ha, v2465]; norm_num [Lq353] <;> linarith [W2464]
    by_cases e2476 : k = 2476
    · subst e2476; rw [ha, v2477]; norm_num [Lq353] <;> linarith [W2476]
    by_cases e2500 : k = 2500
    · subst e2500; rw [ha, v2501]; norm_num [Lq353] <;> linarith [W2500]
    by_cases e2508 : k = 2508
    · subst e2508; rw [ha, v2509]; norm_num [Lq353] <;> linarith [W2508]
    by_cases e2520 : k = 2520
    · subst e2520; rw [ha, v2521]; norm_num [Lq353] <;> linarith [W2520]
    by_cases e2524 : k = 2524
    · subst e2524; rw [ha, v2525]; norm_num [Lq353] <;> linarith [W2524]
    by_cases e2528 : k = 2528
    · subst e2528; rw [ha, v2529]; norm_num [Lq353] <;> linarith [W2528]
    by_cases e2532 : k = 2532
    · subst e2532; rw [ha, v2533]; norm_num [Lq353] <;> linarith [W2532]
    by_cases e2544 : k = 2544
    · subst e2544; rw [ha, v2545]; norm_num [Lq353] <;> linarith [W2544]
    by_cases e2556 : k = 2556
    · subst e2556; rw [ha, v2557]; norm_num [Lq353] <;> linarith [W2556]
    by_cases e2604 : k = 2604
    · subst e2604; rw [ha, v2605]; norm_num [Lq353] <;> linarith [W2604]
    by_cases e2616 : k = 2616
    · subst e2616; rw [ha, v2617]; norm_num [Lq353] <;> linarith [W2616]
    by_cases e2620 : k = 2620
    · subst e2620; rw [ha, v2621]; norm_num [Lq353] <;> linarith [W2620]
    by_cases e2632 : k = 2632
    · subst e2632; rw [ha, v2633]; norm_num [Lq353] <;> linarith [W2632]
    by_cases e2644 : k = 2644
    · subst e2644; rw [ha, v2645]; norm_num [Lq353] <;> linarith [W2644]
    by_cases e2664 : k = 2664
    · subst e2664; rw [ha, v2665]; norm_num [Lq353] <;> linarith [W2664]
    by_cases e2676 : k = 2676
    · subst e2676; rw [ha, v2677]; norm_num [Lq353] <;> linarith [W2676]
    by_cases e2700 : k = 2700
    · subst e2700; rw [ha, v2701]; norm_num [Lq353] <;> linarith [W2700]
    by_cases e2704 : k = 2704
    · subst e2704; rw [ha, v2705]; norm_num [Lq353] <;> linarith [W2704]
    by_cases e2712 : k = 2712
    · subst e2712; rw [ha, v2713]; norm_num [Lq353] <;> linarith [W2712]
    by_cases e2724 : k = 2724
    · subst e2724; rw [ha, v2725]; norm_num [Lq353] <;> linarith [W2724]
    by_cases e2728 : k = 2728
    · subst e2728; rw [ha, v2729]; norm_num [Lq353] <;> linarith [W2728]
    by_cases e2740 : k = 2740
    · subst e2740; rw [ha, v2741]; norm_num [Lq353] <;> linarith [W2740]
    by_cases e2748 : k = 2748
    · subst e2748; rw [ha, v2749]; norm_num [Lq353] <;> linarith [W2748]
    by_cases e2784 : k = 2784
    · subst e2784; rw [ha, v2785]; norm_num [Lq353] <;> linarith [W2784]
    by_cases e2788 : k = 2788
    · subst e2788; rw [ha, v2789]; norm_num [Lq353] <;> linarith [W2788]
    by_cases e2796 : k = 2796
    · subst e2796; rw [ha, v2797]; norm_num [Lq353] <;> linarith [W2796]
    by_cases e2812 : k = 2812
    · subst e2812; rw [ha, v2813]; norm_num [Lq353] <;> linarith [W2812]
    by_cases e2832 : k = 2832
    · subst e2832; rw [ha, v2833]; norm_num [Lq353] <;> linarith [W2832]
    by_cases e2844 : k = 2844
    · subst e2844; rw [ha, v2845]; norm_num [Lq353] <;> linarith [W2844]
    by_cases e2852 : k = 2852
    · subst e2852; rw [ha, v2853]; norm_num [Lq353] <;> linarith [W2852]
    by_cases e2860 : k = 2860
    · subst e2860; rw [ha, v2861]; norm_num [Lq353] <;> linarith [W2860]
    by_cases e2884 : k = 2884
    · subst e2884; rw [ha, v2885]; norm_num [Lq353] <;> linarith [W2884]
    by_cases e2896 : k = 2896
    · subst e2896; rw [ha, v2897]; norm_num [Lq353] <;> linarith [W2896]
    by_cases e2916 : k = 2916
    · subst e2916; rw [ha, v2917]; norm_num [Lq353] <;> linarith [W2916]
    by_cases e2924 : k = 2924
    · subst e2924; rw [ha, v2925]; norm_num [Lq353] <;> linarith [W2924]
    by_cases e2928 : k = 2928
    · subst e2928; rw [ha, v2929]; norm_num [Lq353] <;> linarith [W2928]
    by_cases e2952 : k = 2952
    · subst e2952; rw [ha, v2953]; norm_num [Lq353] <;> linarith [W2952]
    by_cases e2964 : k = 2964
    · subst e2964; rw [ha, v2965]; norm_num [Lq353] <;> linarith [W2964]
    by_cases e2968 : k = 2968
    · subst e2968; rw [ha, v2969]; norm_num [Lq353] <;> linarith [W2968]
    by_cases e2992 : k = 2992
    · subst e2992; rw [ha, v2993]; norm_num [Lq353] <;> linarith [W2992]
    by_cases e3000 : k = 3000
    · subst e3000; rw [ha, v3001]; norm_num [Lq353] <;> linarith [W3000]
    by_cases e3004 : k = 3004
    · subst e3004; rw [ha, v3005]; norm_num [Lq353] <;> linarith [W3004]
    by_cases e3028 : k = 3028
    · subst e3028; rw [ha, v3029]; norm_num [Lq353] <;> linarith [W3028]
    by_cases e3032 : k = 3032
    · subst e3032; rw [ha, v3033]; norm_num [Lq353] <;> linarith [W3032]
    by_cases e3040 : k = 3040
    · subst e3040; rw [ha, v3041]; norm_num [Lq353] <;> linarith [W3040]
    by_cases e3064 : k = 3064
    · subst e3064; rw [ha, v3065]; norm_num [Lq353] <;> linarith [W3064]
    by_cases e3076 : k = 3076
    · subst e3076; rw [ha, v3077]; norm_num [Lq353] <;> linarith [W3076]
    by_cases e3088 : k = 3088
    · subst e3088; rw [ha, v3089]; norm_num [Lq353] <;> linarith [W3088]
    by_cases e3132 : k = 3132
    · subst e3132; rw [ha, v3133]; norm_num [Lq353] <;> linarith [W3132]
    by_cases e3136 : k = 3136
    · subst e3136; rw [ha, v3137]; norm_num [Lq353] <;> linarith [W3136]
    by_cases e3160 : k = 3160
    · subst e3160; rw [ha, v3161]; norm_num [Lq353] <;> linarith [W3160]
    by_cases e3168 : k = 3168
    · subst e3168; rw [ha, v3169]; norm_num [Lq353] <;> linarith [W3168]
    by_cases e3180 : k = 3180
    · subst e3180; rw [ha, v3181]; norm_num [Lq353] <;> linarith [W3180]
    by_cases e3216 : k = 3216
    · subst e3216; rw [ha, v3217]; norm_num [Lq353] <;> linarith [W3216]
    by_cases e3228 : k = 3228
    · subst e3228; rw [ha, v3229]; norm_num [Lq353] <;> linarith [W3228]
    by_cases e3252 : k = 3252
    · subst e3252; rw [ha, v3253]; norm_num [Lq353] <;> linarith [W3252]
    by_cases e3292 : k = 3292
    · subst e3292; rw [ha, v3293]; norm_num [Lq353] <;> linarith [W3292]
    by_cases e3348 : k = 3348
    · subst e3348; rw [ha, v3349]; norm_num [Lq353] <;> linarith [W3348]
    by_cases e3360 : k = 3360
    · subst e3360; rw [ha, v3361]; norm_num [Lq353] <;> linarith [W3360]
    by_cases e3384 : k = 3384
    · subst e3384; rw [ha, v3385]; norm_num [Lq353] <;> linarith [W3384]
    by_cases e3392 : k = 3392
    · subst e3392; rw [ha, v3393]; norm_num [Lq353] <;> linarith [W3392]
    by_cases e3412 : k = 3412
    · subst e3412; rw [ha, v3413]; norm_num [Lq353] <;> linarith [W3412]
    by_cases e3424 : k = 3424
    · subst e3424; rw [ha, v3425]; norm_num [Lq353] <;> linarith [W3424]
    by_cases e3432 : k = 3432
    · subst e3432; rw [ha, v3433]; norm_num [Lq353] <;> linarith [W3432]
    by_cases e3448 : k = 3448
    · subst e3448; rw [ha, v3449]; norm_num [Lq353] <;> linarith [W3448]
    by_cases e3456 : k = 3456
    · subst e3456; rw [ha, v3457]; norm_num [Lq353] <;> linarith [W3456]
    by_cases e3460 : k = 3460
    · subst e3460; rw [ha, v3461]; norm_num [Lq353] <;> linarith [W3460]
    by_cases e3468 : k = 3468
    · subst e3468; rw [ha, v3469]; norm_num [Lq353] <;> linarith [W3468]
    by_cases e3480 : k = 3480
    · subst e3480; rw [ha, v3481]; norm_num [Lq353] <;> linarith [W3480]
    have eL : Lq353 k = 0 := by simp [Lq353, e0, e8, e12, e24, e28, e44, e48, e52, e60, e64, e72, e88, e112, e120, e124, e144, e148, e152, e180, e196, e220, e228, e244, e256, e264, e268, e276, e288, e292, e304, e312, e332, e348, e360, e364, e368, e372, e388, e400, e424, e432, e444, e456, e460, e480, e492, e508, e520, e528, e532, e540, e556, e564, e568, e576, e592, e600, e604, e612, e624, e676, e708, e728, e732, e744, e764, e768, e808, e828, e832, e852, e856, e872, e876, e880, e900, e904, e908, e924, e928, e936, e952, e960, e976, e980, e984, e996, e1008, e1024, e1036, e1048, e1052, e1072, e1092, e1104, e1108, e1116, e1128, e1144, e1180, e1188, e1192, e1200, e1212, e1228, e1232, e1240, e1260, e1284, e1296, e1300, e1312, e1344, e1368, e1372, e1380, e1384, e1408, e1412, e1416, e1444, e1464, e1488, e1512, e1520, e1548, e1556, e1564, e1596, e1608, e1612, e1664, e1668, e1692, e1708, e1720, e1732, e1736, e1744, e1780, e1800, e1804, e1812, e1844, e1848, e1860, e1864, e1872, e1888, e1920, e1932, e1944, e1960, e1972, e1996, e2004, e2008, e2016, e2024, e2040, e2052, e2056, e2068, e2080, e2096, e2112, e2124, e2128, e2140, e2160, e2164, e2168, e2172, e2196, e2208, e2212, e2236, e2248, e2256, e2272, e2280, e2284, e2292, e2304, e2332, e2348, e2380, e2388, e2404, e2416, e2424, e2436, e2464, e2476, e2500, e2508, e2520, e2524, e2528, e2532, e2544, e2556, e2604, e2616, e2620, e2632, e2644, e2664, e2676, e2700, e2704, e2712, e2724, e2728, e2740, e2748, e2784, e2788, e2796, e2812, e2832, e2844, e2852, e2860, e2884, e2896, e2916, e2924, e2928, e2952, e2964, e2968, e2992, e3000, e3004, e3028, e3032, e3040, e3064, e3076, e3088, e3132, e3136, e3160, e3168, e3180, e3216, e3228, e3252, e3292, e3348, e3360, e3384, e3392, e3412, e3424, e3432, e3448, e3456, e3460, e3468, e3480]
    rw [eL]; push_cast
    refine mul_nonneg ?_ (hw0 k)
    rw [ha]
    exact_mod_cast cn353 (k + 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hs : ∑ k ∈ Finset.range 3499, ((Lq353 k : ℚ) : ℝ) = ((((46761521 / 62500 : ℚ) : ℚ) : ℚ) : ℝ) := by
    rw [← Rat.cast_sum, Lsum353]
  have hS : (((((46761521 / 62500 : ℚ) : ℚ) : ℚ) : ℝ)) = (46761521 / 62500 : ℝ) := by norm_num
  have := Finset.sum_le_sum hterm
  rw [hs, hS] at this
  show (500 : ℝ) ≤ ∑ k ∈ Finset.range 3499, a k * w k
  linarith

theorem tail353 (c : ℝ) (h : (157 / 50000 : ℝ) ≤ c) :
    (4 / (c ^ 3 * ((((3499 : ℕ) : ℝ)) + 1))) * Real.exp (-c) ^ (3499 + 1) * (1 - Real.exp (-c))⁻¹ < 500 := by
  have hc0 : (0 : ℝ) < (157 / 50000 : ℝ) := by norm_num
  have hc : 0 < c := lt_of_lt_of_le hc0 h
  have hr : Real.exp (-c) ≤ 1 / (1 + (157 / 50000 : ℝ) + (157 / 50000 : ℝ) ^ 2 / 2) :=
    le_trans (Real.exp_le_exp.2 (by linarith)) (expneg_le_quad _ hc0.le)
  have hpos : (0 : ℝ) < 1 - 1 / (1 + (157 / 50000 : ℝ) + (157 / 50000 : ℝ) ^ 2 / 2) := by norm_num
  have h1 : 1 - 1 / (1 + (157 / 50000 : ℝ) + (157 / 50000 : ℝ) ^ 2 / 2) ≤ 1 - Real.exp (-c) := by linarith
  have hC : 4 / (c ^ 3 * ((((3499 : ℕ) : ℝ)) + 1)) ≤ 4 / ((157 / 50000 : ℝ) ^ 3 * ((((3499 : ℕ) : ℝ)) + 1)) := by
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    gcongr
  have hE : 0 ≤ Real.exp (-c) := (Real.exp_pos _).le
  have hP : Real.exp (-c) ^ (3499 + 1) ≤ (1 / (1 + (157 / 50000 : ℝ) + (157 / 50000 : ℝ) ^ 2 / 2)) ^ (3499 + 1) :=
    pow_le_pow_left₀ hE hr _
  have hI : (1 - Real.exp (-c))⁻¹ ≤ (1 - 1 / (1 + (157 / 50000 : ℝ) + (157 / 50000 : ℝ) ^ 2 / 2))⁻¹ := inv_anti₀ hpos h1
  have hI0 : 0 ≤ (1 - Real.exp (-c))⁻¹ := inv_nonneg.2 (by linarith)
  refine lt_of_le_of_lt (mul_le_mul (mul_le_mul hC hP (by positivity) (by positivity)) hI hI0 (by positivity)) ?_
  rw [show (3499 + 1 : ℕ) = 50 * 70 from rfl, pow_mul]
  norm_num

theorem cb353 : (786629 / 250000000 : ℝ) ≤ (2 * Real.pi / Real.sqrt 3987488) ∧ (2 * Real.pi / Real.sqrt 3987488) ≤ (3146519 / 1000000000 : ℝ) := by
  have hs1 : (1996869 / 1000 : ℝ) ≤ Real.sqrt 3987488 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hs2 : Real.sqrt 3987488 ≤ (199687 / 100 : ℝ) := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hp1 := Real.pi_gt_d6
  have hp2 := Real.pi_lt_d6
  have hs0 : 0 < Real.sqrt 3987488 := by positivity
  constructor
  · rw [le_div_iff₀ hs0]; nlinarith
  · rw [div_le_iff₀ hs0]; nlinarith

/-- **E353 BRIDGE** (y² = x³ − 353²x, root number +1): a meromorphic continuation L of the Hasse-Weil L-series,
    an entire completed Λ = G · L with G analytic and nonzero at 1, the functional equation Λ(2 − s) = Λ(s),
    and Λ''(1) ≠ 0 (Λ''(1) = 2 ∫_(1,∞) log² t · F t ≥ 1000, kernel-checked head + tail certificate). -/
theorem E353_bridge : ∃ L Λ G : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation (EnT41.EnQ 353).toAffine L ∧
    AnalyticAt ℂ L 1 ∧ AnalyticAt ℂ G 1 ∧ G 1 ≠ 0 ∧ (∀ s, Λ s = G s * L s) ∧ AnalyticAt ℂ Λ 1 ∧
    (∀ s, Λ (2 - s) = Λ s) ∧ iteratedDeriv 2 Λ 1 ≠ 0 := by
  obtain ⟨Fr, M, κ, c, d, Gr, hMv, hcv, hM, hκ, hc, hd, hcont, hFE, hdec, hser, hGr, hGr0, hmatch⟩ :=
    E353_package_c
  obtain ⟨P, Gp, F, hfg, h0, hg, hk, he, hGp, hGp0, hm, hF, hcF, hFEF, hserF⟩ :=
    plus_pair_of_scaled_kernel Fr M κ c hM hκ (fun k => (((EnT41.EnQ 353).LFunction (k + 1) : ℤ) : ℝ))
      (EnT41.EnQ 353).toAffine.LSeries Gr hcont hFE hd hdec hser hGr hGr0 hmatch
  have hΛ : Differentiable ℂ P.Λ := fun s => P.differentiableAt_Λ (Or.inr h0) (Or.inr hg)
  obtain ⟨L, G, hL, hL1, hGa, hG1, hΛGL⟩ := split_LG (EnT41.EnQ 353) P.Λ Gp hΛ hGp (hGp0 1 (by norm_num))
    (fun s hs => hGp0 s (by linarith)) hm
  refine ⟨L, P.Λ, G, hL, hL1, hGa, hG1, hΛGL, hΛ.analyticAt 1, plus_FE P hfg h0 hg hk he, ?_⟩
  obtain ⟨hint, hd2⟩ := iteratedDeriv_two_Λ P h0 hg F hF hcF
  rw [hd2, logsq_half F hFEF hint]
  have hM0 : M = 3987488 := by rw [hMv]; norm_num
  have hcc : c = 2 * Real.pi / Real.sqrt 3987488 := by rw [hcv, hM0]
  obtain ⟨hc1, hc2⟩ := cb353
  rw [← hcc] at hc1 hc2
  have ha : ∀ k : ℕ, |(((EnT41.EnQ 353).LFunction (k + 1) : ℤ) : ℝ)| ≤ ((k : ℝ) + 1) ^ 2 := by
    intro k
    have h := E353_abs_le_sq (k + 1)
    have h' : |(((EnT41.EnQ 353).LFunction (k + 1) : ℤ) : ℝ)| ≤ (((k + 1 : ℕ) : ℤ) : ℝ) ^ 2 := by exact_mod_cast h
    simpa using h'
  have hpos := logsq_pos_of_cert F (fun k => (((EnT41.EnQ 353).LFunction (k + 1) : ℤ) : ℝ)) c hc ha
    (fun t ht => hserF t (by linarith)) 3499 500 (head353 c hc1 hc2) (tail353 c (by linarith))
  have h2 : (0 : ℝ) < 2 * ∫ t in Ioi (1 : ℝ), Real.log t ^ 2 * F t := by linarith
  exact_mod_cast h2.ne'

end B353

#print axioms B353.head353
#print axioms B353.tail353
#print axioms B353.E353_bridge
