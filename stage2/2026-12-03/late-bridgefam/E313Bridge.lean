import E41Analytic
/-! E41 BRIDGE, analytic core (sign +1): the E41 analytic package with its constants exposed and its normalizer
nonvanishing on Re s > 0; the sign-PLUS self-dual weight-2 pair; Λ entire with Λ(2 - s) = Λ(s);
Λ''(1) = 2 ∫_(1,∞) log² t · F t; and the meromorphic L / analytic G split Λ = G · L. -/
set_option maxHeartbeats 4000000
open HurwitzZeta Filter Asymptotics MeasureTheory Set
open scoped Topology

namespace B313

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

/-- |a_m(E_313)| ≤ m² (twist of 32a by the Jacobi symbol mod 313); copy of E41_abs_le_sq. -/
theorem E313_abs_le_sq (m : ℕ) : |(EnT41.EnQ 313).LFunction m| ≤ (m : ℤ) ^ 2 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  haveI : Fact (Nat.Prime 313) := ⟨by norm_num⟩
  have h := EnT41.En_coeff_match_chi 313 (by norm_num) m hm.ne'
  rw [EnT41.χn_eq_jacobiSym 313 m] at h
  change |(EnT41.EnQ 313).LFunction m| ≤ (m : ℤ) ^ 2
  rw [h, abs_mul]
  have hχ : |jacobiSym (m : ℤ) 313| ≤ 1 := by
    rcases jacobiSym.trichotomy (m : ℤ) 313 with h | h | h <;> simp [h]
  have := E32_abs_le_sq m
  calc |jacobiSym (m : ℤ) 313| * |E32Q.LFunction m| ≤ 1 * |E32Q.LFunction m| :=
        mul_le_mul_of_nonneg_right hχ (abs_nonneg _)
    _ ≤ (m : ℤ) ^ 2 := by linarith

/-- The E313 package, constants exposed: M = 2·1252², c = 2π/√M. -/
theorem E313_package_c : ∃ (Fr : ℝ → ℝ) (M κ c d : ℝ) (Gr : ℂ → ℂ),
      M = 2 * ((4 * 313 : ℕ) : ℝ) ^ 2 ∧ c = 2 * Real.pi / Real.sqrt M ∧
      0 < M ∧ κ ≠ 0 ∧ 0 < c ∧ 0 < d ∧ ContinuousOn Fr (Set.Ioi 0) ∧
      (∀ x : ℝ, 0 < x → Fr (1 / x) = (M * x ^ 2) * Fr (M * x)) ∧
      ((fun x => Fr x) =O[atTop] (fun x => Real.exp (-d * x))) ∧
      (∀ x : ℝ, 0 < x → Fr x = κ * ∑' k : ℕ, (((EnT41.EnQ 313).LFunction (k + 1) : ℤ) : ℝ) *
        Real.exp (-(c / Real.sqrt M * (k + 1) * x))) ∧
      Differentiable ℂ Gr ∧ (∀ s : ℂ, 0 < s.re → Gr s ≠ 0) ∧
      (∀ s : ℂ, 3 / 2 < s.re → mellin (fun x => (Fr x : ℂ)) s * Gr s = (EnT41.EnQ 313).toAffine.LSeries s) := by
  haveI : Fact (Nat.Prime 313) := ⟨by norm_num⟩
  have hW : ∀ m : ℕ, m ≠ 0 → (EnT41.EnQ 313).LFunction m = jacobiSym (m : ℤ) 313 * E32Q.LFunction m := by
    intro m hm
    rw [← EnT41.χn_eq_jacobiSym 313 m]
    exact EnT41.En_coeff_match_chi 313 (by norm_num) m hm
  have hE : ∀ m : ℕ, E32Q.LFunction m = hcE m := fun m => E32_LFunction_eq_hc m
  exact package_c 313 ⟨by norm_num, by norm_num⟩ (EnT41.EnQ 313) E32Q hW hE E313_abs_le_sq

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

end B313

#print axioms B313.E313_package_c
#print axioms B313.plus_pair_of_scaled_kernel
#print axioms B313.iteratedDeriv_two_Λ
#print axioms B313.logsq_half
#print axioms B313.split_LG

/-! ### The second-moment weights w2(b) = ∫_(1,∞) log² t · e^{-bt}: integrability, upper and lower bounds. -/
namespace B313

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

end B313

#print axioms B313.w2_U
#print axioms B313.w2_L
#print axioms B313.logsq_pos_of_cert

/-! ### E313 numeric certificate: Λ''(1)/2 = ∫_(1,∞) log² t · F t ≥ 1000 > 0 (head K = 2599, staircase w(0) ≥ 6548,
closed-form tail < 1000). Coefficients a_m = (m/313)·a_m(32a) checked by `decide +kernel`. -/
set_option maxRecDepth 400000
set_option synthInstance.maxSize 1000000
set_option synthInstance.maxHeartbeats 0
namespace B313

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

def chiT313 : List ℤ := [0, 1, 1, 1, 1, -1, 1, -1, 1, 1, -1, 1, 1, 1, -1, -1, 1, -1, 1, 1, -1, -1, 1, -1, 1, 1, 1, 1, -1, 1, -1, -1, 1, 1, -1, 1, 1, -1, 1, 1, -1, -1, -1, -1, 1, -1, -1, -1, 1, 1, 1, -1, 1, -1, 1, -1, -1, 1, 1, -1, -1, -1, -1, -1, 1, -1, 1, -1, -1, -1, 1, 1, 1, -1, -1, 1, 1, -1, 1, 1, -1, 1, -1, 1, -1, 1, -1, 1, 1, -1, -1, -1, -1, -1, -1, -1, 1, 1, 1, 1, 1, -1, -1, 1, 1, 1, -1, 1, 1, -1, -1, -1, -1, 1, 1, 1, 1, 1, -1, 1, -1, 1, -1, -1, -1, -1, -1, -1, 1, -1, -1, -1, 1, -1, -1, -1, -1, 1, -1, 1, 1, -1, 1, 1, 1, -1, -1, 1, -1, -1, 1, 1, 1, -1, -1, 1, 1, 1, 1, -1, -1, 1, 1, 1, -1, -1, 1, -1, -1, 1, 1, 1, -1, 1, 1, -1, 1, -1, -1, -1, -1, 1, -1, -1, -1, 1, -1, -1, -1, -1, -1, -1, 1, -1, 1, -1, 1, 1, 1, 1, 1, -1, -1, -1, -1, 1, 1, -1, 1, 1, 1, -1, -1, 1, 1, 1, 1, 1, -1, -1, -1, -1, -1, -1, -1, 1, 1, -1, 1, -1, 1, -1, 1, -1, 1, 1, -1, 1, 1, -1, -1, 1, 1, 1, -1, -1, -1, 1, -1, 1, -1, -1, -1, -1, -1, 1, 1, -1, -1, 1, -1, 1, -1, 1, 1, 1, -1, -1, -1, 1, -1, -1, -1, -1, 1, 1, -1, 1, 1, -1, 1, 1, -1, -1, 1, -1, 1, 1, 1, 1, -1, 1, -1, -1, 1, 1, -1, 1, -1, -1, 1, 1, 1, -1, 1, 1, -1, 1, -1, 1, 1, 1, 1]
def chi313 (m : ℕ) : ℤ := chiT313.getD (m % 313) 0
def cF313 (m : ℕ) : ℤ := chi313 m * hcS m (Nat.sqrt m)

theorem jac313 (m : ℕ) : jacobiSym (m : ℤ) 313 = chi313 m := by
  rw [jacobiSym.mod_left]
  have e : ((m : ℤ) % ((313 : ℕ) : ℤ)) = ((m % 313 : ℕ) : ℤ) := by omega
  have e2 : chi313 m = chi313 (m % 313) := by simp only [chi313, Nat.mod_mod]
  rw [e, e2]
  have hr := Nat.mod_lt m (by norm_num : 313 > 0)
  generalize m % 313 = r at hr ⊢
  interval_cases r <;> norm_num [chi313, chiT313]

theorem aval313 (m : ℕ) (hm : m ≠ 0) : (EnT41.EnQ 313).LFunction m = cF313 m := by
  haveI : Fact (Nat.Prime 313) := ⟨by norm_num⟩
  have h : (EnT41.EnQ 313).LFunction m = jacobiSym (m : ℤ) 313 * E32Q.LFunction m := by
    rw [← EnT41.χn_eq_jacobiSym 313 m]
    exact EnT41.En_coeff_match_chi 313 (by norm_num) m hm
  rw [h, E32_LFunction_eq_hc, jac313, hc_fast, hcF_eq_hcS]
  rfl

theorem cv313_1 : cF313 1 = 1 := by decide +kernel
theorem cv313_9 : cF313 9 = -3 := by decide +kernel
theorem cv313_17 : cF313 17 = -2 := by decide +kernel
theorem cv313_25 : cF313 25 = -1 := by decide +kernel
theorem cv313_29 : cF313 29 = -10 := by decide +kernel
theorem cv313_41 : cF313 41 = -10 := by decide +kernel
theorem cv313_45 : cF313 45 = -6 := by decide +kernel
theorem cv313_49 : cF313 49 = -7 := by decide +kernel
theorem cv313_53 : cF313 53 = -14 := by decide +kernel
theorem cv313_85 : cF313 85 = -4 := by decide +kernel
theorem cv313_89 : cF313 89 = -10 := by decide +kernel
theorem cv313_109 : cF313 109 = -6 := by decide +kernel
theorem cv313_113 : cF313 113 = -14 := by decide +kernel
theorem cv313_117 : cF313 117 = -18 := by decide +kernel
theorem cv313_121 : cF313 121 = -11 := by decide +kernel
theorem cv313_125 : cF313 125 = -12 := by decide +kernel
theorem cv313_137 : cF313 137 = -22 := by decide +kernel
theorem cv313_145 : cF313 145 = -20 := by decide +kernel
theorem cv313_149 : cF313 149 = -14 := by decide +kernel
theorem cv313_173 : cF313 173 = -26 := by decide +kernel
theorem cv313_181 : cF313 181 = -18 := by decide +kernel
theorem cv313_197 : cF313 197 = -2 := by decide +kernel
theorem cv313_205 : cF313 205 = -20 := by decide +kernel
theorem cv313_221 : cF313 221 = -12 := by decide +kernel
theorem cv313_229 : cF313 229 = -30 := by decide +kernel
theorem cv313_233 : cF313 233 = -26 := by decide +kernel
theorem cv313_241 : cF313 241 = -30 := by decide +kernel
theorem cv313_245 : cF313 245 = -14 := by decide +kernel
theorem cv313_257 : cF313 257 = -2 := by decide +kernel
theorem cv313_265 : cF313 265 = -28 := by decide +kernel
theorem cv313_269 : cF313 269 = -26 := by decide +kernel
theorem cv313_277 : cF313 277 = -18 := by decide +kernel
theorem cv313_289 : cF313 289 = -13 := by decide +kernel
theorem cv313_325 : cF313 325 = -6 := by decide +kernel
theorem cv313_333 : cF313 333 = -6 := by decide +kernel
theorem cv313_349 : cF313 349 = -10 := by decide +kernel
theorem cv313_353 : cF313 353 = -34 := by decide +kernel
theorem cv313_361 : cF313 361 = -19 := by decide +kernel
theorem cv313_373 : cF313 373 = -14 := by decide +kernel
theorem cv313_377 : cF313 377 = -60 := by decide +kernel
theorem cv313_389 : cF313 389 = -34 := by decide +kernel
theorem cv313_397 : cF313 397 = -38 := by decide +kernel
theorem cv313_409 : cF313 409 = -6 := by decide +kernel
theorem cv313_433 : cF313 433 = -34 := by decide +kernel
theorem cv313_445 : cF313 445 = -20 := by decide +kernel
theorem cv313_461 : cF313 461 = -38 := by decide +kernel
theorem cv313_509 : cF313 509 = -10 := by decide +kernel
theorem cv313_521 : cF313 521 = -22 := by decide +kernel
theorem cv313_529 : cF313 529 = -23 := by decide +kernel
theorem cv313_533 : cF313 533 = -60 := by decide +kernel
theorem cv313_541 : cF313 541 = -42 := by decide +kernel
theorem cv313_545 : cF313 545 = -12 := by decide +kernel
theorem cv313_549 : cF313 549 = -30 := by decide +kernel
theorem cv313_557 : cF313 557 = -38 := by decide +kernel
theorem cv313_565 : cF313 565 = -28 := by decide +kernel
theorem cv313_585 : cF313 585 = -36 := by decide +kernel
theorem cv313_593 : cF313 593 = -46 := by decide +kernel
theorem cv313_605 : cF313 605 = -22 := by decide +kernel
theorem cv313_613 : cF313 613 = -34 := by decide +kernel
theorem cv313_617 : cF313 617 = -38 := by decide +kernel
theorem cv313_625 : cF313 625 = -19 := by decide +kernel
theorem cv313_629 : cF313 629 = -4 := by decide +kernel
theorem cv313_637 : cF313 637 = -42 := by decide +kernel
theorem cv313_641 : cF313 641 = -50 := by decide +kernel
theorem cv313_653 : cF313 653 = -26 := by decide +kernel
theorem cv313_657 : cF313 657 = -18 := by decide +kernel
theorem cv313_661 : cF313 661 = -50 := by decide +kernel
theorem cv313_685 : cF313 685 = -44 := by decide +kernel
theorem cv313_689 : cF313 689 = -84 := by decide +kernel
theorem cv313_701 : cF313 701 = -10 := by decide +kernel
theorem cv313_729 : cF313 729 = -27 := by decide +kernel
theorem cv313_745 : cF313 745 = -28 := by decide +kernel
theorem cv313_773 : cF313 773 = -34 := by decide +kernel
theorem cv313_809 : cF313 809 = -10 := by decide +kernel
theorem cv313_829 : cF313 829 = -54 := by decide +kernel
theorem cv313_853 : cF313 853 = -46 := by decide +kernel
theorem cv313_857 : cF313 857 = -58 := by decide +kernel
theorem cv313_865 : cF313 865 = -52 := by decide +kernel
theorem cv313_873 : cF313 873 = -54 := by decide +kernel
theorem cv313_905 : cF313 905 = -36 := by decide +kernel
theorem cv313_909 : cF313 909 = -6 := by decide +kernel
theorem cv313_925 : cF313 925 = -2 := by decide +kernel
theorem cv313_937 : cF313 937 = -38 := by decide +kernel
theorem cv313_941 : cF313 941 = -58 := by decide +kernel
theorem cv313_953 : cF313 953 = -26 := by decide +kernel
theorem cv313_961 : cF313 961 = -31 := by decide +kernel
theorem cv313_977 : cF313 977 = -62 := by decide +kernel
theorem cv313_985 : cF313 985 = -4 := by decide +kernel
theorem cv313_1009 : cF313 1009 = -30 := by decide +kernel
theorem cv313_1013 : cF313 1013 = -46 := by decide +kernel
theorem cv313_1021 : cF313 1021 = -22 := by decide +kernel
theorem cv313_1037 : cF313 1037 = -20 := by decide +kernel
theorem cv313_1049 : cF313 1049 = -10 := by decide +kernel
theorem cv313_1061 : cF313 1061 = -62 := by decide +kernel
theorem cv313_1073 : cF313 1073 = -20 := by decide +kernel
theorem cv313_1105 : cF313 1105 = -24 := by decide +kernel
theorem cv313_1109 : cF313 1109 = -50 := by decide +kernel
theorem cv313_1145 : cF313 1145 = -60 := by decide +kernel
theorem cv313_1157 : cF313 1157 = -60 := by decide +kernel
theorem cv313_1165 : cF313 1165 = -52 := by decide +kernel
theorem cv313_1181 : cF313 1181 = -10 := by decide +kernel
theorem cv313_1193 : cF313 1193 = -26 := by decide +kernel
theorem cv313_1201 : cF313 1201 = -50 := by decide +kernel
theorem cv313_1205 : cF313 1205 = -60 := by decide +kernel
theorem cv313_1217 : cF313 1217 = -62 := by decide +kernel
theorem cv313_1229 : cF313 1229 = -70 := by decide +kernel
theorem cv313_1241 : cF313 1241 = -12 := by decide +kernel
theorem cv313_1249 : cF313 1249 = -30 := by decide +kernel
theorem cv313_1285 : cF313 1285 = -4 := by decide +kernel
theorem cv313_1297 : cF313 1297 = -2 := by decide +kernel
theorem cv313_1301 : cF313 1301 = -50 := by decide +kernel
theorem cv313_1321 : cF313 1321 = -10 := by decide +kernel
theorem cv313_1345 : cF313 1345 = -52 := by decide +kernel
theorem cv313_1369 : cF313 1369 = -33 := by decide +kernel
theorem cv313_1373 : cF313 1373 = -74 := by decide +kernel
theorem cv313_1377 : cF313 1377 = -18 := by decide +kernel
theorem cv313_1381 : cF313 1381 = -30 := by decide +kernel
theorem cv313_1385 : cF313 1385 = -36 := by decide +kernel
theorem cv313_1413 : cF313 1413 = -66 := by decide +kernel
theorem cv313_1417 : cF313 1417 = -36 := by decide +kernel
theorem cv313_1429 : cF313 1429 = -46 := by decide +kernel
theorem cv313_1445 : cF313 1445 = -26 := by decide +kernel
theorem cv313_1453 : cF313 1453 = -6 := by decide +kernel
theorem cv313_1469 : cF313 1469 = -84 := by decide +kernel
theorem cv313_1517 : cF313 1517 = -20 := by decide +kernel
theorem cv313_1521 : cF313 1521 = -69 := by decide +kernel
theorem cv313_1525 : cF313 1525 = -10 := by decide +kernel
theorem cv313_1553 : cF313 1553 = -46 := by decide +kernel
theorem cv313_1573 : cF313 1573 = -66 := by decide +kernel
theorem cv313_1597 : cF313 1597 = -42 := by decide +kernel
theorem cv313_1609 : cF313 1609 = -6 := by decide +kernel
theorem cv313_1613 : cF313 1613 = -26 := by decide +kernel
theorem cv313_1621 : cF313 1621 = -78 := by decide +kernel
theorem cv313_1625 : cF313 1625 = -72 := by decide +kernel
theorem cv313_1649 : cF313 1649 = -36 := by decide +kernel
theorem cv313_1665 : cF313 1665 = -12 := by decide +kernel
theorem cv313_1693 : cF313 1693 = -74 := by decide +kernel
theorem cv313_1717 : cF313 1717 = -4 := by decide +kernel
theorem cv313_1721 : cF313 1721 = -22 := by decide +kernel
theorem cv313_1737 : cF313 1737 = -42 := by decide +kernel
theorem cv313_1741 : cF313 1741 = -58 := by decide +kernel
theorem cv313_1745 : cF313 1745 = -20 := by decide +kernel
theorem cv313_1765 : cF313 1765 = -68 := by decide +kernel
theorem cv313_1769 : cF313 1769 = -100 := by decide +kernel
theorem cv313_1781 : cF313 1781 = -132 := by decide +kernel
theorem cv313_1805 : cF313 1805 = -38 := by decide +kernel
theorem cv313_1813 : cF313 1813 = -14 := by decide +kernel
theorem cv313_1825 : cF313 1825 = -6 := by decide +kernel
theorem cv313_1849 : cF313 1849 = -43 := by decide +kernel
theorem cv313_1861 : cF313 1861 = -62 := by decide +kernel
theorem cv313_1865 : cF313 1865 = -28 := by decide +kernel
theorem cv313_1873 : cF313 1873 = -66 := by decide +kernel
theorem cv313_1877 : cF313 1877 = -82 := by decide +kernel
theorem cv313_1885 : cF313 1885 = -120 := by decide +kernel
theorem cv313_1901 : cF313 1901 = -70 := by decide +kernel
theorem cv313_1913 : cF313 1913 = -86 := by decide +kernel
theorem cv313_1937 : cF313 1937 = -84 := by decide +kernel
theorem cv313_1945 : cF313 1945 = -68 := by decide +kernel
theorem cv313_1961 : cF313 1961 = -28 := by decide +kernel
theorem cv313_1973 : cF313 1973 = -46 := by decide +kernel
theorem cv313_1985 : cF313 1985 = -76 := by decide +kernel
theorem cv313_1993 : cF313 1993 = -86 := by decide +kernel
theorem cv313_1997 : cF313 1997 = -58 := by decide +kernel
theorem cv313_2025 : cF313 2025 = -9 := by decide +kernel
theorem cv313_2029 : cF313 2029 = -90 := by decide +kernel
theorem cv313_2045 : cF313 2045 = -12 := by decide +kernel
theorem cv313_2081 : cF313 2081 = -82 := by decide +kernel
theorem cv313_2089 : cF313 2089 = -90 := by decide +kernel
theorem cv313_2117 : cF313 2117 = -60 := by decide +kernel
theorem cv313_2141 : cF313 2141 = -10 := by decide +kernel
theorem cv313_2165 : cF313 2165 = -68 := by decide +kernel
theorem cv313_2209 : cF313 2209 = -47 := by decide +kernel
theorem cv313_2237 : cF313 2237 = -22 := by decide +kernel
theorem cv313_2249 : cF313 2249 = -156 := by decide +kernel
theorem cv313_2269 : cF313 2269 = -74 := by decide +kernel
theorem cv313_2281 : cF313 2281 = -90 := by decide +kernel
theorem cv313_2293 : cF313 2293 = -46 := by decide +kernel
theorem cv313_2305 : cF313 2305 = -76 := by decide +kernel
theorem cv313_2309 : cF313 2309 = -94 := by decide +kernel
theorem cv313_2349 : cF313 2349 = -90 := by decide +kernel
theorem cv313_2353 : cF313 2353 = -108 := by decide +kernel
theorem cv313_2357 : cF313 2357 = -82 := by decide +kernel
theorem cv313_2377 : cF313 2377 = -42 := by decide +kernel
theorem cv313_2381 : cF313 2381 = -70 := by decide +kernel
theorem cv313_2389 : cF313 2389 = -50 := by decide +kernel
theorem cv313_2393 : cF313 2393 = -74 := by decide +kernel
theorem cv313_2425 : cF313 2425 = -18 := by decide +kernel
theorem cv313_2441 : cF313 2441 = -58 := by decide +kernel
theorem cv313_2473 : cF313 2473 = -26 := by decide +kernel
theorem cv313_2501 : cF313 2501 = -100 := by decide +kernel
theorem cv313_2525 : cF313 2525 = -2 := by decide +kernel
theorem cv313_2529 : cF313 2529 = -30 := by decide +kernel
theorem cv313_2545 : cF313 2545 = -20 := by decide +kernel
theorem cv313_2549 : cF313 2549 = -14 := by decide +kernel
theorem cv313_2561 : cF313 2561 = -12 := by decide +kernel
theorem cv313_2593 : cF313 2593 = -34 := by decide +kernel
theorem cv313 : cF313 1 = 1 ∧ cF313 9 = -3 ∧ cF313 17 = -2 ∧ cF313 25 = -1 ∧ cF313 29 = -10 ∧ cF313 41 = -10 ∧ cF313 45 = -6 ∧ cF313 49 = -7 ∧ cF313 53 = -14 ∧ cF313 85 = -4 ∧ cF313 89 = -10 ∧ cF313 109 = -6 ∧ cF313 113 = -14 ∧ cF313 117 = -18 ∧ cF313 121 = -11 ∧ cF313 125 = -12 ∧ cF313 137 = -22 ∧ cF313 145 = -20 ∧ cF313 149 = -14 ∧ cF313 173 = -26 ∧ cF313 181 = -18 ∧ cF313 197 = -2 ∧ cF313 205 = -20 ∧ cF313 221 = -12 ∧ cF313 229 = -30 ∧ cF313 233 = -26 ∧ cF313 241 = -30 ∧ cF313 245 = -14 ∧ cF313 257 = -2 ∧ cF313 265 = -28 ∧ cF313 269 = -26 ∧ cF313 277 = -18 ∧ cF313 289 = -13 ∧ cF313 325 = -6 ∧ cF313 333 = -6 ∧ cF313 349 = -10 ∧ cF313 353 = -34 ∧ cF313 361 = -19 ∧ cF313 373 = -14 ∧ cF313 377 = -60 ∧ cF313 389 = -34 ∧ cF313 397 = -38 ∧ cF313 409 = -6 ∧ cF313 433 = -34 ∧ cF313 445 = -20 ∧ cF313 461 = -38 ∧ cF313 509 = -10 ∧ cF313 521 = -22 ∧ cF313 529 = -23 ∧ cF313 533 = -60 ∧ cF313 541 = -42 ∧ cF313 545 = -12 ∧ cF313 549 = -30 ∧ cF313 557 = -38 ∧ cF313 565 = -28 ∧ cF313 585 = -36 ∧ cF313 593 = -46 ∧ cF313 605 = -22 ∧ cF313 613 = -34 ∧ cF313 617 = -38 ∧ cF313 625 = -19 ∧ cF313 629 = -4 ∧ cF313 637 = -42 ∧ cF313 641 = -50 ∧ cF313 653 = -26 ∧ cF313 657 = -18 ∧ cF313 661 = -50 ∧ cF313 685 = -44 ∧ cF313 689 = -84 ∧ cF313 701 = -10 ∧ cF313 729 = -27 ∧ cF313 745 = -28 ∧ cF313 773 = -34 ∧ cF313 809 = -10 ∧ cF313 829 = -54 ∧ cF313 853 = -46 ∧ cF313 857 = -58 ∧ cF313 865 = -52 ∧ cF313 873 = -54 ∧ cF313 905 = -36 ∧ cF313 909 = -6 ∧ cF313 925 = -2 ∧ cF313 937 = -38 ∧ cF313 941 = -58 ∧ cF313 953 = -26 ∧ cF313 961 = -31 ∧ cF313 977 = -62 ∧ cF313 985 = -4 ∧ cF313 1009 = -30 ∧ cF313 1013 = -46 ∧ cF313 1021 = -22 ∧ cF313 1037 = -20 ∧ cF313 1049 = -10 ∧ cF313 1061 = -62 ∧ cF313 1073 = -20 ∧ cF313 1105 = -24 ∧ cF313 1109 = -50 ∧ cF313 1145 = -60 ∧ cF313 1157 = -60 ∧ cF313 1165 = -52 ∧ cF313 1181 = -10 ∧ cF313 1193 = -26 ∧ cF313 1201 = -50 ∧ cF313 1205 = -60 ∧ cF313 1217 = -62 ∧ cF313 1229 = -70 ∧ cF313 1241 = -12 ∧ cF313 1249 = -30 ∧ cF313 1285 = -4 ∧ cF313 1297 = -2 ∧ cF313 1301 = -50 ∧ cF313 1321 = -10 ∧ cF313 1345 = -52 ∧ cF313 1369 = -33 ∧ cF313 1373 = -74 ∧ cF313 1377 = -18 ∧ cF313 1381 = -30 ∧ cF313 1385 = -36 ∧ cF313 1413 = -66 ∧ cF313 1417 = -36 ∧ cF313 1429 = -46 ∧ cF313 1445 = -26 ∧ cF313 1453 = -6 ∧ cF313 1469 = -84 ∧ cF313 1517 = -20 ∧ cF313 1521 = -69 ∧ cF313 1525 = -10 ∧ cF313 1553 = -46 ∧ cF313 1573 = -66 ∧ cF313 1597 = -42 ∧ cF313 1609 = -6 ∧ cF313 1613 = -26 ∧ cF313 1621 = -78 ∧ cF313 1625 = -72 ∧ cF313 1649 = -36 ∧ cF313 1665 = -12 ∧ cF313 1693 = -74 ∧ cF313 1717 = -4 ∧ cF313 1721 = -22 ∧ cF313 1737 = -42 ∧ cF313 1741 = -58 ∧ cF313 1745 = -20 ∧ cF313 1765 = -68 ∧ cF313 1769 = -100 ∧ cF313 1781 = -132 ∧ cF313 1805 = -38 ∧ cF313 1813 = -14 ∧ cF313 1825 = -6 ∧ cF313 1849 = -43 ∧ cF313 1861 = -62 ∧ cF313 1865 = -28 ∧ cF313 1873 = -66 ∧ cF313 1877 = -82 ∧ cF313 1885 = -120 ∧ cF313 1901 = -70 ∧ cF313 1913 = -86 ∧ cF313 1937 = -84 ∧ cF313 1945 = -68 ∧ cF313 1961 = -28 ∧ cF313 1973 = -46 ∧ cF313 1985 = -76 ∧ cF313 1993 = -86 ∧ cF313 1997 = -58 ∧ cF313 2025 = -9 ∧ cF313 2029 = -90 ∧ cF313 2045 = -12 ∧ cF313 2081 = -82 ∧ cF313 2089 = -90 ∧ cF313 2117 = -60 ∧ cF313 2141 = -10 ∧ cF313 2165 = -68 ∧ cF313 2209 = -47 ∧ cF313 2237 = -22 ∧ cF313 2249 = -156 ∧ cF313 2269 = -74 ∧ cF313 2281 = -90 ∧ cF313 2293 = -46 ∧ cF313 2305 = -76 ∧ cF313 2309 = -94 ∧ cF313 2349 = -90 ∧ cF313 2353 = -108 ∧ cF313 2357 = -82 ∧ cF313 2377 = -42 ∧ cF313 2381 = -70 ∧ cF313 2389 = -50 ∧ cF313 2393 = -74 ∧ cF313 2425 = -18 ∧ cF313 2441 = -58 ∧ cF313 2473 = -26 ∧ cF313 2501 = -100 ∧ cF313 2525 = -2 ∧ cF313 2529 = -30 ∧ cF313 2545 = -20 ∧ cF313 2549 = -14 ∧ cF313 2561 = -12 ∧ cF313 2593 = -34 :=
  ⟨cv313_1, cv313_9, cv313_17, cv313_25, cv313_29, cv313_41, cv313_45, cv313_49, cv313_53, cv313_85, cv313_89, cv313_109, cv313_113, cv313_117, cv313_121, cv313_125, cv313_137, cv313_145, cv313_149, cv313_173, cv313_181, cv313_197, cv313_205, cv313_221, cv313_229, cv313_233, cv313_241, cv313_245, cv313_257, cv313_265, cv313_269, cv313_277, cv313_289, cv313_325, cv313_333, cv313_349, cv313_353, cv313_361, cv313_373, cv313_377, cv313_389, cv313_397, cv313_409, cv313_433, cv313_445, cv313_461, cv313_509, cv313_521, cv313_529, cv313_533, cv313_541, cv313_545, cv313_549, cv313_557, cv313_565, cv313_585, cv313_593, cv313_605, cv313_613, cv313_617, cv313_625, cv313_629, cv313_637, cv313_641, cv313_653, cv313_657, cv313_661, cv313_685, cv313_689, cv313_701, cv313_729, cv313_745, cv313_773, cv313_809, cv313_829, cv313_853, cv313_857, cv313_865, cv313_873, cv313_905, cv313_909, cv313_925, cv313_937, cv313_941, cv313_953, cv313_961, cv313_977, cv313_985, cv313_1009, cv313_1013, cv313_1021, cv313_1037, cv313_1049, cv313_1061, cv313_1073, cv313_1105, cv313_1109, cv313_1145, cv313_1157, cv313_1165, cv313_1181, cv313_1193, cv313_1201, cv313_1205, cv313_1217, cv313_1229, cv313_1241, cv313_1249, cv313_1285, cv313_1297, cv313_1301, cv313_1321, cv313_1345, cv313_1369, cv313_1373, cv313_1377, cv313_1381, cv313_1385, cv313_1413, cv313_1417, cv313_1429, cv313_1445, cv313_1453, cv313_1469, cv313_1517, cv313_1521, cv313_1525, cv313_1553, cv313_1573, cv313_1597, cv313_1609, cv313_1613, cv313_1621, cv313_1625, cv313_1649, cv313_1665, cv313_1693, cv313_1717, cv313_1721, cv313_1737, cv313_1741, cv313_1745, cv313_1765, cv313_1769, cv313_1781, cv313_1805, cv313_1813, cv313_1825, cv313_1849, cv313_1861, cv313_1865, cv313_1873, cv313_1877, cv313_1885, cv313_1901, cv313_1913, cv313_1937, cv313_1945, cv313_1961, cv313_1973, cv313_1985, cv313_1993, cv313_1997, cv313_2025, cv313_2029, cv313_2045, cv313_2081, cv313_2089, cv313_2117, cv313_2141, cv313_2165, cv313_2209, cv313_2237, cv313_2249, cv313_2269, cv313_2281, cv313_2293, cv313_2305, cv313_2309, cv313_2349, cv313_2353, cv313_2357, cv313_2377, cv313_2381, cv313_2389, cv313_2393, cv313_2425, cv313_2441, cv313_2473, cv313_2501, cv313_2525, cv313_2529, cv313_2545, cv313_2549, cv313_2561, cv313_2593⟩
def spec313 : List ℕ := [9, 17, 25, 29, 41, 45, 49, 53, 85, 89, 109, 113, 117, 121, 125, 137, 145, 149, 173, 181, 197, 205, 221, 229, 233, 241, 245, 257, 265, 269, 277, 289, 325, 333, 349, 353, 361, 373, 377, 389, 397, 409, 433, 445, 461, 509, 521, 529, 533, 541, 545, 549, 557, 565, 585, 593, 605, 613, 617, 625, 629, 637, 641, 653, 657, 661, 685, 689, 701, 729, 745, 773, 809, 829, 853, 857, 865, 873, 905, 909, 925, 937, 941, 953, 961, 977, 985, 1009, 1013, 1021, 1037, 1049, 1061, 1073, 1105, 1109, 1145, 1157, 1165, 1181, 1193, 1201, 1205, 1217, 1229, 1241, 1249, 1285, 1297, 1301, 1321, 1345, 1369, 1373, 1377, 1381, 1385, 1413, 1417, 1429, 1445, 1453, 1469, 1517, 1521, 1525, 1553, 1573, 1597, 1609, 1613, 1621, 1625, 1649, 1665, 1693, 1717, 1721, 1737, 1741, 1745, 1765, 1769, 1781, 1805, 1813, 1825, 1849, 1861, 1865, 1873, 1877, 1885, 1901, 1913, 1937, 1945, 1961, 1973, 1985, 1993, 1997, 2025, 2029, 2045, 2081, 2089, 2117, 2141, 2165, 2209, 2237, 2249, 2269, 2281, 2293, 2305, 2309, 2349, 2353, 2357, 2377, 2381, 2389, 2393, 2425, 2441, 2473, 2501, 2525, 2529, 2545, 2549, 2561, 2593]
theorem cnC313_0 : (List.range' 0 25).all (fun m => spec313.contains m || decide (0 ≤ cF313 m)) = true := by
  decide +kernel
theorem cnC313_1 : (List.range' 25 25).all (fun m => spec313.contains m || decide (0 ≤ cF313 m)) = true := by
  decide +kernel
theorem cnC313_2 : (List.range' 50 25).all (fun m => spec313.contains m || decide (0 ≤ cF313 m)) = true := by
  decide +kernel
theorem cnC313_3 : (List.range' 75 25).all (fun m => spec313.contains m || decide (0 ≤ cF313 m)) = true := by
  decide +kernel
theorem cnC313_4 : (List.range' 100 25).all (fun m => spec313.contains m || decide (0 ≤ cF313 m)) = true := by
  decide +kernel
theorem cnC313_5 : (List.range' 125 25).all (fun m => spec313.contains m || decide (0 ≤ cF313 m)) = true := by
  decide +kernel
theorem cnC313_6 : (List.range' 150 25).all (fun m => spec313.contains m || decide (0 ≤ cF313 m)) = true := by
  decide +kernel
theorem cnC313_7 : (List.range' 175 25).all (fun m => spec313.contains m || decide (0 ≤ cF313 m)) = true := by
  decide +kernel
theorem cnC313_8 : (List.range' 200 25).all (fun m => spec313.contains m || decide (0 ≤ cF313 m)) = true := by
  decide +kernel
theorem cnC313_9 : (List.range' 225 25).all (fun m => spec313.contains m || decide (0 ≤ cF313 m)) = true := by
  decide +kernel
theorem cnC313_10 : (List.range' 250 25).all (fun m => spec313.contains m || decide (0 ≤ cF313 m)) = true := by
  decide +kernel
theorem cnC313_11 : (List.range' 275 25).all (fun m => spec313.contains m || decide (0 ≤ cF313 m)) = true := by
  decide +kernel
theorem cnC313_12 : (List.range' 300 25).all (fun m => spec313.contains m || decide (0 ≤ cF313 m)) = true := by
  decide +kernel
theorem cnC313_13 : (List.range' 325 25).all (fun m => spec313.contains m || decide (0 ≤ cF313 m)) = true := by
  decide +kernel
theorem cnC313_14 : (List.range' 350 25).all (fun m => spec313.contains m || decide (0 ≤ cF313 m)) = true := by
  decide +kernel
theorem cnC313_15 : (List.range' 375 25).all (fun m => spec313.contains m || decide (0 ≤ cF313 m)) = true := by
  decide +kernel
theorem cnC313_16 : (List.range' 400 25).all (fun m => spec313.contains m || decide (0 ≤ cF313 m)) = true := by
  decide +kernel
theorem cnC313_17 : (List.range' 425 25).all (fun m => spec313.contains m || decide (0 ≤ cF313 m)) = true := by
  decide +kernel
theorem cnC313_18 : (List.range' 450 25).all (fun m => spec313.contains m || decide (0 ≤ cF313 m)) = true := by
  decide +kernel
theorem cnC313_19 : (List.range' 475 25).all (fun m => spec313.contains m || decide (0 ≤ cF313 m)) = true := by
  decide +kernel
theorem cnC313_20 : (List.range' 500 25).all (fun m => spec313.contains m || decide (0 ≤ cF313 m)) = true := by
  decide +kernel
theorem cnC313_21 : (List.range' 525 25).all (fun m => spec313.contains m || decide (0 ≤ cF313 m)) = true := by
  decide +kernel
theorem cnC313_22 : (List.range' 550 25).all (fun m => spec313.contains m || decide (0 ≤ cF313 m)) = true := by
  decide +kernel
theorem cnC313_23 : (List.range' 575 25).all (fun m => spec313.contains m || decide (0 ≤ cF313 m)) = true := by
  decide +kernel
theorem cnC313_24 : (List.range' 600 25).all (fun m => spec313.contains m || decide (0 ≤ cF313 m)) = true := by
  decide +kernel
theorem cnC313_25 : (List.range' 625 25).all (fun m => spec313.contains m || decide (0 ≤ cF313 m)) = true := by
  decide +kernel
theorem cnC313_26 : (List.range' 650 25).all (fun m => spec313.contains m || decide (0 ≤ cF313 m)) = true := by
  decide +kernel
theorem cnC313_27 : (List.range' 675 25).all (fun m => spec313.contains m || decide (0 ≤ cF313 m)) = true := by
  decide +kernel
theorem cnC313_28 : (List.range' 700 25).all (fun m => spec313.contains m || decide (0 ≤ cF313 m)) = true := by
  decide +kernel
theorem cnC313_29 : (List.range' 725 25).all (fun m => spec313.contains m || decide (0 ≤ cF313 m)) = true := by
  decide +kernel
theorem cnC313_30 : (List.range' 750 25).all (fun m => spec313.contains m || decide (0 ≤ cF313 m)) = true := by
  decide +kernel
theorem cnC313_31 : (List.range' 775 25).all (fun m => spec313.contains m || decide (0 ≤ cF313 m)) = true := by
  decide +kernel
theorem cnC313_32 : (List.range' 800 25).all (fun m => spec313.contains m || decide (0 ≤ cF313 m)) = true := by
  decide +kernel
theorem cnC313_33 : (List.range' 825 25).all (fun m => spec313.contains m || decide (0 ≤ cF313 m)) = true := by
  decide +kernel
theorem cnC313_34 : (List.range' 850 25).all (fun m => spec313.contains m || decide (0 ≤ cF313 m)) = true := by
  decide +kernel
theorem cnC313_35 : (List.range' 875 25).all (fun m => spec313.contains m || decide (0 ≤ cF313 m)) = true := by
  decide +kernel
theorem cnC313_36 : (List.range' 900 25).all (fun m => spec313.contains m || decide (0 ≤ cF313 m)) = true := by
  decide +kernel
theorem cnC313_37 : (List.range' 925 25).all (fun m => spec313.contains m || decide (0 ≤ cF313 m)) = true := by
  decide +kernel
theorem cnC313_38 : (List.range' 950 25).all (fun m => spec313.contains m || decide (0 ≤ cF313 m)) = true := by
  decide +kernel
theorem cnC313_39 : (List.range' 975 25).all (fun m => spec313.contains m || decide (0 ≤ cF313 m)) = true := by
  decide +kernel
theorem cnC313_40 : (List.range' 1000 25).all (fun m => spec313.contains m || decide (0 ≤ cF313 m)) = true := by
  decide +kernel
theorem cnC313_41 : (List.range' 1025 25).all (fun m => spec313.contains m || decide (0 ≤ cF313 m)) = true := by
  decide +kernel
theorem cnC313_42 : (List.range' 1050 25).all (fun m => spec313.contains m || decide (0 ≤ cF313 m)) = true := by
  decide +kernel
theorem cnC313_43 : (List.range' 1075 25).all (fun m => spec313.contains m || decide (0 ≤ cF313 m)) = true := by
  decide +kernel
theorem cnC313_44 : (List.range' 1100 25).all (fun m => spec313.contains m || decide (0 ≤ cF313 m)) = true := by
  decide +kernel
theorem cnC313_45 : (List.range' 1125 25).all (fun m => spec313.contains m || decide (0 ≤ cF313 m)) = true := by
  decide +kernel
theorem cnC313_46 : (List.range' 1150 25).all (fun m => spec313.contains m || decide (0 ≤ cF313 m)) = true := by
  decide +kernel
theorem cnC313_47 : (List.range' 1175 25).all (fun m => spec313.contains m || decide (0 ≤ cF313 m)) = true := by
  decide +kernel
theorem cnC313_48 : (List.range' 1200 25).all (fun m => spec313.contains m || decide (0 ≤ cF313 m)) = true := by
  decide +kernel
theorem cnC313_49 : (List.range' 1225 25).all (fun m => spec313.contains m || decide (0 ≤ cF313 m)) = true := by
  decide +kernel
theorem cnC313_50 : (List.range' 1250 25).all (fun m => spec313.contains m || decide (0 ≤ cF313 m)) = true := by
  decide +kernel
theorem cnC313_51 : (List.range' 1275 25).all (fun m => spec313.contains m || decide (0 ≤ cF313 m)) = true := by
  decide +kernel
theorem cnC313_52 : (List.range' 1300 25).all (fun m => spec313.contains m || decide (0 ≤ cF313 m)) = true := by
  decide +kernel
theorem cnC313_53 : (List.range' 1325 25).all (fun m => spec313.contains m || decide (0 ≤ cF313 m)) = true := by
  decide +kernel
theorem cnC313_54 : (List.range' 1350 25).all (fun m => spec313.contains m || decide (0 ≤ cF313 m)) = true := by
  decide +kernel
theorem cnC313_55 : (List.range' 1375 25).all (fun m => spec313.contains m || decide (0 ≤ cF313 m)) = true := by
  decide +kernel
theorem cnC313_56 : (List.range' 1400 25).all (fun m => spec313.contains m || decide (0 ≤ cF313 m)) = true := by
  decide +kernel
theorem cnC313_57 : (List.range' 1425 25).all (fun m => spec313.contains m || decide (0 ≤ cF313 m)) = true := by
  decide +kernel
theorem cnC313_58 : (List.range' 1450 25).all (fun m => spec313.contains m || decide (0 ≤ cF313 m)) = true := by
  decide +kernel
theorem cnC313_59 : (List.range' 1475 25).all (fun m => spec313.contains m || decide (0 ≤ cF313 m)) = true := by
  decide +kernel
theorem cnC313_60 : (List.range' 1500 25).all (fun m => spec313.contains m || decide (0 ≤ cF313 m)) = true := by
  decide +kernel
theorem cnC313_61 : (List.range' 1525 25).all (fun m => spec313.contains m || decide (0 ≤ cF313 m)) = true := by
  decide +kernel
theorem cnC313_62 : (List.range' 1550 25).all (fun m => spec313.contains m || decide (0 ≤ cF313 m)) = true := by
  decide +kernel
theorem cnC313_63 : (List.range' 1575 25).all (fun m => spec313.contains m || decide (0 ≤ cF313 m)) = true := by
  decide +kernel
theorem cnC313_64 : (List.range' 1600 25).all (fun m => spec313.contains m || decide (0 ≤ cF313 m)) = true := by
  decide +kernel
theorem cnC313_65 : (List.range' 1625 25).all (fun m => spec313.contains m || decide (0 ≤ cF313 m)) = true := by
  decide +kernel
theorem cnC313_66 : (List.range' 1650 25).all (fun m => spec313.contains m || decide (0 ≤ cF313 m)) = true := by
  decide +kernel
theorem cnC313_67 : (List.range' 1675 25).all (fun m => spec313.contains m || decide (0 ≤ cF313 m)) = true := by
  decide +kernel
theorem cnC313_68 : (List.range' 1700 25).all (fun m => spec313.contains m || decide (0 ≤ cF313 m)) = true := by
  decide +kernel
theorem cnC313_69 : (List.range' 1725 25).all (fun m => spec313.contains m || decide (0 ≤ cF313 m)) = true := by
  decide +kernel
theorem cnC313_70 : (List.range' 1750 25).all (fun m => spec313.contains m || decide (0 ≤ cF313 m)) = true := by
  decide +kernel
theorem cnC313_71 : (List.range' 1775 25).all (fun m => spec313.contains m || decide (0 ≤ cF313 m)) = true := by
  decide +kernel
theorem cnC313_72 : (List.range' 1800 25).all (fun m => spec313.contains m || decide (0 ≤ cF313 m)) = true := by
  decide +kernel
theorem cnC313_73 : (List.range' 1825 25).all (fun m => spec313.contains m || decide (0 ≤ cF313 m)) = true := by
  decide +kernel
theorem cnC313_74 : (List.range' 1850 25).all (fun m => spec313.contains m || decide (0 ≤ cF313 m)) = true := by
  decide +kernel
theorem cnC313_75 : (List.range' 1875 25).all (fun m => spec313.contains m || decide (0 ≤ cF313 m)) = true := by
  decide +kernel
theorem cnC313_76 : (List.range' 1900 25).all (fun m => spec313.contains m || decide (0 ≤ cF313 m)) = true := by
  decide +kernel
theorem cnC313_77 : (List.range' 1925 25).all (fun m => spec313.contains m || decide (0 ≤ cF313 m)) = true := by
  decide +kernel
theorem cnC313_78 : (List.range' 1950 25).all (fun m => spec313.contains m || decide (0 ≤ cF313 m)) = true := by
  decide +kernel
theorem cnC313_79 : (List.range' 1975 25).all (fun m => spec313.contains m || decide (0 ≤ cF313 m)) = true := by
  decide +kernel
theorem cnC313_80 : (List.range' 2000 25).all (fun m => spec313.contains m || decide (0 ≤ cF313 m)) = true := by
  decide +kernel
theorem cnC313_81 : (List.range' 2025 25).all (fun m => spec313.contains m || decide (0 ≤ cF313 m)) = true := by
  decide +kernel
theorem cnC313_82 : (List.range' 2050 25).all (fun m => spec313.contains m || decide (0 ≤ cF313 m)) = true := by
  decide +kernel
theorem cnC313_83 : (List.range' 2075 25).all (fun m => spec313.contains m || decide (0 ≤ cF313 m)) = true := by
  decide +kernel
theorem cnC313_84 : (List.range' 2100 25).all (fun m => spec313.contains m || decide (0 ≤ cF313 m)) = true := by
  decide +kernel
theorem cnC313_85 : (List.range' 2125 25).all (fun m => spec313.contains m || decide (0 ≤ cF313 m)) = true := by
  decide +kernel
theorem cnC313_86 : (List.range' 2150 25).all (fun m => spec313.contains m || decide (0 ≤ cF313 m)) = true := by
  decide +kernel
theorem cnC313_87 : (List.range' 2175 25).all (fun m => spec313.contains m || decide (0 ≤ cF313 m)) = true := by
  decide +kernel
theorem cnC313_88 : (List.range' 2200 25).all (fun m => spec313.contains m || decide (0 ≤ cF313 m)) = true := by
  decide +kernel
theorem cnC313_89 : (List.range' 2225 25).all (fun m => spec313.contains m || decide (0 ≤ cF313 m)) = true := by
  decide +kernel
theorem cnC313_90 : (List.range' 2250 25).all (fun m => spec313.contains m || decide (0 ≤ cF313 m)) = true := by
  decide +kernel
theorem cnC313_91 : (List.range' 2275 25).all (fun m => spec313.contains m || decide (0 ≤ cF313 m)) = true := by
  decide +kernel
theorem cnC313_92 : (List.range' 2300 25).all (fun m => spec313.contains m || decide (0 ≤ cF313 m)) = true := by
  decide +kernel
theorem cnC313_93 : (List.range' 2325 25).all (fun m => spec313.contains m || decide (0 ≤ cF313 m)) = true := by
  decide +kernel
theorem cnC313_94 : (List.range' 2350 25).all (fun m => spec313.contains m || decide (0 ≤ cF313 m)) = true := by
  decide +kernel
theorem cnC313_95 : (List.range' 2375 25).all (fun m => spec313.contains m || decide (0 ≤ cF313 m)) = true := by
  decide +kernel
theorem cnC313_96 : (List.range' 2400 25).all (fun m => spec313.contains m || decide (0 ≤ cF313 m)) = true := by
  decide +kernel
theorem cnC313_97 : (List.range' 2425 25).all (fun m => spec313.contains m || decide (0 ≤ cF313 m)) = true := by
  decide +kernel
theorem cnC313_98 : (List.range' 2450 25).all (fun m => spec313.contains m || decide (0 ≤ cF313 m)) = true := by
  decide +kernel
theorem cnC313_99 : (List.range' 2475 25).all (fun m => spec313.contains m || decide (0 ≤ cF313 m)) = true := by
  decide +kernel
theorem cnC313_100 : (List.range' 2500 25).all (fun m => spec313.contains m || decide (0 ≤ cF313 m)) = true := by
  decide +kernel
theorem cnC313_101 : (List.range' 2525 25).all (fun m => spec313.contains m || decide (0 ≤ cF313 m)) = true := by
  decide +kernel
theorem cnC313_102 : (List.range' 2550 25).all (fun m => spec313.contains m || decide (0 ≤ cF313 m)) = true := by
  decide +kernel
theorem cnC313_103 : (List.range' 2575 25).all (fun m => spec313.contains m || decide (0 ≤ cF313 m)) = true := by
  decide +kernel
theorem cn3130 : ∀ m < 2600, m ∈ spec313 ∨ 0 ≤ cF313 m := by
  intro m hm
  have h1 : m / 25 * 25 ≤ m := by omega
  have h2 : m < m / 25 * 25 + 25 := by omega
  have hi : m / 25 < 104 := by omega
  generalize m / 25 = i at h1 h2 hi
  interval_cases i
  · exact of_chunk spec313 cF313 0 25 m cnC313_0 (by omega) (by omega)
  · exact of_chunk spec313 cF313 25 25 m cnC313_1 (by omega) (by omega)
  · exact of_chunk spec313 cF313 50 25 m cnC313_2 (by omega) (by omega)
  · exact of_chunk spec313 cF313 75 25 m cnC313_3 (by omega) (by omega)
  · exact of_chunk spec313 cF313 100 25 m cnC313_4 (by omega) (by omega)
  · exact of_chunk spec313 cF313 125 25 m cnC313_5 (by omega) (by omega)
  · exact of_chunk spec313 cF313 150 25 m cnC313_6 (by omega) (by omega)
  · exact of_chunk spec313 cF313 175 25 m cnC313_7 (by omega) (by omega)
  · exact of_chunk spec313 cF313 200 25 m cnC313_8 (by omega) (by omega)
  · exact of_chunk spec313 cF313 225 25 m cnC313_9 (by omega) (by omega)
  · exact of_chunk spec313 cF313 250 25 m cnC313_10 (by omega) (by omega)
  · exact of_chunk spec313 cF313 275 25 m cnC313_11 (by omega) (by omega)
  · exact of_chunk spec313 cF313 300 25 m cnC313_12 (by omega) (by omega)
  · exact of_chunk spec313 cF313 325 25 m cnC313_13 (by omega) (by omega)
  · exact of_chunk spec313 cF313 350 25 m cnC313_14 (by omega) (by omega)
  · exact of_chunk spec313 cF313 375 25 m cnC313_15 (by omega) (by omega)
  · exact of_chunk spec313 cF313 400 25 m cnC313_16 (by omega) (by omega)
  · exact of_chunk spec313 cF313 425 25 m cnC313_17 (by omega) (by omega)
  · exact of_chunk spec313 cF313 450 25 m cnC313_18 (by omega) (by omega)
  · exact of_chunk spec313 cF313 475 25 m cnC313_19 (by omega) (by omega)
  · exact of_chunk spec313 cF313 500 25 m cnC313_20 (by omega) (by omega)
  · exact of_chunk spec313 cF313 525 25 m cnC313_21 (by omega) (by omega)
  · exact of_chunk spec313 cF313 550 25 m cnC313_22 (by omega) (by omega)
  · exact of_chunk spec313 cF313 575 25 m cnC313_23 (by omega) (by omega)
  · exact of_chunk spec313 cF313 600 25 m cnC313_24 (by omega) (by omega)
  · exact of_chunk spec313 cF313 625 25 m cnC313_25 (by omega) (by omega)
  · exact of_chunk spec313 cF313 650 25 m cnC313_26 (by omega) (by omega)
  · exact of_chunk spec313 cF313 675 25 m cnC313_27 (by omega) (by omega)
  · exact of_chunk spec313 cF313 700 25 m cnC313_28 (by omega) (by omega)
  · exact of_chunk spec313 cF313 725 25 m cnC313_29 (by omega) (by omega)
  · exact of_chunk spec313 cF313 750 25 m cnC313_30 (by omega) (by omega)
  · exact of_chunk spec313 cF313 775 25 m cnC313_31 (by omega) (by omega)
  · exact of_chunk spec313 cF313 800 25 m cnC313_32 (by omega) (by omega)
  · exact of_chunk spec313 cF313 825 25 m cnC313_33 (by omega) (by omega)
  · exact of_chunk spec313 cF313 850 25 m cnC313_34 (by omega) (by omega)
  · exact of_chunk spec313 cF313 875 25 m cnC313_35 (by omega) (by omega)
  · exact of_chunk spec313 cF313 900 25 m cnC313_36 (by omega) (by omega)
  · exact of_chunk spec313 cF313 925 25 m cnC313_37 (by omega) (by omega)
  · exact of_chunk spec313 cF313 950 25 m cnC313_38 (by omega) (by omega)
  · exact of_chunk spec313 cF313 975 25 m cnC313_39 (by omega) (by omega)
  · exact of_chunk spec313 cF313 1000 25 m cnC313_40 (by omega) (by omega)
  · exact of_chunk spec313 cF313 1025 25 m cnC313_41 (by omega) (by omega)
  · exact of_chunk spec313 cF313 1050 25 m cnC313_42 (by omega) (by omega)
  · exact of_chunk spec313 cF313 1075 25 m cnC313_43 (by omega) (by omega)
  · exact of_chunk spec313 cF313 1100 25 m cnC313_44 (by omega) (by omega)
  · exact of_chunk spec313 cF313 1125 25 m cnC313_45 (by omega) (by omega)
  · exact of_chunk spec313 cF313 1150 25 m cnC313_46 (by omega) (by omega)
  · exact of_chunk spec313 cF313 1175 25 m cnC313_47 (by omega) (by omega)
  · exact of_chunk spec313 cF313 1200 25 m cnC313_48 (by omega) (by omega)
  · exact of_chunk spec313 cF313 1225 25 m cnC313_49 (by omega) (by omega)
  · exact of_chunk spec313 cF313 1250 25 m cnC313_50 (by omega) (by omega)
  · exact of_chunk spec313 cF313 1275 25 m cnC313_51 (by omega) (by omega)
  · exact of_chunk spec313 cF313 1300 25 m cnC313_52 (by omega) (by omega)
  · exact of_chunk spec313 cF313 1325 25 m cnC313_53 (by omega) (by omega)
  · exact of_chunk spec313 cF313 1350 25 m cnC313_54 (by omega) (by omega)
  · exact of_chunk spec313 cF313 1375 25 m cnC313_55 (by omega) (by omega)
  · exact of_chunk spec313 cF313 1400 25 m cnC313_56 (by omega) (by omega)
  · exact of_chunk spec313 cF313 1425 25 m cnC313_57 (by omega) (by omega)
  · exact of_chunk spec313 cF313 1450 25 m cnC313_58 (by omega) (by omega)
  · exact of_chunk spec313 cF313 1475 25 m cnC313_59 (by omega) (by omega)
  · exact of_chunk spec313 cF313 1500 25 m cnC313_60 (by omega) (by omega)
  · exact of_chunk spec313 cF313 1525 25 m cnC313_61 (by omega) (by omega)
  · exact of_chunk spec313 cF313 1550 25 m cnC313_62 (by omega) (by omega)
  · exact of_chunk spec313 cF313 1575 25 m cnC313_63 (by omega) (by omega)
  · exact of_chunk spec313 cF313 1600 25 m cnC313_64 (by omega) (by omega)
  · exact of_chunk spec313 cF313 1625 25 m cnC313_65 (by omega) (by omega)
  · exact of_chunk spec313 cF313 1650 25 m cnC313_66 (by omega) (by omega)
  · exact of_chunk spec313 cF313 1675 25 m cnC313_67 (by omega) (by omega)
  · exact of_chunk spec313 cF313 1700 25 m cnC313_68 (by omega) (by omega)
  · exact of_chunk spec313 cF313 1725 25 m cnC313_69 (by omega) (by omega)
  · exact of_chunk spec313 cF313 1750 25 m cnC313_70 (by omega) (by omega)
  · exact of_chunk spec313 cF313 1775 25 m cnC313_71 (by omega) (by omega)
  · exact of_chunk spec313 cF313 1800 25 m cnC313_72 (by omega) (by omega)
  · exact of_chunk spec313 cF313 1825 25 m cnC313_73 (by omega) (by omega)
  · exact of_chunk spec313 cF313 1850 25 m cnC313_74 (by omega) (by omega)
  · exact of_chunk spec313 cF313 1875 25 m cnC313_75 (by omega) (by omega)
  · exact of_chunk spec313 cF313 1900 25 m cnC313_76 (by omega) (by omega)
  · exact of_chunk spec313 cF313 1925 25 m cnC313_77 (by omega) (by omega)
  · exact of_chunk spec313 cF313 1950 25 m cnC313_78 (by omega) (by omega)
  · exact of_chunk spec313 cF313 1975 25 m cnC313_79 (by omega) (by omega)
  · exact of_chunk spec313 cF313 2000 25 m cnC313_80 (by omega) (by omega)
  · exact of_chunk spec313 cF313 2025 25 m cnC313_81 (by omega) (by omega)
  · exact of_chunk spec313 cF313 2050 25 m cnC313_82 (by omega) (by omega)
  · exact of_chunk spec313 cF313 2075 25 m cnC313_83 (by omega) (by omega)
  · exact of_chunk spec313 cF313 2100 25 m cnC313_84 (by omega) (by omega)
  · exact of_chunk spec313 cF313 2125 25 m cnC313_85 (by omega) (by omega)
  · exact of_chunk spec313 cF313 2150 25 m cnC313_86 (by omega) (by omega)
  · exact of_chunk spec313 cF313 2175 25 m cnC313_87 (by omega) (by omega)
  · exact of_chunk spec313 cF313 2200 25 m cnC313_88 (by omega) (by omega)
  · exact of_chunk spec313 cF313 2225 25 m cnC313_89 (by omega) (by omega)
  · exact of_chunk spec313 cF313 2250 25 m cnC313_90 (by omega) (by omega)
  · exact of_chunk spec313 cF313 2275 25 m cnC313_91 (by omega) (by omega)
  · exact of_chunk spec313 cF313 2300 25 m cnC313_92 (by omega) (by omega)
  · exact of_chunk spec313 cF313 2325 25 m cnC313_93 (by omega) (by omega)
  · exact of_chunk spec313 cF313 2350 25 m cnC313_94 (by omega) (by omega)
  · exact of_chunk spec313 cF313 2375 25 m cnC313_95 (by omega) (by omega)
  · exact of_chunk spec313 cF313 2400 25 m cnC313_96 (by omega) (by omega)
  · exact of_chunk spec313 cF313 2425 25 m cnC313_97 (by omega) (by omega)
  · exact of_chunk spec313 cF313 2450 25 m cnC313_98 (by omega) (by omega)
  · exact of_chunk spec313 cF313 2475 25 m cnC313_99 (by omega) (by omega)
  · exact of_chunk spec313 cF313 2500 25 m cnC313_100 (by omega) (by omega)
  · exact of_chunk spec313 cF313 2525 25 m cnC313_101 (by omega) (by omega)
  · exact of_chunk spec313 cF313 2550 25 m cnC313_102 (by omega) (by omega)
  · exact of_chunk spec313 cF313 2575 25 m cnC313_103 (by omega) (by omega)
theorem cn313 : ∀ m < 2600, m ≠ 9 → m ≠ 17 → m ≠ 25 → m ≠ 29 → m ≠ 41 → m ≠ 45 → m ≠ 49 → m ≠ 53 → m ≠ 85 → m ≠ 89 → m ≠ 109 → m ≠ 113 → m ≠ 117 → m ≠ 121 → m ≠ 125 → m ≠ 137 → m ≠ 145 → m ≠ 149 → m ≠ 173 → m ≠ 181 → m ≠ 197 → m ≠ 205 → m ≠ 221 → m ≠ 229 → m ≠ 233 → m ≠ 241 → m ≠ 245 → m ≠ 257 → m ≠ 265 → m ≠ 269 → m ≠ 277 → m ≠ 289 → m ≠ 325 → m ≠ 333 → m ≠ 349 → m ≠ 353 → m ≠ 361 → m ≠ 373 → m ≠ 377 → m ≠ 389 → m ≠ 397 → m ≠ 409 → m ≠ 433 → m ≠ 445 → m ≠ 461 → m ≠ 509 → m ≠ 521 → m ≠ 529 → m ≠ 533 → m ≠ 541 → m ≠ 545 → m ≠ 549 → m ≠ 557 → m ≠ 565 → m ≠ 585 → m ≠ 593 → m ≠ 605 → m ≠ 613 → m ≠ 617 → m ≠ 625 → m ≠ 629 → m ≠ 637 → m ≠ 641 → m ≠ 653 → m ≠ 657 → m ≠ 661 → m ≠ 685 → m ≠ 689 → m ≠ 701 → m ≠ 729 → m ≠ 745 → m ≠ 773 → m ≠ 809 → m ≠ 829 → m ≠ 853 → m ≠ 857 → m ≠ 865 → m ≠ 873 → m ≠ 905 → m ≠ 909 → m ≠ 925 → m ≠ 937 → m ≠ 941 → m ≠ 953 → m ≠ 961 → m ≠ 977 → m ≠ 985 → m ≠ 1009 → m ≠ 1013 → m ≠ 1021 → m ≠ 1037 → m ≠ 1049 → m ≠ 1061 → m ≠ 1073 → m ≠ 1105 → m ≠ 1109 → m ≠ 1145 → m ≠ 1157 → m ≠ 1165 → m ≠ 1181 → m ≠ 1193 → m ≠ 1201 → m ≠ 1205 → m ≠ 1217 → m ≠ 1229 → m ≠ 1241 → m ≠ 1249 → m ≠ 1285 → m ≠ 1297 → m ≠ 1301 → m ≠ 1321 → m ≠ 1345 → m ≠ 1369 → m ≠ 1373 → m ≠ 1377 → m ≠ 1381 → m ≠ 1385 → m ≠ 1413 → m ≠ 1417 → m ≠ 1429 → m ≠ 1445 → m ≠ 1453 → m ≠ 1469 → m ≠ 1517 → m ≠ 1521 → m ≠ 1525 → m ≠ 1553 → m ≠ 1573 → m ≠ 1597 → m ≠ 1609 → m ≠ 1613 → m ≠ 1621 → m ≠ 1625 → m ≠ 1649 → m ≠ 1665 → m ≠ 1693 → m ≠ 1717 → m ≠ 1721 → m ≠ 1737 → m ≠ 1741 → m ≠ 1745 → m ≠ 1765 → m ≠ 1769 → m ≠ 1781 → m ≠ 1805 → m ≠ 1813 → m ≠ 1825 → m ≠ 1849 → m ≠ 1861 → m ≠ 1865 → m ≠ 1873 → m ≠ 1877 → m ≠ 1885 → m ≠ 1901 → m ≠ 1913 → m ≠ 1937 → m ≠ 1945 → m ≠ 1961 → m ≠ 1973 → m ≠ 1985 → m ≠ 1993 → m ≠ 1997 → m ≠ 2025 → m ≠ 2029 → m ≠ 2045 → m ≠ 2081 → m ≠ 2089 → m ≠ 2117 → m ≠ 2141 → m ≠ 2165 → m ≠ 2209 → m ≠ 2237 → m ≠ 2249 → m ≠ 2269 → m ≠ 2281 → m ≠ 2293 → m ≠ 2305 → m ≠ 2309 → m ≠ 2349 → m ≠ 2353 → m ≠ 2357 → m ≠ 2377 → m ≠ 2381 → m ≠ 2389 → m ≠ 2393 → m ≠ 2425 → m ≠ 2441 → m ≠ 2473 → m ≠ 2501 → m ≠ 2525 → m ≠ 2529 → m ≠ 2545 → m ≠ 2549 → m ≠ 2561 → m ≠ 2593 → 0 ≤ cF313 m := by
  intro m hm h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35 h36 h37 h38 h39 h40 h41 h42 h43 h44 h45 h46 h47 h48 h49 h50 h51 h52 h53 h54 h55 h56 h57 h58 h59 h60 h61 h62 h63 h64 h65 h66 h67 h68 h69 h70 h71 h72 h73 h74 h75 h76 h77 h78 h79 h80 h81 h82 h83 h84 h85 h86 h87 h88 h89 h90 h91 h92 h93 h94 h95 h96 h97 h98 h99 h100 h101 h102 h103 h104 h105 h106 h107 h108 h109 h110 h111 h112 h113 h114 h115 h116 h117 h118 h119 h120 h121 h122 h123 h124 h125 h126 h127 h128 h129 h130 h131 h132 h133 h134 h135 h136 h137 h138 h139 h140 h141 h142 h143 h144 h145 h146 h147 h148 h149 h150 h151 h152 h153 h154 h155 h156 h157 h158 h159 h160 h161 h162 h163 h164 h165 h166 h167 h168 h169 h170 h171 h172 h173 h174 h175 h176 h177 h178 h179 h180 h181 h182 h183 h184 h185 h186 h187 h188 h189 h190 h191 h192 h193 h194
  rcases cn3130 m hm with h | h
  · simp only [spec313, List.mem_cons, List.not_mem_nil, or_false] at h
    omega
  · exact h
def Lq313 (k : ℕ) : ℚ := if k = 0 then (6548 : ℚ) else if k = 8 then (-713934039 / 500000 : ℚ) else if k = 16 then (-174616923 / 500000 : ℚ) else if k = 24 then (-47615657 / 500000 : ℚ) else if k = 28 then (-35890999 / 50000 : ℚ) else if k = 40 then (-38469143 / 100000 : ℚ) else if k = 44 then (-98304141 / 500000 : ℚ) else if k = 48 then (-198513273 / 1000000 : ℚ) else if k = 52 then (-1084034 / 3125 : ℚ) else if k = 84 then (-357833 / 10000 : ℚ) else if k = 88 then (-4065791 / 50000 : ℚ) else if k = 108 then (-4027749 / 125000 : ℚ) else if k = 112 then (-6989577 / 100000 : ℚ) else if k = 116 then (-41885973 / 500000 : ℚ) else if k = 120 then (-11960597 / 250000 : ℚ) else if k = 124 then (-1206741 / 25000 : ℚ) else if k = 136 then (-17235581 / 250000 : ℚ) else if k = 144 then (-1343217 / 25000 : ℚ) else if k = 148 then (-17468899 / 500000 : ℚ) else if k = 172 then (-10841519 / 250000 : ℚ) else if k = 180 then (-2658807 / 100000 : ℚ) else if k = 196 then (-1176979 / 500000 : ℚ) else if k = 204 then (-1058037 / 50000 : ℚ) else if k = 220 then (-2596569 / 250000 : ℚ) else if k = 228 then (-147591 / 6250 : ℚ) else if k = 232 then (-1954199 / 100000 : ℚ) else if k = 240 then (-2060721 / 100000 : ℚ) else if k = 244 then (-575239 / 62500 : ℚ) else if k = 256 then (-578763 / 500000 : ℚ) else if k = 264 then (-186683 / 12500 : ℚ) else if k = 268 then (-1332539 / 100000 : ℚ) else if k = 276 then (-2133153 / 250000 : ℚ) else if k = 288 then (-5504291 / 1000000 : ℚ) else if k = 324 then (-929061 / 500000 : ℚ) else if k = 332 then (-435369 / 250000 : ℚ) else if k = 348 then (-124019 / 50000 : ℚ) else if k = 352 then (-809523 / 100000 : ℚ) else if k = 360 then (-1043423 / 250000 : ℚ) else if k = 372 then (-68341 / 25000 : ℚ) else if k = 376 then (-563667 / 50000 : ℚ) else if k = 388 then (-2852209 / 500000 : ℚ) else if k = 396 then (-1480651 / 250000 : ℚ) else if k = 408 then (-83943 / 100000 : ℚ) else if k = 432 then (-1932951 / 500000 : ℚ) else if k = 444 then (-25729 / 12500 : ℚ) else if k = 460 then (-214833 / 62500 : ℚ) else if k = 508 then (-62907 / 100000 : ℚ) else if k = 520 then (-31757 / 25000 : ℚ) else if k = 528 then (-125557 / 100000 : ℚ) else if k = 532 then (-19911 / 6250 : ℚ) else if k = 540 then (-52773 / 25000 : ℚ) else if k = 544 then (-146739 / 250000 : ℚ) else if k = 548 then (-35709 / 25000 : ℚ) else if k = 556 then (-857603 / 500000 : ℚ) else if k = 564 then (-299761 / 250000 : ℚ) else if k = 584 then (-169461 / 125000 : ℚ) else if k = 592 then (-823699 / 500000 : ℚ) else if k = 604 then (-73161 / 100000 : ℚ) else if k = 612 then (-134623 / 125000 : ℚ) else if k = 616 then (-587537 / 500000 : ℚ) else if k = 624 then (-280079 / 500000 : ℚ) else if k = 628 then (-28793 / 250000 : ℚ) else if k = 636 then (-144249 / 125000 : ℚ) else if k = 640 then (-13423 / 10000 : ℚ) else if k = 652 then (-162903 / 250000 : ℚ) else if k = 656 then (-220509 / 500000 : ℚ) else if k = 660 then (-5989 / 5000 : ℚ) else if k = 684 then (-230857 / 250000 : ℚ) else if k = 688 then (-215649 / 125000 : ℚ) else if k = 700 then (-19263 / 100000 : ℚ) else if k = 728 then (-28107 / 62500 : ℚ) else if k = 744 then (-53781 / 125000 : ℚ) else if k = 772 then (-113883 / 250000 : ℚ) else if k = 808 then (-5657 / 50000 : ℚ) else if k = 828 then (-278991 / 500000 : ℚ) else if k = 852 then (-106881 / 250000 : ℚ) else if k = 856 then (-132443 / 250000 : ℚ) else if k = 864 then (-14339 / 31250 : ℚ) else if k = 872 then (-14391 / 31250 : ℚ) else if k = 904 then (-33579 / 125000 : ℚ) else if k = 908 then (-1101 / 25000 : ℚ) else if k = 924 then (-6881 / 500000 : ℚ) else if k = 936 then (-124621 / 500000 : ℚ) else if k = 940 then (-187253 / 500000 : ℚ) else if k = 952 then (-80093 / 500000 : ℚ) else if k = 960 then (-185163 / 1000000 : ℚ) else if k = 976 then (-87079 / 250000 : ℚ) else if k = 984 then (-5451 / 250000 : ℚ) else if k = 1008 then (-14961 / 100000 : ℚ) else if k = 1012 then (-56511 / 250000 : ℚ) else if k = 1020 then (-52503 / 500000 : ℚ) else if k = 1036 then (-4507 / 50000 : ℚ) else if k = 1048 then (-4319 / 100000 : ℚ) else if k = 1060 then (-128371 / 500000 : ℚ) else if k = 1072 then (-3973 / 50000 : ℚ) else if k = 1104 then (-2139 / 25000 : ℚ) else if k = 1108 then (-1759 / 10000 : ℚ) else if k = 1144 then (-9381 / 50000 : ℚ) else if k = 1156 then (-9027 / 50000 : ℚ) else if k = 1164 then (-19071 / 125000 : ℚ) else if k = 1180 then (-279 / 10000 : ℚ) else if k = 1192 then (-34957 / 500000 : ℚ) else if k = 1200 then (-2623 / 20000 : ℚ) else if k = 1204 then (-486 / 3125 : ℚ) else if k = 1216 then (-77469 / 500000 : ℚ) else if k = 1228 then (-16877 / 100000 : ℚ) else if k = 1240 then (-3489 / 125000 : ℚ) else if k = 1248 then (-213 / 3125 : ℚ) else if k = 1284 then (-2047 / 250000 : ℚ) else if k = 1296 then (-1979 / 500000 : ℚ) else if k = 1300 then (-1957 / 20000 : ℚ) else if k = 1320 then (-1851 / 100000 : ℚ) else if k = 1344 then (-22529 / 250000 : ℚ) else if k = 1368 then (-6699 / 125000 : ℚ) else if k = 1372 then (-59459 / 500000 : ℚ) else if k = 1376 then (-1431 / 50000 : ℚ) else if k = 1380 then (-2361 / 50000 : ℚ) else if k = 1384 then (-14013 / 250000 : ℚ) else if k = 1412 then (-5973 / 62500 : ℚ) else if k = 1416 then (-12897 / 250000 : ℚ) else if k = 1428 then (-3197 / 50000 : ℚ) else if k = 1444 then (-8671 / 250000 : ℚ) else if k = 1452 then (-981 / 125000 : ℚ) else if k = 1468 then (-26397 / 250000 : ℚ) else if k = 1516 then (-1119 / 50000 : ℚ) else if k = 1520 then (-19113 / 250000 : ℚ) else if k = 1524 then (-1097 / 100000 : ℚ) else if k = 1552 then (-5911 / 125000 : ℚ) else if k = 1572 then (-32373 / 500000 : ℚ) else if k = 1596 then (-19509 / 500000 : ℚ) else if k = 1608 then (-339 / 62500 : ℚ) else if k = 1612 then (-364 / 15625 : ℚ) else if k = 1620 then (-429 / 6250 : ℚ) else if k = 1624 then (-981 / 15625 : ℚ) else if k = 1648 then (-1863 / 62500 : ℚ) else if k = 1664 then (-597 / 62500 : ℚ) else if k = 1692 then (-27269 / 500000 : ℚ) else if k = 1716 then (-69 / 25000 : ℚ) else if k = 1720 then (-3751 / 250000 : ℚ) else if k = 1736 then (-13713 / 500000 : ℚ) else if k = 1740 then (-9367 / 250000 : ℚ) else if k = 1744 then (-639 / 50000 : ℚ) else if k = 1764 then (-5151 / 125000 : ℚ) else if k = 1768 then (-3 / 50 : ℚ) else if k = 1780 then (-19173 / 250000 : ℚ) else if k = 1804 then (-5187 / 250000 : ℚ) else if k = 1812 then (-1869 / 250000 : ℚ) else if k = 1824 then (-777 / 250000 : ℚ) else if k = 1848 then (-20941 / 1000000 : ℚ) else if k = 1860 then (-14663 / 500000 : ℚ) else if k = 1864 then (-819 / 62500 : ℚ) else if k = 1872 then (-15147 / 500000 : ℚ) else if k = 1876 then (-9307 / 250000 : ℚ) else if k = 1884 then (-267 / 5000 : ℚ) else if k = 1900 then (-749 / 25000 : ℚ) else if k = 1912 then (-3569 / 100000 : ℚ) else if k = 1936 then (-1029 / 31250 : ℚ) else if k = 1944 then (-408 / 15625 : ℚ) else if k = 1960 then (-2583 / 250000 : ℚ) else if k = 1972 then (-8257 / 500000 : ℚ) else if k = 1984 then (-6631 / 250000 : ℚ) else if k = 1992 then (-7353 / 250000 : ℚ) else if k = 1996 then (-9831 / 500000 : ℚ) else if k = 2024 then (-1431 / 500000 : ℚ) else if k = 2028 then (-567 / 20000 : ℚ) else if k = 2044 then (-909 / 250000 : ℚ) else if k = 2080 then (-11439 / 500000 : ℚ) else if k = 2088 then (-1233 / 50000 : ℚ) else if k = 2116 then (-771 / 50000 : ℚ) else if k = 2140 then (-61 / 25000 : ℚ) else if k = 2164 then (-3927 / 250000 : ℚ) else if k = 2208 then (-987 / 100000 : ℚ) else if k = 2236 then (-1089 / 250000 : ℚ) else if k = 2248 then (-7527 / 250000 : ℚ) else if k = 2268 then (-1369 / 100000 : ℚ) else if k = 2280 then (-1629 / 100000 : ℚ) else if k = 2292 then (-253 / 31250 : ℚ) else if k = 2304 then (-817 / 62500 : ℚ) else if k = 2308 then (-8037 / 500000 : ℚ) else if k = 2348 then (-1413 / 100000 : ℚ) else if k = 2352 then (-1053 / 62500 : ℚ) else if k = 2356 then (-1271 / 100000 : ℚ) else if k = 2376 then (-3129 / 500000 : ℚ) else if k = 2380 then (-1029 / 100000 : ℚ) else if k = 2388 then (-29 / 4000 : ℚ) else if k = 2392 then (-333 / 31250 : ℚ) else if k = 2424 then (-243 / 100000 : ℚ) else if k = 2440 then (-3799 / 500000 : ℚ) else if k = 2472 then (-1599 / 500000 : ℚ) else if k = 2500 then (-117 / 10000 : ℚ) else if k = 2524 then (-111 / 500000 : ℚ) else if k = 2528 then (-333 / 100000 : ℚ) else if k = 2544 then (-107 / 50000 : ℚ) else if k = 2548 then (-749 / 500000 : ℚ) else if k = 2560 then (-39 / 31250 : ℚ) else if k = 2592 then (-833 / 250000 : ℚ) else 0
theorem Lsum313 : ∑ k ∈ Finset.range 2599, Lq313 k = (980879923 / 500000 : ℚ) := by
  decide +kernel
set_option maxHeartbeats 0 in
theorem head313 (c : ℝ) (hc1 : (1774313 / 500000000 : ℝ) ≤ c) (hc2 : c ≤ (354863 / 100000000 : ℝ)) :
    (1000 : ℝ) ≤ ∑ k ∈ Finset.range 2599, (((EnT41.EnQ 313).LFunction (k + 1) : ℤ) : ℝ) *
      ∫ t in Ioi (1 : ℝ), Real.log t ^ 2 * Real.exp (-(c * (k + 1) * t)) := by
  have hc : 0 < c := by linarith
  set w : ℕ → ℝ := fun k => ∫ t in Ioi (1 : ℝ), Real.log t ^ 2 * Real.exp (-(c * (k + 1) * t)) with hwdef
  set a : ℕ → ℝ := fun k => (((EnT41.EnQ 313).LFunction (k + 1) : ℤ) : ℝ) with hadef
  have hw0 : ∀ k, 0 ≤ w k := fun k =>
    setIntegral_nonneg measurableSet_Ioi fun t _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have ha : ∀ k, a k = (cF313 (k + 1) : ℝ) := fun k => by
    simp only [hadef]; rw [aval313 (k + 1) (Nat.succ_ne_zero k)]
  obtain ⟨v1, v9, v17, v25, v29, v41, v45, v49, v53, v85, v89, v109, v113, v117, v121, v125, v137, v145, v149, v173, v181, v197, v205, v221, v229, v233, v241, v245, v257, v265, v269, v277, v289, v325, v333, v349, v353, v361, v373, v377, v389, v397, v409, v433, v445, v461, v509, v521, v529, v533, v541, v545, v549, v557, v565, v585, v593, v605, v613, v617, v625, v629, v637, v641, v653, v657, v661, v685, v689, v701, v729, v745, v773, v809, v829, v853, v857, v865, v873, v905, v909, v925, v937, v941, v953, v961, v977, v985, v1009, v1013, v1021, v1037, v1049, v1061, v1073, v1105, v1109, v1145, v1157, v1165, v1181, v1193, v1201, v1205, v1217, v1229, v1241, v1249, v1285, v1297, v1301, v1321, v1345, v1369, v1373, v1377, v1381, v1385, v1413, v1417, v1429, v1445, v1453, v1469, v1517, v1521, v1525, v1553, v1573, v1597, v1609, v1613, v1621, v1625, v1649, v1665, v1693, v1717, v1721, v1737, v1741, v1745, v1765, v1769, v1781, v1805, v1813, v1825, v1849, v1861, v1865, v1873, v1877, v1885, v1901, v1913, v1937, v1945, v1961, v1973, v1985, v1993, v1997, v2025, v2029, v2045, v2081, v2089, v2117, v2141, v2165, v2209, v2237, v2249, v2269, v2281, v2293, v2305, v2309, v2349, v2353, v2357, v2377, v2381, v2389, v2393, v2425, v2441, v2473, v2501, v2525, v2529, v2545, v2549, v2561, v2593⟩ := cv313
  have Wb : ∀ k j : ℕ, w k ≤ (1 / (1 + ((k : ℝ) + 1) * (1774313 / 500000000 : ℝ) + (((k : ℝ) + 1) * (1774313 / 500000000 : ℝ)) ^ 2 / 2)) *
      ((((j : ℝ) * (6931471808 / 10 ^ 10) - 1 + 1 / 2 ^ j)) ^ 2 / (((k : ℝ) + 1) * (1774313 / 500000000 : ℝ)) +
        3 * ((j : ℝ) * (6931471808 / 10 ^ 10) - 1 + 1 / 2 ^ j) / (2 ^ j * (((k : ℝ) + 1) * (1774313 / 500000000 : ℝ)) ^ 2) +
        4 / ((2 ^ j) ^ 2 * (((k : ℝ) + 1) * (1774313 / 500000000 : ℝ)) ^ 3)) := by
    intro k j
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    exact w2_U (c * (k + 1)) (((k : ℝ) + 1) * (1774313 / 500000000 : ℝ)) j (by positivity) (by nlinarith)
  have Lw : ∀ k J : ℕ, ((k : ℝ) + 1) * (354863 / 100000000 : ℝ) * 2 ^ J ≤ 8 →
      (∑ j ∈ Finset.range J, (6931471803 / 10 ^ 10 : ℝ) ^ 2 * (2 * (j : ℝ) + 1) *
        (1 - ((k : ℝ) + 1) * (354863 / 100000000 : ℝ) * 2 ^ (j + 1) / 8) ^ 8) / (((k : ℝ) + 1) * (354863 / 100000000 : ℝ)) ≤ w k := by
    intro k J hJ
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    exact w2_L (c * (k + 1)) (((k : ℝ) + 1) * (354863 / 100000000 : ℝ)) J (by positivity) (by nlinarith) hJ
  have W0 : (6548 : ℝ) ≤ w 0 :=
    le_trans (by norm_num [Finset.sum_range_succ]) (Lw 0 11 (by norm_num))
  have W8 : w 8 ≤ (237978013 / 500000 : ℝ) := le_trans (Wb 8 6) (by norm_num)
  have W16 : w 16 ≤ (174616923 / 1000000 : ℝ) := le_trans (Wb 16 5) (by norm_num)
  have W24 : w 24 ≤ (47615657 / 500000 : ℝ) := le_trans (Wb 24 4) (by norm_num)
  have W28 : w 28 ≤ (35890999 / 500000 : ℝ) := le_trans (Wb 28 4) (by norm_num)
  have W40 : w 40 ≤ (38469143 / 1000000 : ℝ) := le_trans (Wb 40 4) (by norm_num)
  have W44 : w 44 ≤ (32768047 / 1000000 : ℝ) := le_trans (Wb 44 4) (by norm_num)
  have W48 : w 48 ≤ (28359039 / 1000000 : ℝ) := le_trans (Wb 48 4) (by norm_num)
  have W52 : w 52 ≤ (77431 / 3125 : ℝ) := le_trans (Wb 52 3) (by norm_num)
  have W84 : w 84 ≤ (357833 / 40000 : ℝ) := le_trans (Wb 84 3) (by norm_num)
  have W88 : w 88 ≤ (4065791 / 500000 : ℝ) := le_trans (Wb 88 3) (by norm_num)
  have W108 : w 108 ≤ (1342583 / 250000 : ℝ) := le_trans (Wb 108 3) (by norm_num)
  have W112 : w 112 ≤ (998511 / 200000 : ℝ) := le_trans (Wb 112 3) (by norm_num)
  have W116 : w 116 ≤ (4653997 / 1000000 : ℝ) := le_trans (Wb 116 3) (by norm_num)
  have W120 : w 120 ≤ (1087327 / 250000 : ℝ) := le_trans (Wb 120 3) (by norm_num)
  have W124 : w 124 ≤ (402247 / 100000 : ℝ) := le_trans (Wb 124 2) (by norm_num)
  have W136 : w 136 ≤ (1566871 / 500000 : ℝ) := le_trans (Wb 136 2) (by norm_num)
  have W144 : w 144 ≤ (1343217 / 500000 : ℝ) := le_trans (Wb 144 2) (by norm_num)
  have W148 : w 148 ≤ (2495557 / 1000000 : ℝ) := le_trans (Wb 148 2) (by norm_num)
  have W172 : w 172 ≤ (833963 / 500000 : ℝ) := le_trans (Wb 172 2) (by norm_num)
  have W180 : w 180 ≤ (295423 / 200000 : ℝ) := le_trans (Wb 180 2) (by norm_num)
  have W196 : w 196 ≤ (1176979 / 1000000 : ℝ) := le_trans (Wb 196 2) (by norm_num)
  have W204 : w 204 ≤ (1058037 / 1000000 : ℝ) := le_trans (Wb 204 2) (by norm_num)
  have W220 : w 220 ≤ (865523 / 1000000 : ℝ) := le_trans (Wb 220 2) (by norm_num)
  have W228 : w 228 ≤ (49197 / 62500 : ℝ) := le_trans (Wb 228 2) (by norm_num)
  have W232 : w 232 ≤ (150323 / 200000 : ℝ) := le_trans (Wb 232 2) (by norm_num)
  have W240 : w 240 ≤ (686907 / 1000000 : ℝ) := le_trans (Wb 240 2) (by norm_num)
  have W244 : w 244 ≤ (82177 / 125000 : ℝ) := le_trans (Wb 244 2) (by norm_num)
  have W256 : w 256 ≤ (578763 / 1000000 : ℝ) := le_trans (Wb 256 2) (by norm_num)
  have W264 : w 264 ≤ (26669 / 50000 : ℝ) := le_trans (Wb 264 2) (by norm_num)
  have W268 : w 268 ≤ (102503 / 200000 : ℝ) := le_trans (Wb 268 2) (by norm_num)
  have W276 : w 276 ≤ (237017 / 500000 : ℝ) := le_trans (Wb 276 2) (by norm_num)
  have W288 : w 288 ≤ (423407 / 1000000 : ℝ) := le_trans (Wb 288 2) (by norm_num)
  have W324 : w 324 ≤ (309687 / 1000000 : ℝ) := le_trans (Wb 324 2) (by norm_num)
  have W332 : w 332 ≤ (145123 / 500000 : ℝ) := le_trans (Wb 332 2) (by norm_num)
  have W348 : w 348 ≤ (124019 / 500000 : ℝ) := le_trans (Wb 348 1) (by norm_num)
  have W352 : w 352 ≤ (47619 / 200000 : ℝ) := le_trans (Wb 352 1) (by norm_num)
  have W360 : w 360 ≤ (54917 / 250000 : ℝ) := le_trans (Wb 360 1) (by norm_num)
  have W372 : w 372 ≤ (9763 / 50000 : ℝ) := le_trans (Wb 372 1) (by norm_num)
  have W376 : w 376 ≤ (187889 / 1000000 : ℝ) := le_trans (Wb 376 1) (by norm_num)
  have W388 : w 388 ≤ (167777 / 1000000 : ℝ) := le_trans (Wb 388 1) (by norm_num)
  have W396 : w 396 ≤ (77929 / 500000 : ℝ) := le_trans (Wb 396 1) (by norm_num)
  have W408 : w 408 ≤ (27981 / 200000 : ℝ) := le_trans (Wb 408 1) (by norm_num)
  have W432 : w 432 ≤ (113703 / 1000000 : ℝ) := le_trans (Wb 432 1) (by norm_num)
  have W444 : w 444 ≤ (25729 / 250000 : ℝ) := le_trans (Wb 444 1) (by norm_num)
  have W460 : w 460 ≤ (11307 / 125000 : ℝ) := le_trans (Wb 460 1) (by norm_num)
  have W508 : w 508 ≤ (62907 / 1000000 : ℝ) := le_trans (Wb 508 1) (by norm_num)
  have W520 : w 520 ≤ (2887 / 50000 : ℝ) := le_trans (Wb 520 1) (by norm_num)
  have W528 : w 528 ≤ (5459 / 100000 : ℝ) := le_trans (Wb 528 1) (by norm_num)
  have W532 : w 532 ≤ (6637 / 125000 : ℝ) := le_trans (Wb 532 1) (by norm_num)
  have W540 : w 540 ≤ (2513 / 50000 : ℝ) := le_trans (Wb 540 1) (by norm_num)
  have W544 : w 544 ≤ (48913 / 1000000 : ℝ) := le_trans (Wb 544 1) (by norm_num)
  have W548 : w 548 ≤ (11903 / 250000 : ℝ) := le_trans (Wb 548 1) (by norm_num)
  have W556 : w 556 ≤ (45137 / 1000000 : ℝ) := le_trans (Wb 556 1) (by norm_num)
  have W564 : w 564 ≤ (42823 / 1000000 : ℝ) := le_trans (Wb 564 1) (by norm_num)
  have W584 : w 584 ≤ (18829 / 500000 : ℝ) := le_trans (Wb 584 1) (by norm_num)
  have W592 : w 592 ≤ (35813 / 1000000 : ℝ) := le_trans (Wb 592 1) (by norm_num)
  have W604 : w 604 ≤ (6651 / 200000 : ℝ) := le_trans (Wb 604 1) (by norm_num)
  have W612 : w 612 ≤ (7919 / 250000 : ℝ) := le_trans (Wb 612 1) (by norm_num)
  have W616 : w 616 ≤ (30923 / 1000000 : ℝ) := le_trans (Wb 616 1) (by norm_num)
  have W624 : w 624 ≤ (14741 / 500000 : ℝ) := le_trans (Wb 624 1) (by norm_num)
  have W628 : w 628 ≤ (28793 / 1000000 : ℝ) := le_trans (Wb 628 1) (by norm_num)
  have W636 : w 636 ≤ (6869 / 250000 : ℝ) := le_trans (Wb 636 1) (by norm_num)
  have W640 : w 640 ≤ (13423 / 500000 : ℝ) := le_trans (Wb 640 1) (by norm_num)
  have W652 : w 652 ≤ (12531 / 500000 : ℝ) := le_trans (Wb 652 1) (by norm_num)
  have W656 : w 656 ≤ (24501 / 1000000 : ℝ) := le_trans (Wb 656 1) (by norm_num)
  have W660 : w 660 ≤ (5989 / 250000 : ℝ) := le_trans (Wb 660 1) (by norm_num)
  have W684 : w 684 ≤ (20987 / 1000000 : ℝ) := le_trans (Wb 684 1) (by norm_num)
  have W688 : w 688 ≤ (10269 / 500000 : ℝ) := le_trans (Wb 688 1) (by norm_num)
  have W700 : w 700 ≤ (19263 / 1000000 : ℝ) := le_trans (Wb 700 1) (by norm_num)
  have W728 : w 728 ≤ (1041 / 62500 : ℝ) := le_trans (Wb 728 1) (by norm_num)
  have W744 : w 744 ≤ (7683 / 500000 : ℝ) := le_trans (Wb 744 1) (by norm_num)
  have W772 : w 772 ≤ (6699 / 500000 : ℝ) := le_trans (Wb 772 1) (by norm_num)
  have W808 : w 808 ≤ (5657 / 500000 : ℝ) := le_trans (Wb 808 1) (by norm_num)
  have W828 : w 828 ≤ (10333 / 1000000 : ℝ) := le_trans (Wb 828 1) (by norm_num)
  have W852 : w 852 ≤ (4647 / 500000 : ℝ) := le_trans (Wb 852 1) (by norm_num)
  have W856 : w 856 ≤ (4567 / 500000 : ℝ) := le_trans (Wb 856 1) (by norm_num)
  have W864 : w 864 ≤ (1103 / 125000 : ℝ) := le_trans (Wb 864 1) (by norm_num)
  have W872 : w 872 ≤ (533 / 62500 : ℝ) := le_trans (Wb 872 1) (by norm_num)
  have W904 : w 904 ≤ (3731 / 500000 : ℝ) := le_trans (Wb 904 1) (by norm_num)
  have W908 : w 908 ≤ (367 / 50000 : ℝ) := le_trans (Wb 908 1) (by norm_num)
  have W924 : w 924 ≤ (6881 / 1000000 : ℝ) := le_trans (Wb 924 1) (by norm_num)
  have W936 : w 936 ≤ (6559 / 1000000 : ℝ) := le_trans (Wb 936 1) (by norm_num)
  have W940 : w 940 ≤ (6457 / 1000000 : ℝ) := le_trans (Wb 940 1) (by norm_num)
  have W952 : w 952 ≤ (6161 / 1000000 : ℝ) := le_trans (Wb 952 1) (by norm_num)
  have W960 : w 960 ≤ (5973 / 1000000 : ℝ) := le_trans (Wb 960 1) (by norm_num)
  have W976 : w 976 ≤ (2809 / 500000 : ℝ) := le_trans (Wb 976 1) (by norm_num)
  have W984 : w 984 ≤ (5451 / 1000000 : ℝ) := le_trans (Wb 984 1) (by norm_num)
  have W1008 : w 1008 ≤ (4987 / 1000000 : ℝ) := le_trans (Wb 1008 1) (by norm_num)
  have W1012 : w 1012 ≤ (2457 / 500000 : ℝ) := le_trans (Wb 1012 1) (by norm_num)
  have W1020 : w 1020 ≤ (4773 / 1000000 : ℝ) := le_trans (Wb 1020 1) (by norm_num)
  have W1036 : w 1036 ≤ (4507 / 1000000 : ℝ) := le_trans (Wb 1036 1) (by norm_num)
  have W1048 : w 1048 ≤ (4319 / 1000000 : ℝ) := le_trans (Wb 1048 1) (by norm_num)
  have W1060 : w 1060 ≤ (4141 / 1000000 : ℝ) := le_trans (Wb 1060 1) (by norm_num)
  have W1072 : w 1072 ≤ (3973 / 1000000 : ℝ) := le_trans (Wb 1072 1) (by norm_num)
  have W1104 : w 1104 ≤ (713 / 200000 : ℝ) := le_trans (Wb 1104 1) (by norm_num)
  have W1108 : w 1108 ≤ (1759 / 500000 : ℝ) := le_trans (Wb 1108 1) (by norm_num)
  have W1144 : w 1144 ≤ (3127 / 1000000 : ℝ) := le_trans (Wb 1144 1) (by norm_num)
  have W1156 : w 1156 ≤ (3009 / 1000000 : ℝ) := le_trans (Wb 1156 1) (by norm_num)
  have W1164 : w 1164 ≤ (1467 / 500000 : ℝ) := le_trans (Wb 1164 1) (by norm_num)
  have W1180 : w 1180 ≤ (279 / 100000 : ℝ) := le_trans (Wb 1180 1) (by norm_num)
  have W1192 : w 1192 ≤ (2689 / 1000000 : ℝ) := le_trans (Wb 1192 1) (by norm_num)
  have W1200 : w 1200 ≤ (2623 / 1000000 : ℝ) := le_trans (Wb 1200 1) (by norm_num)
  have W1204 : w 1204 ≤ (81 / 31250 : ℝ) := le_trans (Wb 1204 1) (by norm_num)
  have W1216 : w 1216 ≤ (2499 / 1000000 : ℝ) := le_trans (Wb 1216 1) (by norm_num)
  have W1228 : w 1228 ≤ (2411 / 1000000 : ℝ) := le_trans (Wb 1228 1) (by norm_num)
  have W1240 : w 1240 ≤ (1163 / 500000 : ℝ) := le_trans (Wb 1240 1) (by norm_num)
  have W1248 : w 1248 ≤ (71 / 31250 : ℝ) := le_trans (Wb 1248 1) (by norm_num)
  have W1284 : w 1284 ≤ (2047 / 1000000 : ℝ) := le_trans (Wb 1284 1) (by norm_num)
  have W1296 : w 1296 ≤ (1979 / 1000000 : ℝ) := le_trans (Wb 1296 1) (by norm_num)
  have W1300 : w 1300 ≤ (1957 / 1000000 : ℝ) := le_trans (Wb 1300 1) (by norm_num)
  have W1320 : w 1320 ≤ (1851 / 1000000 : ℝ) := le_trans (Wb 1320 1) (by norm_num)
  have W1344 : w 1344 ≤ (1733 / 1000000 : ℝ) := le_trans (Wb 1344 1) (by norm_num)
  have W1368 : w 1368 ≤ (203 / 125000 : ℝ) := le_trans (Wb 1368 1) (by norm_num)
  have W1372 : w 1372 ≤ (1607 / 1000000 : ℝ) := le_trans (Wb 1372 1) (by norm_num)
  have W1376 : w 1376 ≤ (159 / 100000 : ℝ) := le_trans (Wb 1376 1) (by norm_num)
  have W1380 : w 1380 ≤ (787 / 500000 : ℝ) := le_trans (Wb 1380 1) (by norm_num)
  have W1384 : w 1384 ≤ (1557 / 1000000 : ℝ) := le_trans (Wb 1384 1) (by norm_num)
  have W1412 : w 1412 ≤ (181 / 125000 : ℝ) := le_trans (Wb 1412 1) (by norm_num)
  have W1416 : w 1416 ≤ (1433 / 1000000 : ℝ) := le_trans (Wb 1416 1) (by norm_num)
  have W1428 : w 1428 ≤ (139 / 100000 : ℝ) := le_trans (Wb 1428 1) (by norm_num)
  have W1444 : w 1444 ≤ (667 / 500000 : ℝ) := le_trans (Wb 1444 1) (by norm_num)
  have W1452 : w 1452 ≤ (327 / 250000 : ℝ) := le_trans (Wb 1452 1) (by norm_num)
  have W1468 : w 1468 ≤ (1257 / 1000000 : ℝ) := le_trans (Wb 1468 1) (by norm_num)
  have W1516 : w 1516 ≤ (1119 / 1000000 : ℝ) := le_trans (Wb 1516 1) (by norm_num)
  have W1520 : w 1520 ≤ (277 / 250000 : ℝ) := le_trans (Wb 1520 1) (by norm_num)
  have W1524 : w 1524 ≤ (1097 / 1000000 : ℝ) := le_trans (Wb 1524 1) (by norm_num)
  have W1552 : w 1552 ≤ (257 / 250000 : ℝ) := le_trans (Wb 1552 1) (by norm_num)
  have W1572 : w 1572 ≤ (981 / 1000000 : ℝ) := le_trans (Wb 1572 1) (by norm_num)
  have W1596 : w 1596 ≤ (929 / 1000000 : ℝ) := le_trans (Wb 1596 1) (by norm_num)
  have W1608 : w 1608 ≤ (113 / 125000 : ℝ) := le_trans (Wb 1608 1) (by norm_num)
  have W1612 : w 1612 ≤ (14 / 15625 : ℝ) := le_trans (Wb 1612 1) (by norm_num)
  have W1620 : w 1620 ≤ (11 / 12500 : ℝ) := le_trans (Wb 1620 1) (by norm_num)
  have W1624 : w 1624 ≤ (109 / 125000 : ℝ) := le_trans (Wb 1624 1) (by norm_num)
  have W1648 : w 1648 ≤ (207 / 250000 : ℝ) := le_trans (Wb 1648 1) (by norm_num)
  have W1664 : w 1664 ≤ (199 / 250000 : ℝ) := le_trans (Wb 1664 0) (by norm_num)
  have W1692 : w 1692 ≤ (737 / 1000000 : ℝ) := le_trans (Wb 1692 0) (by norm_num)
  have W1716 : w 1716 ≤ (69 / 100000 : ℝ) := le_trans (Wb 1716 0) (by norm_num)
  have W1720 : w 1720 ≤ (341 / 500000 : ℝ) := le_trans (Wb 1720 0) (by norm_num)
  have W1736 : w 1736 ≤ (653 / 1000000 : ℝ) := le_trans (Wb 1736 0) (by norm_num)
  have W1740 : w 1740 ≤ (323 / 500000 : ℝ) := le_trans (Wb 1740 0) (by norm_num)
  have W1744 : w 1744 ≤ (639 / 1000000 : ℝ) := le_trans (Wb 1744 0) (by norm_num)
  have W1764 : w 1764 ≤ (303 / 500000 : ℝ) := le_trans (Wb 1764 0) (by norm_num)
  have W1768 : w 1768 ≤ (3 / 5000 : ℝ) := le_trans (Wb 1768 0) (by norm_num)
  have W1780 : w 1780 ≤ (581 / 1000000 : ℝ) := le_trans (Wb 1780 0) (by norm_num)
  have W1804 : w 1804 ≤ (273 / 500000 : ℝ) := le_trans (Wb 1804 0) (by norm_num)
  have W1812 : w 1812 ≤ (267 / 500000 : ℝ) := le_trans (Wb 1812 0) (by norm_num)
  have W1824 : w 1824 ≤ (259 / 500000 : ℝ) := le_trans (Wb 1824 0) (by norm_num)
  have W1848 : w 1848 ≤ (487 / 1000000 : ℝ) := le_trans (Wb 1848 0) (by norm_num)
  have W1860 : w 1860 ≤ (473 / 1000000 : ℝ) := le_trans (Wb 1860 0) (by norm_num)
  have W1864 : w 1864 ≤ (117 / 250000 : ℝ) := le_trans (Wb 1864 0) (by norm_num)
  have W1872 : w 1872 ≤ (459 / 1000000 : ℝ) := le_trans (Wb 1872 0) (by norm_num)
  have W1876 : w 1876 ≤ (227 / 500000 : ℝ) := le_trans (Wb 1876 0) (by norm_num)
  have W1884 : w 1884 ≤ (89 / 200000 : ℝ) := le_trans (Wb 1884 0) (by norm_num)
  have W1900 : w 1900 ≤ (107 / 250000 : ℝ) := le_trans (Wb 1900 0) (by norm_num)
  have W1912 : w 1912 ≤ (83 / 200000 : ℝ) := le_trans (Wb 1912 0) (by norm_num)
  have W1936 : w 1936 ≤ (49 / 125000 : ℝ) := le_trans (Wb 1936 0) (by norm_num)
  have W1944 : w 1944 ≤ (6 / 15625 : ℝ) := le_trans (Wb 1944 0) (by norm_num)
  have W1960 : w 1960 ≤ (369 / 1000000 : ℝ) := le_trans (Wb 1960 0) (by norm_num)
  have W1972 : w 1972 ≤ (359 / 1000000 : ℝ) := le_trans (Wb 1972 0) (by norm_num)
  have W1984 : w 1984 ≤ (349 / 1000000 : ℝ) := le_trans (Wb 1984 0) (by norm_num)
  have W1992 : w 1992 ≤ (171 / 500000 : ℝ) := le_trans (Wb 1992 0) (by norm_num)
  have W1996 : w 1996 ≤ (339 / 1000000 : ℝ) := le_trans (Wb 1996 0) (by norm_num)
  have W2024 : w 2024 ≤ (159 / 500000 : ℝ) := le_trans (Wb 2024 0) (by norm_num)
  have W2028 : w 2028 ≤ (63 / 200000 : ℝ) := le_trans (Wb 2028 0) (by norm_num)
  have W2044 : w 2044 ≤ (303 / 1000000 : ℝ) := le_trans (Wb 2044 0) (by norm_num)
  have W2080 : w 2080 ≤ (279 / 1000000 : ℝ) := le_trans (Wb 2080 0) (by norm_num)
  have W2088 : w 2088 ≤ (137 / 500000 : ℝ) := le_trans (Wb 2088 0) (by norm_num)
  have W2116 : w 2116 ≤ (257 / 1000000 : ℝ) := le_trans (Wb 2116 0) (by norm_num)
  have W2140 : w 2140 ≤ (61 / 250000 : ℝ) := le_trans (Wb 2140 0) (by norm_num)
  have W2164 : w 2164 ≤ (231 / 1000000 : ℝ) := le_trans (Wb 2164 0) (by norm_num)
  have W2208 : w 2208 ≤ (21 / 100000 : ℝ) := le_trans (Wb 2208 0) (by norm_num)
  have W2236 : w 2236 ≤ (99 / 500000 : ℝ) := le_trans (Wb 2236 0) (by norm_num)
  have W2248 : w 2248 ≤ (193 / 1000000 : ℝ) := le_trans (Wb 2248 0) (by norm_num)
  have W2268 : w 2268 ≤ (37 / 200000 : ℝ) := le_trans (Wb 2268 0) (by norm_num)
  have W2280 : w 2280 ≤ (181 / 1000000 : ℝ) := le_trans (Wb 2280 0) (by norm_num)
  have W2292 : w 2292 ≤ (11 / 62500 : ℝ) := le_trans (Wb 2292 0) (by norm_num)
  have W2304 : w 2304 ≤ (43 / 250000 : ℝ) := le_trans (Wb 2304 0) (by norm_num)
  have W2308 : w 2308 ≤ (171 / 1000000 : ℝ) := le_trans (Wb 2308 0) (by norm_num)
  have W2348 : w 2348 ≤ (157 / 1000000 : ℝ) := le_trans (Wb 2348 0) (by norm_num)
  have W2352 : w 2352 ≤ (39 / 250000 : ℝ) := le_trans (Wb 2352 0) (by norm_num)
  have W2356 : w 2356 ≤ (31 / 200000 : ℝ) := le_trans (Wb 2356 0) (by norm_num)
  have W2376 : w 2376 ≤ (149 / 1000000 : ℝ) := le_trans (Wb 2376 0) (by norm_num)
  have W2380 : w 2380 ≤ (147 / 1000000 : ℝ) := le_trans (Wb 2380 0) (by norm_num)
  have W2388 : w 2388 ≤ (29 / 200000 : ℝ) := le_trans (Wb 2388 0) (by norm_num)
  have W2392 : w 2392 ≤ (9 / 62500 : ℝ) := le_trans (Wb 2392 0) (by norm_num)
  have W2424 : w 2424 ≤ (27 / 200000 : ℝ) := le_trans (Wb 2424 0) (by norm_num)
  have W2440 : w 2440 ≤ (131 / 1000000 : ℝ) := le_trans (Wb 2440 0) (by norm_num)
  have W2472 : w 2472 ≤ (123 / 1000000 : ℝ) := le_trans (Wb 2472 0) (by norm_num)
  have W2500 : w 2500 ≤ (117 / 1000000 : ℝ) := le_trans (Wb 2500 0) (by norm_num)
  have W2524 : w 2524 ≤ (111 / 1000000 : ℝ) := le_trans (Wb 2524 0) (by norm_num)
  have W2528 : w 2528 ≤ (111 / 1000000 : ℝ) := le_trans (Wb 2528 0) (by norm_num)
  have W2544 : w 2544 ≤ (107 / 1000000 : ℝ) := le_trans (Wb 2544 0) (by norm_num)
  have W2548 : w 2548 ≤ (107 / 1000000 : ℝ) := le_trans (Wb 2548 0) (by norm_num)
  have W2560 : w 2560 ≤ (13 / 125000 : ℝ) := le_trans (Wb 2560 0) (by norm_num)
  have W2592 : w 2592 ≤ (49 / 500000 : ℝ) := le_trans (Wb 2592 0) (by norm_num)
  have hterm : ∀ k ∈ Finset.range 2599, ((Lq313 k : ℚ) : ℝ) ≤ a k * w k := by
    intro k hk
    have hkK : k < 2599 := Finset.mem_range.mp hk
    by_cases e0 : k = 0
    · subst e0; rw [ha, v1]; norm_num [Lq313] <;> linarith [W0]
    by_cases e8 : k = 8
    · subst e8; rw [ha, v9]; norm_num [Lq313] <;> linarith [W8]
    by_cases e16 : k = 16
    · subst e16; rw [ha, v17]; norm_num [Lq313] <;> linarith [W16]
    by_cases e24 : k = 24
    · subst e24; rw [ha, v25]; norm_num [Lq313] <;> linarith [W24]
    by_cases e28 : k = 28
    · subst e28; rw [ha, v29]; norm_num [Lq313] <;> linarith [W28]
    by_cases e40 : k = 40
    · subst e40; rw [ha, v41]; norm_num [Lq313] <;> linarith [W40]
    by_cases e44 : k = 44
    · subst e44; rw [ha, v45]; norm_num [Lq313] <;> linarith [W44]
    by_cases e48 : k = 48
    · subst e48; rw [ha, v49]; norm_num [Lq313] <;> linarith [W48]
    by_cases e52 : k = 52
    · subst e52; rw [ha, v53]; norm_num [Lq313] <;> linarith [W52]
    by_cases e84 : k = 84
    · subst e84; rw [ha, v85]; norm_num [Lq313] <;> linarith [W84]
    by_cases e88 : k = 88
    · subst e88; rw [ha, v89]; norm_num [Lq313] <;> linarith [W88]
    by_cases e108 : k = 108
    · subst e108; rw [ha, v109]; norm_num [Lq313] <;> linarith [W108]
    by_cases e112 : k = 112
    · subst e112; rw [ha, v113]; norm_num [Lq313] <;> linarith [W112]
    by_cases e116 : k = 116
    · subst e116; rw [ha, v117]; norm_num [Lq313] <;> linarith [W116]
    by_cases e120 : k = 120
    · subst e120; rw [ha, v121]; norm_num [Lq313] <;> linarith [W120]
    by_cases e124 : k = 124
    · subst e124; rw [ha, v125]; norm_num [Lq313] <;> linarith [W124]
    by_cases e136 : k = 136
    · subst e136; rw [ha, v137]; norm_num [Lq313] <;> linarith [W136]
    by_cases e144 : k = 144
    · subst e144; rw [ha, v145]; norm_num [Lq313] <;> linarith [W144]
    by_cases e148 : k = 148
    · subst e148; rw [ha, v149]; norm_num [Lq313] <;> linarith [W148]
    by_cases e172 : k = 172
    · subst e172; rw [ha, v173]; norm_num [Lq313] <;> linarith [W172]
    by_cases e180 : k = 180
    · subst e180; rw [ha, v181]; norm_num [Lq313] <;> linarith [W180]
    by_cases e196 : k = 196
    · subst e196; rw [ha, v197]; norm_num [Lq313] <;> linarith [W196]
    by_cases e204 : k = 204
    · subst e204; rw [ha, v205]; norm_num [Lq313] <;> linarith [W204]
    by_cases e220 : k = 220
    · subst e220; rw [ha, v221]; norm_num [Lq313] <;> linarith [W220]
    by_cases e228 : k = 228
    · subst e228; rw [ha, v229]; norm_num [Lq313] <;> linarith [W228]
    by_cases e232 : k = 232
    · subst e232; rw [ha, v233]; norm_num [Lq313] <;> linarith [W232]
    by_cases e240 : k = 240
    · subst e240; rw [ha, v241]; norm_num [Lq313] <;> linarith [W240]
    by_cases e244 : k = 244
    · subst e244; rw [ha, v245]; norm_num [Lq313] <;> linarith [W244]
    by_cases e256 : k = 256
    · subst e256; rw [ha, v257]; norm_num [Lq313] <;> linarith [W256]
    by_cases e264 : k = 264
    · subst e264; rw [ha, v265]; norm_num [Lq313] <;> linarith [W264]
    by_cases e268 : k = 268
    · subst e268; rw [ha, v269]; norm_num [Lq313] <;> linarith [W268]
    by_cases e276 : k = 276
    · subst e276; rw [ha, v277]; norm_num [Lq313] <;> linarith [W276]
    by_cases e288 : k = 288
    · subst e288; rw [ha, v289]; norm_num [Lq313] <;> linarith [W288]
    by_cases e324 : k = 324
    · subst e324; rw [ha, v325]; norm_num [Lq313] <;> linarith [W324]
    by_cases e332 : k = 332
    · subst e332; rw [ha, v333]; norm_num [Lq313] <;> linarith [W332]
    by_cases e348 : k = 348
    · subst e348; rw [ha, v349]; norm_num [Lq313] <;> linarith [W348]
    by_cases e352 : k = 352
    · subst e352; rw [ha, v353]; norm_num [Lq313] <;> linarith [W352]
    by_cases e360 : k = 360
    · subst e360; rw [ha, v361]; norm_num [Lq313] <;> linarith [W360]
    by_cases e372 : k = 372
    · subst e372; rw [ha, v373]; norm_num [Lq313] <;> linarith [W372]
    by_cases e376 : k = 376
    · subst e376; rw [ha, v377]; norm_num [Lq313] <;> linarith [W376]
    by_cases e388 : k = 388
    · subst e388; rw [ha, v389]; norm_num [Lq313] <;> linarith [W388]
    by_cases e396 : k = 396
    · subst e396; rw [ha, v397]; norm_num [Lq313] <;> linarith [W396]
    by_cases e408 : k = 408
    · subst e408; rw [ha, v409]; norm_num [Lq313] <;> linarith [W408]
    by_cases e432 : k = 432
    · subst e432; rw [ha, v433]; norm_num [Lq313] <;> linarith [W432]
    by_cases e444 : k = 444
    · subst e444; rw [ha, v445]; norm_num [Lq313] <;> linarith [W444]
    by_cases e460 : k = 460
    · subst e460; rw [ha, v461]; norm_num [Lq313] <;> linarith [W460]
    by_cases e508 : k = 508
    · subst e508; rw [ha, v509]; norm_num [Lq313] <;> linarith [W508]
    by_cases e520 : k = 520
    · subst e520; rw [ha, v521]; norm_num [Lq313] <;> linarith [W520]
    by_cases e528 : k = 528
    · subst e528; rw [ha, v529]; norm_num [Lq313] <;> linarith [W528]
    by_cases e532 : k = 532
    · subst e532; rw [ha, v533]; norm_num [Lq313] <;> linarith [W532]
    by_cases e540 : k = 540
    · subst e540; rw [ha, v541]; norm_num [Lq313] <;> linarith [W540]
    by_cases e544 : k = 544
    · subst e544; rw [ha, v545]; norm_num [Lq313] <;> linarith [W544]
    by_cases e548 : k = 548
    · subst e548; rw [ha, v549]; norm_num [Lq313] <;> linarith [W548]
    by_cases e556 : k = 556
    · subst e556; rw [ha, v557]; norm_num [Lq313] <;> linarith [W556]
    by_cases e564 : k = 564
    · subst e564; rw [ha, v565]; norm_num [Lq313] <;> linarith [W564]
    by_cases e584 : k = 584
    · subst e584; rw [ha, v585]; norm_num [Lq313] <;> linarith [W584]
    by_cases e592 : k = 592
    · subst e592; rw [ha, v593]; norm_num [Lq313] <;> linarith [W592]
    by_cases e604 : k = 604
    · subst e604; rw [ha, v605]; norm_num [Lq313] <;> linarith [W604]
    by_cases e612 : k = 612
    · subst e612; rw [ha, v613]; norm_num [Lq313] <;> linarith [W612]
    by_cases e616 : k = 616
    · subst e616; rw [ha, v617]; norm_num [Lq313] <;> linarith [W616]
    by_cases e624 : k = 624
    · subst e624; rw [ha, v625]; norm_num [Lq313] <;> linarith [W624]
    by_cases e628 : k = 628
    · subst e628; rw [ha, v629]; norm_num [Lq313] <;> linarith [W628]
    by_cases e636 : k = 636
    · subst e636; rw [ha, v637]; norm_num [Lq313] <;> linarith [W636]
    by_cases e640 : k = 640
    · subst e640; rw [ha, v641]; norm_num [Lq313] <;> linarith [W640]
    by_cases e652 : k = 652
    · subst e652; rw [ha, v653]; norm_num [Lq313] <;> linarith [W652]
    by_cases e656 : k = 656
    · subst e656; rw [ha, v657]; norm_num [Lq313] <;> linarith [W656]
    by_cases e660 : k = 660
    · subst e660; rw [ha, v661]; norm_num [Lq313] <;> linarith [W660]
    by_cases e684 : k = 684
    · subst e684; rw [ha, v685]; norm_num [Lq313] <;> linarith [W684]
    by_cases e688 : k = 688
    · subst e688; rw [ha, v689]; norm_num [Lq313] <;> linarith [W688]
    by_cases e700 : k = 700
    · subst e700; rw [ha, v701]; norm_num [Lq313] <;> linarith [W700]
    by_cases e728 : k = 728
    · subst e728; rw [ha, v729]; norm_num [Lq313] <;> linarith [W728]
    by_cases e744 : k = 744
    · subst e744; rw [ha, v745]; norm_num [Lq313] <;> linarith [W744]
    by_cases e772 : k = 772
    · subst e772; rw [ha, v773]; norm_num [Lq313] <;> linarith [W772]
    by_cases e808 : k = 808
    · subst e808; rw [ha, v809]; norm_num [Lq313] <;> linarith [W808]
    by_cases e828 : k = 828
    · subst e828; rw [ha, v829]; norm_num [Lq313] <;> linarith [W828]
    by_cases e852 : k = 852
    · subst e852; rw [ha, v853]; norm_num [Lq313] <;> linarith [W852]
    by_cases e856 : k = 856
    · subst e856; rw [ha, v857]; norm_num [Lq313] <;> linarith [W856]
    by_cases e864 : k = 864
    · subst e864; rw [ha, v865]; norm_num [Lq313] <;> linarith [W864]
    by_cases e872 : k = 872
    · subst e872; rw [ha, v873]; norm_num [Lq313] <;> linarith [W872]
    by_cases e904 : k = 904
    · subst e904; rw [ha, v905]; norm_num [Lq313] <;> linarith [W904]
    by_cases e908 : k = 908
    · subst e908; rw [ha, v909]; norm_num [Lq313] <;> linarith [W908]
    by_cases e924 : k = 924
    · subst e924; rw [ha, v925]; norm_num [Lq313] <;> linarith [W924]
    by_cases e936 : k = 936
    · subst e936; rw [ha, v937]; norm_num [Lq313] <;> linarith [W936]
    by_cases e940 : k = 940
    · subst e940; rw [ha, v941]; norm_num [Lq313] <;> linarith [W940]
    by_cases e952 : k = 952
    · subst e952; rw [ha, v953]; norm_num [Lq313] <;> linarith [W952]
    by_cases e960 : k = 960
    · subst e960; rw [ha, v961]; norm_num [Lq313] <;> linarith [W960]
    by_cases e976 : k = 976
    · subst e976; rw [ha, v977]; norm_num [Lq313] <;> linarith [W976]
    by_cases e984 : k = 984
    · subst e984; rw [ha, v985]; norm_num [Lq313] <;> linarith [W984]
    by_cases e1008 : k = 1008
    · subst e1008; rw [ha, v1009]; norm_num [Lq313] <;> linarith [W1008]
    by_cases e1012 : k = 1012
    · subst e1012; rw [ha, v1013]; norm_num [Lq313] <;> linarith [W1012]
    by_cases e1020 : k = 1020
    · subst e1020; rw [ha, v1021]; norm_num [Lq313] <;> linarith [W1020]
    by_cases e1036 : k = 1036
    · subst e1036; rw [ha, v1037]; norm_num [Lq313] <;> linarith [W1036]
    by_cases e1048 : k = 1048
    · subst e1048; rw [ha, v1049]; norm_num [Lq313] <;> linarith [W1048]
    by_cases e1060 : k = 1060
    · subst e1060; rw [ha, v1061]; norm_num [Lq313] <;> linarith [W1060]
    by_cases e1072 : k = 1072
    · subst e1072; rw [ha, v1073]; norm_num [Lq313] <;> linarith [W1072]
    by_cases e1104 : k = 1104
    · subst e1104; rw [ha, v1105]; norm_num [Lq313] <;> linarith [W1104]
    by_cases e1108 : k = 1108
    · subst e1108; rw [ha, v1109]; norm_num [Lq313] <;> linarith [W1108]
    by_cases e1144 : k = 1144
    · subst e1144; rw [ha, v1145]; norm_num [Lq313] <;> linarith [W1144]
    by_cases e1156 : k = 1156
    · subst e1156; rw [ha, v1157]; norm_num [Lq313] <;> linarith [W1156]
    by_cases e1164 : k = 1164
    · subst e1164; rw [ha, v1165]; norm_num [Lq313] <;> linarith [W1164]
    by_cases e1180 : k = 1180
    · subst e1180; rw [ha, v1181]; norm_num [Lq313] <;> linarith [W1180]
    by_cases e1192 : k = 1192
    · subst e1192; rw [ha, v1193]; norm_num [Lq313] <;> linarith [W1192]
    by_cases e1200 : k = 1200
    · subst e1200; rw [ha, v1201]; norm_num [Lq313] <;> linarith [W1200]
    by_cases e1204 : k = 1204
    · subst e1204; rw [ha, v1205]; norm_num [Lq313] <;> linarith [W1204]
    by_cases e1216 : k = 1216
    · subst e1216; rw [ha, v1217]; norm_num [Lq313] <;> linarith [W1216]
    by_cases e1228 : k = 1228
    · subst e1228; rw [ha, v1229]; norm_num [Lq313] <;> linarith [W1228]
    by_cases e1240 : k = 1240
    · subst e1240; rw [ha, v1241]; norm_num [Lq313] <;> linarith [W1240]
    by_cases e1248 : k = 1248
    · subst e1248; rw [ha, v1249]; norm_num [Lq313] <;> linarith [W1248]
    by_cases e1284 : k = 1284
    · subst e1284; rw [ha, v1285]; norm_num [Lq313] <;> linarith [W1284]
    by_cases e1296 : k = 1296
    · subst e1296; rw [ha, v1297]; norm_num [Lq313] <;> linarith [W1296]
    by_cases e1300 : k = 1300
    · subst e1300; rw [ha, v1301]; norm_num [Lq313] <;> linarith [W1300]
    by_cases e1320 : k = 1320
    · subst e1320; rw [ha, v1321]; norm_num [Lq313] <;> linarith [W1320]
    by_cases e1344 : k = 1344
    · subst e1344; rw [ha, v1345]; norm_num [Lq313] <;> linarith [W1344]
    by_cases e1368 : k = 1368
    · subst e1368; rw [ha, v1369]; norm_num [Lq313] <;> linarith [W1368]
    by_cases e1372 : k = 1372
    · subst e1372; rw [ha, v1373]; norm_num [Lq313] <;> linarith [W1372]
    by_cases e1376 : k = 1376
    · subst e1376; rw [ha, v1377]; norm_num [Lq313] <;> linarith [W1376]
    by_cases e1380 : k = 1380
    · subst e1380; rw [ha, v1381]; norm_num [Lq313] <;> linarith [W1380]
    by_cases e1384 : k = 1384
    · subst e1384; rw [ha, v1385]; norm_num [Lq313] <;> linarith [W1384]
    by_cases e1412 : k = 1412
    · subst e1412; rw [ha, v1413]; norm_num [Lq313] <;> linarith [W1412]
    by_cases e1416 : k = 1416
    · subst e1416; rw [ha, v1417]; norm_num [Lq313] <;> linarith [W1416]
    by_cases e1428 : k = 1428
    · subst e1428; rw [ha, v1429]; norm_num [Lq313] <;> linarith [W1428]
    by_cases e1444 : k = 1444
    · subst e1444; rw [ha, v1445]; norm_num [Lq313] <;> linarith [W1444]
    by_cases e1452 : k = 1452
    · subst e1452; rw [ha, v1453]; norm_num [Lq313] <;> linarith [W1452]
    by_cases e1468 : k = 1468
    · subst e1468; rw [ha, v1469]; norm_num [Lq313] <;> linarith [W1468]
    by_cases e1516 : k = 1516
    · subst e1516; rw [ha, v1517]; norm_num [Lq313] <;> linarith [W1516]
    by_cases e1520 : k = 1520
    · subst e1520; rw [ha, v1521]; norm_num [Lq313] <;> linarith [W1520]
    by_cases e1524 : k = 1524
    · subst e1524; rw [ha, v1525]; norm_num [Lq313] <;> linarith [W1524]
    by_cases e1552 : k = 1552
    · subst e1552; rw [ha, v1553]; norm_num [Lq313] <;> linarith [W1552]
    by_cases e1572 : k = 1572
    · subst e1572; rw [ha, v1573]; norm_num [Lq313] <;> linarith [W1572]
    by_cases e1596 : k = 1596
    · subst e1596; rw [ha, v1597]; norm_num [Lq313] <;> linarith [W1596]
    by_cases e1608 : k = 1608
    · subst e1608; rw [ha, v1609]; norm_num [Lq313] <;> linarith [W1608]
    by_cases e1612 : k = 1612
    · subst e1612; rw [ha, v1613]; norm_num [Lq313] <;> linarith [W1612]
    by_cases e1620 : k = 1620
    · subst e1620; rw [ha, v1621]; norm_num [Lq313] <;> linarith [W1620]
    by_cases e1624 : k = 1624
    · subst e1624; rw [ha, v1625]; norm_num [Lq313] <;> linarith [W1624]
    by_cases e1648 : k = 1648
    · subst e1648; rw [ha, v1649]; norm_num [Lq313] <;> linarith [W1648]
    by_cases e1664 : k = 1664
    · subst e1664; rw [ha, v1665]; norm_num [Lq313] <;> linarith [W1664]
    by_cases e1692 : k = 1692
    · subst e1692; rw [ha, v1693]; norm_num [Lq313] <;> linarith [W1692]
    by_cases e1716 : k = 1716
    · subst e1716; rw [ha, v1717]; norm_num [Lq313] <;> linarith [W1716]
    by_cases e1720 : k = 1720
    · subst e1720; rw [ha, v1721]; norm_num [Lq313] <;> linarith [W1720]
    by_cases e1736 : k = 1736
    · subst e1736; rw [ha, v1737]; norm_num [Lq313] <;> linarith [W1736]
    by_cases e1740 : k = 1740
    · subst e1740; rw [ha, v1741]; norm_num [Lq313] <;> linarith [W1740]
    by_cases e1744 : k = 1744
    · subst e1744; rw [ha, v1745]; norm_num [Lq313] <;> linarith [W1744]
    by_cases e1764 : k = 1764
    · subst e1764; rw [ha, v1765]; norm_num [Lq313] <;> linarith [W1764]
    by_cases e1768 : k = 1768
    · subst e1768; rw [ha, v1769]; norm_num [Lq313] <;> linarith [W1768]
    by_cases e1780 : k = 1780
    · subst e1780; rw [ha, v1781]; norm_num [Lq313] <;> linarith [W1780]
    by_cases e1804 : k = 1804
    · subst e1804; rw [ha, v1805]; norm_num [Lq313] <;> linarith [W1804]
    by_cases e1812 : k = 1812
    · subst e1812; rw [ha, v1813]; norm_num [Lq313] <;> linarith [W1812]
    by_cases e1824 : k = 1824
    · subst e1824; rw [ha, v1825]; norm_num [Lq313] <;> linarith [W1824]
    by_cases e1848 : k = 1848
    · subst e1848; rw [ha, v1849]; norm_num [Lq313] <;> linarith [W1848]
    by_cases e1860 : k = 1860
    · subst e1860; rw [ha, v1861]; norm_num [Lq313] <;> linarith [W1860]
    by_cases e1864 : k = 1864
    · subst e1864; rw [ha, v1865]; norm_num [Lq313] <;> linarith [W1864]
    by_cases e1872 : k = 1872
    · subst e1872; rw [ha, v1873]; norm_num [Lq313] <;> linarith [W1872]
    by_cases e1876 : k = 1876
    · subst e1876; rw [ha, v1877]; norm_num [Lq313] <;> linarith [W1876]
    by_cases e1884 : k = 1884
    · subst e1884; rw [ha, v1885]; norm_num [Lq313] <;> linarith [W1884]
    by_cases e1900 : k = 1900
    · subst e1900; rw [ha, v1901]; norm_num [Lq313] <;> linarith [W1900]
    by_cases e1912 : k = 1912
    · subst e1912; rw [ha, v1913]; norm_num [Lq313] <;> linarith [W1912]
    by_cases e1936 : k = 1936
    · subst e1936; rw [ha, v1937]; norm_num [Lq313] <;> linarith [W1936]
    by_cases e1944 : k = 1944
    · subst e1944; rw [ha, v1945]; norm_num [Lq313] <;> linarith [W1944]
    by_cases e1960 : k = 1960
    · subst e1960; rw [ha, v1961]; norm_num [Lq313] <;> linarith [W1960]
    by_cases e1972 : k = 1972
    · subst e1972; rw [ha, v1973]; norm_num [Lq313] <;> linarith [W1972]
    by_cases e1984 : k = 1984
    · subst e1984; rw [ha, v1985]; norm_num [Lq313] <;> linarith [W1984]
    by_cases e1992 : k = 1992
    · subst e1992; rw [ha, v1993]; norm_num [Lq313] <;> linarith [W1992]
    by_cases e1996 : k = 1996
    · subst e1996; rw [ha, v1997]; norm_num [Lq313] <;> linarith [W1996]
    by_cases e2024 : k = 2024
    · subst e2024; rw [ha, v2025]; norm_num [Lq313] <;> linarith [W2024]
    by_cases e2028 : k = 2028
    · subst e2028; rw [ha, v2029]; norm_num [Lq313] <;> linarith [W2028]
    by_cases e2044 : k = 2044
    · subst e2044; rw [ha, v2045]; norm_num [Lq313] <;> linarith [W2044]
    by_cases e2080 : k = 2080
    · subst e2080; rw [ha, v2081]; norm_num [Lq313] <;> linarith [W2080]
    by_cases e2088 : k = 2088
    · subst e2088; rw [ha, v2089]; norm_num [Lq313] <;> linarith [W2088]
    by_cases e2116 : k = 2116
    · subst e2116; rw [ha, v2117]; norm_num [Lq313] <;> linarith [W2116]
    by_cases e2140 : k = 2140
    · subst e2140; rw [ha, v2141]; norm_num [Lq313] <;> linarith [W2140]
    by_cases e2164 : k = 2164
    · subst e2164; rw [ha, v2165]; norm_num [Lq313] <;> linarith [W2164]
    by_cases e2208 : k = 2208
    · subst e2208; rw [ha, v2209]; norm_num [Lq313] <;> linarith [W2208]
    by_cases e2236 : k = 2236
    · subst e2236; rw [ha, v2237]; norm_num [Lq313] <;> linarith [W2236]
    by_cases e2248 : k = 2248
    · subst e2248; rw [ha, v2249]; norm_num [Lq313] <;> linarith [W2248]
    by_cases e2268 : k = 2268
    · subst e2268; rw [ha, v2269]; norm_num [Lq313] <;> linarith [W2268]
    by_cases e2280 : k = 2280
    · subst e2280; rw [ha, v2281]; norm_num [Lq313] <;> linarith [W2280]
    by_cases e2292 : k = 2292
    · subst e2292; rw [ha, v2293]; norm_num [Lq313] <;> linarith [W2292]
    by_cases e2304 : k = 2304
    · subst e2304; rw [ha, v2305]; norm_num [Lq313] <;> linarith [W2304]
    by_cases e2308 : k = 2308
    · subst e2308; rw [ha, v2309]; norm_num [Lq313] <;> linarith [W2308]
    by_cases e2348 : k = 2348
    · subst e2348; rw [ha, v2349]; norm_num [Lq313] <;> linarith [W2348]
    by_cases e2352 : k = 2352
    · subst e2352; rw [ha, v2353]; norm_num [Lq313] <;> linarith [W2352]
    by_cases e2356 : k = 2356
    · subst e2356; rw [ha, v2357]; norm_num [Lq313] <;> linarith [W2356]
    by_cases e2376 : k = 2376
    · subst e2376; rw [ha, v2377]; norm_num [Lq313] <;> linarith [W2376]
    by_cases e2380 : k = 2380
    · subst e2380; rw [ha, v2381]; norm_num [Lq313] <;> linarith [W2380]
    by_cases e2388 : k = 2388
    · subst e2388; rw [ha, v2389]; norm_num [Lq313] <;> linarith [W2388]
    by_cases e2392 : k = 2392
    · subst e2392; rw [ha, v2393]; norm_num [Lq313] <;> linarith [W2392]
    by_cases e2424 : k = 2424
    · subst e2424; rw [ha, v2425]; norm_num [Lq313] <;> linarith [W2424]
    by_cases e2440 : k = 2440
    · subst e2440; rw [ha, v2441]; norm_num [Lq313] <;> linarith [W2440]
    by_cases e2472 : k = 2472
    · subst e2472; rw [ha, v2473]; norm_num [Lq313] <;> linarith [W2472]
    by_cases e2500 : k = 2500
    · subst e2500; rw [ha, v2501]; norm_num [Lq313] <;> linarith [W2500]
    by_cases e2524 : k = 2524
    · subst e2524; rw [ha, v2525]; norm_num [Lq313] <;> linarith [W2524]
    by_cases e2528 : k = 2528
    · subst e2528; rw [ha, v2529]; norm_num [Lq313] <;> linarith [W2528]
    by_cases e2544 : k = 2544
    · subst e2544; rw [ha, v2545]; norm_num [Lq313] <;> linarith [W2544]
    by_cases e2548 : k = 2548
    · subst e2548; rw [ha, v2549]; norm_num [Lq313] <;> linarith [W2548]
    by_cases e2560 : k = 2560
    · subst e2560; rw [ha, v2561]; norm_num [Lq313] <;> linarith [W2560]
    by_cases e2592 : k = 2592
    · subst e2592; rw [ha, v2593]; norm_num [Lq313] <;> linarith [W2592]
    have eL : Lq313 k = 0 := by simp [Lq313, e0, e8, e16, e24, e28, e40, e44, e48, e52, e84, e88, e108, e112, e116, e120, e124, e136, e144, e148, e172, e180, e196, e204, e220, e228, e232, e240, e244, e256, e264, e268, e276, e288, e324, e332, e348, e352, e360, e372, e376, e388, e396, e408, e432, e444, e460, e508, e520, e528, e532, e540, e544, e548, e556, e564, e584, e592, e604, e612, e616, e624, e628, e636, e640, e652, e656, e660, e684, e688, e700, e728, e744, e772, e808, e828, e852, e856, e864, e872, e904, e908, e924, e936, e940, e952, e960, e976, e984, e1008, e1012, e1020, e1036, e1048, e1060, e1072, e1104, e1108, e1144, e1156, e1164, e1180, e1192, e1200, e1204, e1216, e1228, e1240, e1248, e1284, e1296, e1300, e1320, e1344, e1368, e1372, e1376, e1380, e1384, e1412, e1416, e1428, e1444, e1452, e1468, e1516, e1520, e1524, e1552, e1572, e1596, e1608, e1612, e1620, e1624, e1648, e1664, e1692, e1716, e1720, e1736, e1740, e1744, e1764, e1768, e1780, e1804, e1812, e1824, e1848, e1860, e1864, e1872, e1876, e1884, e1900, e1912, e1936, e1944, e1960, e1972, e1984, e1992, e1996, e2024, e2028, e2044, e2080, e2088, e2116, e2140, e2164, e2208, e2236, e2248, e2268, e2280, e2292, e2304, e2308, e2348, e2352, e2356, e2376, e2380, e2388, e2392, e2424, e2440, e2472, e2500, e2524, e2528, e2544, e2548, e2560, e2592]
    rw [eL]; push_cast
    refine mul_nonneg ?_ (hw0 k)
    rw [ha]
    exact_mod_cast cn313 (k + 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hs : ∑ k ∈ Finset.range 2599, ((Lq313 k : ℚ) : ℝ) = ((((980879923 / 500000 : ℚ) : ℚ) : ℚ) : ℝ) := by
    rw [← Rat.cast_sum, Lsum313]
  have hS : (((((980879923 / 500000 : ℚ) : ℚ) : ℚ) : ℝ)) = (980879923 / 500000 : ℝ) := by norm_num
  have := Finset.sum_le_sum hterm
  rw [hs, hS] at this
  show (1000 : ℝ) ≤ ∑ k ∈ Finset.range 2599, a k * w k
  linarith

theorem tail313 (c : ℝ) (h : (177 / 50000 : ℝ) ≤ c) :
    (4 / (c ^ 3 * ((((2599 : ℕ) : ℝ)) + 1))) * Real.exp (-c) ^ (2599 + 1) * (1 - Real.exp (-c))⁻¹ < 1000 := by
  have hc0 : (0 : ℝ) < (177 / 50000 : ℝ) := by norm_num
  have hc : 0 < c := lt_of_lt_of_le hc0 h
  have hr : Real.exp (-c) ≤ 1 / (1 + (177 / 50000 : ℝ) + (177 / 50000 : ℝ) ^ 2 / 2) :=
    le_trans (Real.exp_le_exp.2 (by linarith)) (expneg_le_quad _ hc0.le)
  have hpos : (0 : ℝ) < 1 - 1 / (1 + (177 / 50000 : ℝ) + (177 / 50000 : ℝ) ^ 2 / 2) := by norm_num
  have h1 : 1 - 1 / (1 + (177 / 50000 : ℝ) + (177 / 50000 : ℝ) ^ 2 / 2) ≤ 1 - Real.exp (-c) := by linarith
  have hC : 4 / (c ^ 3 * ((((2599 : ℕ) : ℝ)) + 1)) ≤ 4 / ((177 / 50000 : ℝ) ^ 3 * ((((2599 : ℕ) : ℝ)) + 1)) := by
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    gcongr
  have hE : 0 ≤ Real.exp (-c) := (Real.exp_pos _).le
  have hP : Real.exp (-c) ^ (2599 + 1) ≤ (1 / (1 + (177 / 50000 : ℝ) + (177 / 50000 : ℝ) ^ 2 / 2)) ^ (2599 + 1) :=
    pow_le_pow_left₀ hE hr _
  have hI : (1 - Real.exp (-c))⁻¹ ≤ (1 - 1 / (1 + (177 / 50000 : ℝ) + (177 / 50000 : ℝ) ^ 2 / 2))⁻¹ := inv_anti₀ hpos h1
  have hI0 : 0 ≤ (1 - Real.exp (-c))⁻¹ := inv_nonneg.2 (by linarith)
  refine lt_of_le_of_lt (mul_le_mul (mul_le_mul hC hP (by positivity) (by positivity)) hI hI0 (by positivity)) ?_
  rw [show (2599 + 1 : ℕ) = 50 * 52 from rfl, pow_mul]
  norm_num

theorem cb313 : (1774313 / 500000000 : ℝ) ≤ (2 * Real.pi / Real.sqrt 3135008) ∧ (2 * Real.pi / Real.sqrt 3135008) ≤ (354863 / 100000000 : ℝ) := by
  have hs1 : (354119 / 200 : ℝ) ≤ Real.sqrt 3135008 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hs2 : Real.sqrt 3135008 ≤ (442649 / 250 : ℝ) := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hp1 := Real.pi_gt_d6
  have hp2 := Real.pi_lt_d6
  have hs0 : 0 < Real.sqrt 3135008 := by positivity
  constructor
  · rw [le_div_iff₀ hs0]; nlinarith
  · rw [div_le_iff₀ hs0]; nlinarith

/-- **E313 BRIDGE** (y² = x³ − 313²x, root number +1): a meromorphic continuation L of the Hasse-Weil L-series,
    an entire completed Λ = G · L with G analytic and nonzero at 1, the functional equation Λ(2 − s) = Λ(s),
    and Λ''(1) ≠ 0 (Λ''(1) = 2 ∫_(1,∞) log² t · F t ≥ 2000, kernel-checked head + tail certificate). -/
theorem E313_bridge : ∃ L Λ G : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation (EnT41.EnQ 313).toAffine L ∧
    AnalyticAt ℂ L 1 ∧ AnalyticAt ℂ G 1 ∧ G 1 ≠ 0 ∧ (∀ s, Λ s = G s * L s) ∧ AnalyticAt ℂ Λ 1 ∧
    (∀ s, Λ (2 - s) = Λ s) ∧ iteratedDeriv 2 Λ 1 ≠ 0 := by
  obtain ⟨Fr, M, κ, c, d, Gr, hMv, hcv, hM, hκ, hc, hd, hcont, hFE, hdec, hser, hGr, hGr0, hmatch⟩ :=
    E313_package_c
  obtain ⟨P, Gp, F, hfg, h0, hg, hk, he, hGp, hGp0, hm, hF, hcF, hFEF, hserF⟩ :=
    plus_pair_of_scaled_kernel Fr M κ c hM hκ (fun k => (((EnT41.EnQ 313).LFunction (k + 1) : ℤ) : ℝ))
      (EnT41.EnQ 313).toAffine.LSeries Gr hcont hFE hd hdec hser hGr hGr0 hmatch
  have hΛ : Differentiable ℂ P.Λ := fun s => P.differentiableAt_Λ (Or.inr h0) (Or.inr hg)
  obtain ⟨L, G, hL, hL1, hGa, hG1, hΛGL⟩ := split_LG (EnT41.EnQ 313) P.Λ Gp hΛ hGp (hGp0 1 (by norm_num))
    (fun s hs => hGp0 s (by linarith)) hm
  refine ⟨L, P.Λ, G, hL, hL1, hGa, hG1, hΛGL, hΛ.analyticAt 1, plus_FE P hfg h0 hg hk he, ?_⟩
  obtain ⟨hint, hd2⟩ := iteratedDeriv_two_Λ P h0 hg F hF hcF
  rw [hd2, logsq_half F hFEF hint]
  have hM0 : M = 3135008 := by rw [hMv]; norm_num
  have hcc : c = 2 * Real.pi / Real.sqrt 3135008 := by rw [hcv, hM0]
  obtain ⟨hc1, hc2⟩ := cb313
  rw [← hcc] at hc1 hc2
  have ha : ∀ k : ℕ, |(((EnT41.EnQ 313).LFunction (k + 1) : ℤ) : ℝ)| ≤ ((k : ℝ) + 1) ^ 2 := by
    intro k
    have h := E313_abs_le_sq (k + 1)
    have h' : |(((EnT41.EnQ 313).LFunction (k + 1) : ℤ) : ℝ)| ≤ (((k + 1 : ℕ) : ℤ) : ℝ) ^ 2 := by exact_mod_cast h
    simpa using h'
  have hpos := logsq_pos_of_cert F (fun k => (((EnT41.EnQ 313).LFunction (k + 1) : ℤ) : ℝ)) c hc ha
    (fun t ht => hserF t (by linarith)) 2599 1000 (head313 c hc1 hc2) (tail313 c (by linarith))
  have h2 : (0 : ℝ) < 2 * ∫ t in Ioi (1 : ℝ), Real.log t ^ 2 * F t := by linarith
  exact_mod_cast h2.ne'

end B313

#print axioms B313.head313
#print axioms B313.tail313
#print axioms B313.E313_bridge
