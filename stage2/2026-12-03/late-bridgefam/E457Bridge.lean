import E41Analytic
/-! E41 BRIDGE, analytic core (sign +1): the E41 analytic package with its constants exposed and its normalizer
nonvanishing on Re s > 0; the sign-PLUS self-dual weight-2 pair; Λ entire with Λ(2 - s) = Λ(s);
Λ''(1) = 2 ∫_(1,∞) log² t · F t; and the meromorphic L / analytic G split Λ = G · L. -/
set_option maxHeartbeats 4000000
open HurwitzZeta Filter Asymptotics MeasureTheory Set
open scoped Topology

namespace B457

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

/-- |a_m(E_457)| ≤ m² (twist of 32a by the Jacobi symbol mod 457); copy of E41_abs_le_sq. -/
theorem E457_abs_le_sq (m : ℕ) : |(EnT41.EnQ 457).LFunction m| ≤ (m : ℤ) ^ 2 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  haveI : Fact (Nat.Prime 457) := ⟨by norm_num⟩
  have h := EnT41.En_coeff_match_chi 457 (by norm_num) m hm.ne'
  rw [EnT41.χn_eq_jacobiSym 457 m] at h
  change |(EnT41.EnQ 457).LFunction m| ≤ (m : ℤ) ^ 2
  rw [h, abs_mul]
  have hχ : |jacobiSym (m : ℤ) 457| ≤ 1 := by
    rcases jacobiSym.trichotomy (m : ℤ) 457 with h | h | h <;> simp [h]
  have := E32_abs_le_sq m
  calc |jacobiSym (m : ℤ) 457| * |E32Q.LFunction m| ≤ 1 * |E32Q.LFunction m| :=
        mul_le_mul_of_nonneg_right hχ (abs_nonneg _)
    _ ≤ (m : ℤ) ^ 2 := by linarith

/-- The E457 package, constants exposed: M = 2·1828², c = 2π/√M. -/
theorem E457_package_c : ∃ (Fr : ℝ → ℝ) (M κ c d : ℝ) (Gr : ℂ → ℂ),
      M = 2 * ((4 * 457 : ℕ) : ℝ) ^ 2 ∧ c = 2 * Real.pi / Real.sqrt M ∧
      0 < M ∧ κ ≠ 0 ∧ 0 < c ∧ 0 < d ∧ ContinuousOn Fr (Set.Ioi 0) ∧
      (∀ x : ℝ, 0 < x → Fr (1 / x) = (M * x ^ 2) * Fr (M * x)) ∧
      ((fun x => Fr x) =O[atTop] (fun x => Real.exp (-d * x))) ∧
      (∀ x : ℝ, 0 < x → Fr x = κ * ∑' k : ℕ, (((EnT41.EnQ 457).LFunction (k + 1) : ℤ) : ℝ) *
        Real.exp (-(c / Real.sqrt M * (k + 1) * x))) ∧
      Differentiable ℂ Gr ∧ (∀ s : ℂ, 0 < s.re → Gr s ≠ 0) ∧
      (∀ s : ℂ, 3 / 2 < s.re → mellin (fun x => (Fr x : ℂ)) s * Gr s = (EnT41.EnQ 457).toAffine.LSeries s) := by
  haveI : Fact (Nat.Prime 457) := ⟨by norm_num⟩
  have hW : ∀ m : ℕ, m ≠ 0 → (EnT41.EnQ 457).LFunction m = jacobiSym (m : ℤ) 457 * E32Q.LFunction m := by
    intro m hm
    rw [← EnT41.χn_eq_jacobiSym 457 m]
    exact EnT41.En_coeff_match_chi 457 (by norm_num) m hm
  have hE : ∀ m : ℕ, E32Q.LFunction m = hcE m := fun m => E32_LFunction_eq_hc m
  exact package_c 457 ⟨by norm_num, by norm_num⟩ (EnT41.EnQ 457) E32Q hW hE E457_abs_le_sq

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

end B457

#print axioms B457.E457_package_c
#print axioms B457.plus_pair_of_scaled_kernel
#print axioms B457.iteratedDeriv_two_Λ
#print axioms B457.logsq_half
#print axioms B457.split_LG

/-! ### The second-moment weights w2(b) = ∫_(1,∞) log² t · e^{-bt}: integrability, upper and lower bounds. -/
namespace B457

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

end B457

#print axioms B457.w2_U
#print axioms B457.w2_L
#print axioms B457.logsq_pos_of_cert

/-! ### E457 numeric certificate: Λ''(1)/2 = ∫_(1,∞) log² t · F t ≥ 1000 > 0 (head K = 4399, staircase w(0) ≥ 11071,
closed-form tail < 1000). Coefficients a_m = (m/457)·a_m(32a) checked by `decide +kernel`. -/
set_option maxRecDepth 400000
set_option synthInstance.maxSize 1000000
set_option synthInstance.maxHeartbeats 0
namespace B457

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

def chiT457 : List ℤ := [0, 1, 1, 1, 1, -1, 1, 1, 1, 1, -1, -1, 1, -1, 1, -1, 1, 1, 1, 1, -1, 1, -1, -1, 1, 1, -1, 1, 1, 1, -1, -1, 1, -1, 1, -1, 1, -1, 1, -1, -1, -1, 1, -1, -1, -1, -1, 1, 1, 1, 1, 1, -1, -1, 1, 1, 1, 1, 1, -1, -1, -1, -1, 1, 1, 1, -1, 1, 1, -1, -1, -1, 1, 1, -1, 1, 1, -1, -1, 1, -1, 1, -1, -1, 1, -1, -1, 1, -1, -1, -1, -1, -1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, -1, -1, -1, 1, 1, 1, 1, -1, 1, -1, 1, 1, 1, -1, -1, 1, -1, 1, -1, -1, -1, -1, 1, 1, 1, -1, 1, 1, -1, 1, 1, -1, 1, -1, -1, -1, -1, 1, -1, 1, 1, -1, 1, 1, -1, -1, 1, 1, 1, 1, -1, 1, -1, 1, 1, -1, -1, -1, 1, 1, -1, 1, -1, -1, 1, 1, -1, 1, -1, -1, 1, 1, -1, -1, -1, -1, -1, -1, -1, -1, -1, 1, -1, -1, 1, 1, -1, 1, 1, -1, -1, 1, 1, 1, -1, -1, 1, 1, -1, 1, 1, 1, -1, -1, -1, -1, -1, -1, -1, -1, 1, 1, 1, -1, 1, 1, 1, -1, -1, -1, 1, 1, -1, 1, 1, 1, 1, -1, 1, 1, -1, -1, -1, 1, 1, 1, -1, 1, 1, 1, -1, -1, -1, -1, -1, -1, -1, -1, 1, 1, 1, -1, 1, 1, -1, -1, 1, 1, 1, -1, -1, 1, 1, -1, 1, 1, -1, -1, 1, -1, -1, -1, -1, -1, -1, -1, -1, -1, 1, 1, -1, -1, 1, -1, 1, 1, -1, -1, 1, -1, 1, 1, -1, -1, -1, 1, 1, -1, 1, -1, 1, 1, 1, 1, -1, -1, 1, 1, -1, 1, 1, -1, 1, -1, -1, -1, -1, 1, -1, 1, 1, -1, 1, 1, -1, 1, 1, 1, -1, -1, -1, -1, 1, -1, 1, -1, -1, 1, 1, 1, -1, 1, -1, 1, 1, 1, 1, -1, -1, -1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, -1, -1, -1, -1, -1, 1, -1, -1, 1, -1, -1, 1, -1, 1, -1, -1, 1, 1, -1, 1, 1, -1, -1, -1, 1, 1, -1, 1, 1, 1, -1, -1, -1, -1, 1, 1, 1, 1, 1, -1, -1, 1, 1, 1, 1, 1, -1, -1, -1, -1, 1, -1, -1, -1, 1, -1, 1, -1, 1, -1, 1, -1, -1, 1, 1, 1, -1, 1, 1, -1, -1, 1, -1, 1, 1, 1, 1, -1, 1, -1, 1, -1, -1, 1, 1, 1, 1, -1, 1, 1, 1, 1]
def chi457 (m : ℕ) : ℤ := chiT457.getD (m % 457) 0
def cF457 (m : ℕ) : ℤ := chi457 m * hcS m (Nat.sqrt m)

theorem jac457 (m : ℕ) : jacobiSym (m : ℤ) 457 = chi457 m := by
  rw [jacobiSym.mod_left]
  have e : ((m : ℤ) % ((457 : ℕ) : ℤ)) = ((m % 457 : ℕ) : ℤ) := by omega
  have e2 : chi457 m = chi457 (m % 457) := by simp only [chi457, Nat.mod_mod]
  rw [e, e2]
  have hr := Nat.mod_lt m (by norm_num : 457 > 0)
  generalize m % 457 = r at hr ⊢
  interval_cases r <;> norm_num [chi457, chiT457]

theorem aval457 (m : ℕ) (hm : m ≠ 0) : (EnT41.EnQ 457).LFunction m = cF457 m := by
  haveI : Fact (Nat.Prime 457) := ⟨by norm_num⟩
  have h : (EnT41.EnQ 457).LFunction m = jacobiSym (m : ℤ) 457 * E32Q.LFunction m := by
    rw [← EnT41.χn_eq_jacobiSym 457 m]
    exact EnT41.En_coeff_match_chi 457 (by norm_num) m hm
  rw [h, E32_LFunction_eq_hc, jac457, hc_fast, hcF_eq_hcS]
  rfl

theorem cv457_1 : cF457 1 = 1 := by decide +kernel
theorem cv457_5 : cF457 5 = 2 := by decide +kernel
theorem cv457_9 : cF457 9 = -3 := by decide +kernel
theorem cv457_13 : cF457 13 = -6 := by decide +kernel
theorem cv457_17 : cF457 17 = 2 := by decide +kernel
theorem cv457_25 : cF457 25 = -1 := by decide +kernel
theorem cv457_29 : cF457 29 = -10 := by decide +kernel
theorem cv457_37 : cF457 37 = 2 := by decide +kernel
theorem cv457_41 : cF457 41 = -10 := by decide +kernel
theorem cv457_45 : cF457 45 = -6 := by decide +kernel
theorem cv457_49 : cF457 49 = -7 := by decide +kernel
theorem cv457_53 : cF457 53 = -14 := by decide +kernel
theorem cv457_61 : cF457 61 = 10 := by decide +kernel
theorem cv457_65 : cF457 65 = -12 := by decide +kernel
theorem cv457_73 : cF457 73 = -6 := by decide +kernel
theorem cv457_81 : cF457 81 = 9 := by decide +kernel
theorem cv457_85 : cF457 85 = 4 := by decide +kernel
theorem cv457_89 : cF457 89 = -10 := by decide +kernel
theorem cv457_97 : cF457 97 = -18 := by decide +kernel
theorem cv457_101 : cF457 101 = 2 := by decide +kernel
theorem cv457_109 : cF457 109 = 6 := by decide +kernel
theorem cv457_113 : cF457 113 = 14 := by decide +kernel
theorem cv457_117 : cF457 117 = 18 := by decide +kernel
theorem cv457_121 : cF457 121 = -11 := by decide +kernel
theorem cv457_125 : cF457 125 = -12 := by decide +kernel
theorem cv457_137 : cF457 137 = 22 := by decide +kernel
theorem cv457_145 : cF457 145 = -20 := by decide +kernel
theorem cv457_149 : cF457 149 = -14 := by decide +kernel
theorem cv457_153 : cF457 153 = -6 := by decide +kernel
theorem cv457_157 : cF457 157 = 22 := by decide +kernel
theorem cv457_169 : cF457 169 = 23 := by decide +kernel
theorem cv457_173 : cF457 173 = 26 := by decide +kernel
theorem cv457_181 : cF457 181 = 18 := by decide +kernel
theorem cv457_185 : cF457 185 = 4 := by decide +kernel
theorem cv457_193 : cF457 193 = 14 := by decide +kernel
theorem cv457_197 : cF457 197 = -2 := by decide +kernel
theorem cv457_205 : cF457 205 = -20 := by decide +kernel
theorem cv457_221 : cF457 221 = -12 := by decide +kernel
theorem cv457_225 : cF457 225 = 3 := by decide +kernel
theorem cv457_229 : cF457 229 = 30 := by decide +kernel
theorem cv457_233 : cF457 233 = 26 := by decide +kernel
theorem cv457_241 : cF457 241 = -30 := by decide +kernel
theorem cv457_245 : cF457 245 = -14 := by decide +kernel
theorem cv457_257 : cF457 257 = 2 := by decide +kernel
theorem cv457_261 : cF457 261 = 30 := by decide +kernel
theorem cv457_265 : cF457 265 = -28 := by decide +kernel
theorem cv457_269 : cF457 269 = -26 := by decide +kernel
theorem cv457_277 : cF457 277 = 18 := by decide +kernel
theorem cv457_281 : cF457 281 = -10 := by decide +kernel
theorem cv457_289 : cF457 289 = -13 := by decide +kernel
theorem cv457_293 : cF457 293 = 34 := by decide +kernel
theorem cv457_305 : cF457 305 = 20 := by decide +kernel
theorem cv457_313 : cF457 313 = 26 := by decide +kernel
theorem cv457_317 : cF457 317 = -22 := by decide +kernel
theorem cv457_325 : cF457 325 = 6 := by decide +kernel
theorem cv457_333 : cF457 333 = -6 := by decide +kernel
theorem cv457_337 : cF457 337 = -18 := by decide +kernel
theorem cv457_349 : cF457 349 = -10 := by decide +kernel
theorem cv457_353 : cF457 353 = -34 := by decide +kernel
theorem cv457_361 : cF457 361 = -19 := by decide +kernel
theorem cv457_365 : cF457 365 = -12 := by decide +kernel
theorem cv457_369 : cF457 369 = 30 := by decide +kernel
theorem cv457_373 : cF457 373 = 14 := by decide +kernel
theorem cv457_377 : cF457 377 = 60 := by decide +kernel
theorem cv457_389 : cF457 389 = -34 := by decide +kernel
theorem cv457_397 : cF457 397 = -38 := by decide +kernel
theorem cv457_401 : cF457 401 = 2 := by decide +kernel
theorem cv457_405 : cF457 405 = 18 := by decide +kernel
theorem cv457_409 : cF457 409 = -6 := by decide +kernel
theorem cv457_421 : cF457 421 = 30 := by decide +kernel
theorem cv457_425 : cF457 425 = -2 := by decide +kernel
theorem cv457_433 : cF457 433 = 34 := by decide +kernel
theorem cv457_441 : cF457 441 = 21 := by decide +kernel
theorem cv457_445 : cF457 445 = -20 := by decide +kernel
theorem cv457_449 : cF457 449 = -14 := by decide +kernel
theorem cv457_461 : cF457 461 = 38 := by decide +kernel
theorem cv457_477 : cF457 477 = 42 := by decide +kernel
theorem cv457_481 : cF457 481 = -12 := by decide +kernel
theorem cv457_485 : cF457 485 = -36 := by decide +kernel
theorem cv457_493 : cF457 493 = -20 := by decide +kernel
theorem cv457_505 : cF457 505 = 4 := by decide +kernel
theorem cv457_509 : cF457 509 = 10 := by decide +kernel
theorem cv457_521 : cF457 521 = -22 := by decide +kernel
theorem cv457_529 : cF457 529 = -23 := by decide +kernel
theorem cv457_533 : cF457 533 = 60 := by decide +kernel
theorem cv457_541 : cF457 541 = -42 := by decide +kernel
theorem cv457_545 : cF457 545 = 12 := by decide +kernel
theorem cv457_549 : cF457 549 = -30 := by decide +kernel
theorem cv457_557 : cF457 557 = 38 := by decide +kernel
theorem cv457_565 : cF457 565 = 28 := by decide +kernel
theorem cv457_569 : cF457 569 = 26 := by decide +kernel
theorem cv457_577 : cF457 577 = -2 := by decide +kernel
theorem cv457_585 : cF457 585 = 36 := by decide +kernel
theorem cv457_593 : cF457 593 = -46 := by decide +kernel
theorem cv457_601 : cF457 601 = 10 := by decide +kernel
theorem cv457_605 : cF457 605 = -22 := by decide +kernel
theorem cv457_613 : cF457 613 = 34 := by decide +kernel
theorem cv457_617 : cF457 617 = 38 := by decide +kernel
theorem cv457_625 : cF457 625 = -19 := by decide +kernel
theorem cv457_629 : cF457 629 = 4 := by decide +kernel
theorem cv457_637 : cF457 637 = 42 := by decide +kernel
theorem cv457_641 : cF457 641 = -50 := by decide +kernel
theorem cv457_653 : cF457 653 = -26 := by decide +kernel
theorem cv457_657 : cF457 657 = 18 := by decide +kernel
theorem cv457_661 : cF457 661 = -50 := by decide +kernel
theorem cv457_673 : cF457 673 = -46 := by decide +kernel
theorem cv457_677 : cF457 677 = -2 := by decide +kernel
theorem cv457_685 : cF457 685 = 44 := by decide +kernel
theorem cv457_689 : cF457 689 = 84 := by decide +kernel
theorem cv457_697 : cF457 697 = -20 := by decide +kernel
theorem cv457_701 : cF457 701 = 10 := by decide +kernel
theorem cv457_709 : cF457 709 = 30 := by decide +kernel
theorem cv457_725 : cF457 725 = 10 := by decide +kernel
theorem cv457_729 : cF457 729 = -27 := by decide +kernel
theorem cv457_733 : cF457 733 = -54 := by decide +kernel
theorem cv457_745 : cF457 745 = -28 := by decide +kernel
theorem cv457_757 : cF457 757 = -18 := by decide +kernel
theorem cv457_761 : cF457 761 = -38 := by decide +kernel
theorem cv457_765 : cF457 765 = -12 := by decide +kernel
theorem cv457_769 : cF457 769 = -50 := by decide +kernel
theorem cv457_773 : cF457 773 = -34 := by decide +kernel
theorem cv457_785 : cF457 785 = 44 := by decide +kernel
theorem cv457_793 : cF457 793 = -60 := by decide +kernel
theorem cv457_797 : cF457 797 = -22 := by decide +kernel
theorem cv457_801 : cF457 801 = 30 := by decide +kernel
theorem cv457_809 : cF457 809 = -10 := by decide +kernel
theorem cv457_821 : cF457 821 = 50 := by decide +kernel
theorem cv457_829 : cF457 829 = -54 := by decide +kernel
theorem cv457_833 : cF457 833 = -14 := by decide +kernel
theorem cv457_841 : cF457 841 = 71 := by decide +kernel
theorem cv457_845 : cF457 845 = 46 := by decide +kernel
theorem cv457_853 : cF457 853 = -46 := by decide +kernel
theorem cv457_857 : cF457 857 = 58 := by decide +kernel
theorem cv457_865 : cF457 865 = 52 := by decide +kernel
theorem cv457_873 : cF457 873 = 54 := by decide +kernel
theorem cv457_877 : cF457 877 = 58 := by decide +kernel
theorem cv457_881 : cF457 881 = -50 := by decide +kernel
theorem cv457_901 : cF457 901 = -28 := by decide +kernel
theorem cv457_905 : cF457 905 = 36 := by decide +kernel
theorem cv457_909 : cF457 909 = -6 := by decide +kernel
theorem cv457_925 : cF457 925 = -2 := by decide +kernel
theorem cv457_929 : cF457 929 = 46 := by decide +kernel
theorem cv457_937 : cF457 937 = 38 := by decide +kernel
theorem cv457_941 : cF457 941 = -58 := by decide +kernel
theorem cv457_949 : cF457 949 = 36 := by decide +kernel
theorem cv457_953 : cF457 953 = -26 := by decide +kernel
theorem cv457_961 : cF457 961 = -31 := by decide +kernel
theorem cv457_965 : cF457 965 = 28 := by decide +kernel
theorem cv457_977 : cF457 977 = -62 := by decide +kernel
theorem cv457_981 : cF457 981 = -18 := by decide +kernel
theorem cv457_985 : cF457 985 = -4 := by decide +kernel
theorem cv457_997 : cF457 997 = -62 := by decide +kernel
theorem cv457_1009 : cF457 1009 = 30 := by decide +kernel
theorem cv457_1013 : cF457 1013 = -46 := by decide +kernel
theorem cv457_1017 : cF457 1017 = -42 := by decide +kernel
theorem cv457_1021 : cF457 1021 = 22 := by decide +kernel
theorem cv457_1025 : cF457 1025 = 10 := by decide +kernel
theorem cv457_1033 : cF457 1033 = -6 := by decide +kernel
theorem cv457_1037 : cF457 1037 = 20 := by decide +kernel
theorem cv457_1049 : cF457 1049 = -10 := by decide +kernel
theorem cv457_1053 : cF457 1053 = -54 := by decide +kernel
theorem cv457_1061 : cF457 1061 = 62 := by decide +kernel
theorem cv457_1069 : cF457 1069 = -26 := by decide +kernel
theorem cv457_1073 : cF457 1073 = -20 := by decide +kernel
theorem cv457_1089 : cF457 1089 = 33 := by decide +kernel
theorem cv457_1093 : cF457 1093 = 66 := by decide +kernel
theorem cv457_1097 : cF457 1097 = -58 := by decide +kernel
theorem cv457_1105 : cF457 1105 = -24 := by decide +kernel
theorem cv457_1109 : cF457 1109 = -50 := by decide +kernel
theorem cv457_1117 : cF457 1117 = -42 := by decide +kernel
theorem cv457_1125 : cF457 1125 = 36 := by decide +kernel
theorem cv457_1129 : cF457 1129 = -54 := by decide +kernel
theorem cv457_1145 : cF457 1145 = 60 := by decide +kernel
theorem cv457_1153 : cF457 1153 = 66 := by decide +kernel
theorem cv457_1157 : cF457 1157 = 60 := by decide +kernel
theorem cv457_1165 : cF457 1165 = 52 := by decide +kernel
theorem cv457_1181 : cF457 1181 = 10 := by decide +kernel
theorem cv457_1189 : cF457 1189 = 100 := by decide +kernel
theorem cv457_1193 : cF457 1193 = -26 := by decide +kernel
theorem cv457_1201 : cF457 1201 = -50 := by decide +kernel
theorem cv457_1205 : cF457 1205 = -60 := by decide +kernel
theorem cv457_1213 : cF457 1213 = 54 := by decide +kernel
theorem cv457_1217 : cF457 1217 = 62 := by decide +kernel
theorem cv457_1225 : cF457 1225 = 7 := by decide +kernel
theorem cv457_1229 : cF457 1229 = -70 := by decide +kernel
theorem cv457_1233 : cF457 1233 = -66 := by decide +kernel
theorem cv457_1237 : cF457 1237 = -18 := by decide +kernel
theorem cv457_1241 : cF457 1241 = -12 := by decide +kernel
theorem cv457_1249 : cF457 1249 = 30 := by decide +kernel
theorem cv457_1261 : cF457 1261 = 108 := by decide +kernel
theorem cv457_1297 : cF457 1297 = -2 := by decide +kernel
theorem cv457_1313 : cF457 1313 = -12 := by decide +kernel
theorem cv457_1345 : cF457 1345 = -52 := by decide +kernel
theorem cv457_1369 : cF457 1369 = -33 := by decide +kernel
theorem cv457_1373 : cF457 1373 = -74 := by decide +kernel
theorem cv457_1381 : cF457 1381 = -30 := by decide +kernel
theorem cv457_1405 : cF457 1405 = -20 := by decide +kernel
theorem cv457_1413 : cF457 1413 = -66 := by decide +kernel
theorem cv457_1417 : cF457 1417 = -36 := by decide +kernel
theorem cv457_1433 : cF457 1433 = -74 := by decide +kernel
theorem cv457_1445 : cF457 1445 = -26 := by decide +kernel
theorem cv457_1453 : cF457 1453 = -6 := by decide +kernel
theorem cv457_1469 : cF457 1469 = -84 := by decide +kernel
theorem cv457_1481 : cF457 1481 = -70 := by decide +kernel
theorem cv457_1489 : cF457 1489 = -66 := by decide +kernel
theorem cv457_1493 : cF457 1493 = -14 := by decide +kernel
theorem cv457_1513 : cF457 1513 = -20 := by decide +kernel
theorem cv457_1517 : cF457 1517 = -20 := by decide +kernel
theorem cv457_1521 : cF457 1521 = -69 := by decide +kernel
theorem cv457_1525 : cF457 1525 = -10 := by decide +kernel
theorem cv457_1549 : cF457 1549 = -70 := by decide +kernel
theorem cv457_1557 : cF457 1557 = -78 := by decide +kernel
theorem cv457_1585 : cF457 1585 = -44 := by decide +kernel
theorem cv457_1609 : cF457 1609 = -6 := by decide +kernel
theorem cv457_1613 : cF457 1613 = -26 := by decide +kernel
theorem cv457_1621 : cF457 1621 = -78 := by decide +kernel
theorem cv457_1629 : cF457 1629 = -54 := by decide +kernel
theorem cv457_1649 : cF457 1649 = -36 := by decide +kernel
theorem cv457_1657 : cF457 1657 = -38 := by decide +kernel
theorem cv457_1665 : cF457 1665 = -12 := by decide +kernel
theorem cv457_1669 : cF457 1669 = -30 := by decide +kernel
theorem cv457_1685 : cF457 1685 = -36 := by decide +kernel
theorem cv457_1721 : cF457 1721 = -22 := by decide +kernel
theorem cv457_1737 : cF457 1737 = -42 := by decide +kernel
theorem cv457_1741 : cF457 1741 = -58 := by decide +kernel
theorem cv457_1745 : cF457 1745 = -20 := by decide +kernel
theorem cv457_1753 : cF457 1753 = -54 := by decide +kernel
theorem cv457_1765 : cF457 1765 = -68 := by decide +kernel
theorem cv457_1769 : cF457 1769 = -100 := by decide +kernel
theorem cv457_1777 : cF457 1777 = -78 := by decide +kernel
theorem cv457_1781 : cF457 1781 = -132 := by decide +kernel
theorem cv457_1801 : cF457 1801 = -70 := by decide +kernel
theorem cv457_1805 : cF457 1805 = -38 := by decide +kernel
theorem cv457_1813 : cF457 1813 = -14 := by decide +kernel
theorem cv457_1849 : cF457 1849 = -43 := by decide +kernel
theorem cv457_1861 : cF457 1861 = -62 := by decide +kernel
theorem cv457_1873 : cF457 1873 = -66 := by decide +kernel
theorem cv457_1877 : cF457 1877 = -82 := by decide +kernel
theorem cv457_1889 : cF457 1889 = -34 := by decide +kernel
theorem cv457_1945 : cF457 1945 = -68 := by decide +kernel
theorem cv457_1961 : cF457 1961 = -28 := by decide +kernel
theorem cv457_1973 : cF457 1973 = -46 := by decide +kernel
theorem cv457_1985 : cF457 1985 = -76 := by decide +kernel
theorem cv457_1993 : cF457 1993 = -86 := by decide +kernel
theorem cv457_1997 : cF457 1997 = -58 := by decide +kernel
theorem cv457_2025 : cF457 2025 = -9 := by decide +kernel
theorem cv457_2029 : cF457 2029 = -90 := by decide +kernel
theorem cv457_2041 : cF457 2041 = -132 := by decide +kernel
theorem cv457_2045 : cF457 2045 = -12 := by decide +kernel
theorem cv457_2053 : cF457 2053 = -34 := by decide +kernel
theorem cv457_2057 : cF457 2057 = -22 := by decide +kernel
theorem cv457_2061 : cF457 2061 = -90 := by decide +kernel
theorem cv457_2069 : cF457 2069 = -50 := by decide +kernel
theorem cv457_2097 : cF457 2097 = -78 := by decide +kernel
theorem cv457_2113 : cF457 2113 = -66 := by decide +kernel
theorem cv457_2125 : cF457 2125 = -24 := by decide +kernel
theorem cv457_2137 : cF457 2137 = -58 := by decide +kernel
theorem cv457_2141 : cF457 2141 = -10 := by decide +kernel
theorem cv457_2153 : cF457 2153 = -74 := by decide +kernel
theorem cv457_2197 : cF457 2197 = -60 := by decide +kernel
theorem cv457_2209 : cF457 2209 = -47 := by decide +kernel
theorem cv457_2221 : cF457 2221 = -90 := by decide +kernel
theorem cv457_2245 : cF457 2245 = -28 := by decide +kernel
theorem cv457_2249 : cF457 2249 = -156 := by decide +kernel
theorem cv457_2269 : cF457 2269 = -74 := by decide +kernel
theorem cv457_2273 : cF457 2273 = -94 := by decide +kernel
theorem cv457_2297 : cF457 2297 = -38 := by decide +kernel
theorem cv457_2313 : cF457 2313 = -6 := by decide +kernel
theorem cv457_2349 : cF457 2349 = -90 := by decide +kernel
theorem cv457_2353 : cF457 2353 = -108 := by decide +kernel
theorem cv457_2357 : cF457 2357 = -82 := by decide +kernel
theorem cv457_2377 : cF457 2377 = -42 := by decide +kernel
theorem cv457_2405 : cF457 2405 = -24 := by decide +kernel
theorem cv457_2417 : cF457 2417 = -98 := by decide +kernel
theorem cv457_2437 : cF457 2437 = -98 := by decide +kernel
theorem cv457_2441 : cF457 2441 = -58 := by decide +kernel
theorem cv457_2465 : cF457 2465 = -40 := by decide +kernel
theorem cv457_2493 : cF457 2493 = -54 := by decide +kernel
theorem cv457_2501 : cF457 2501 = -100 := by decide +kernel
theorem cv457_2509 : cF457 2509 = -84 := by decide +kernel
theorem cv457_2525 : cF457 2525 = -2 := by decide +kernel
theorem cv457_2533 : cF457 2533 = -28 := by decide +kernel
theorem cv457_2549 : cF457 2549 = -14 := by decide +kernel
theorem cv457_2557 : cF457 2557 = -42 := by decide +kernel
theorem cv457_2593 : cF457 2593 = -34 := by decide +kernel
theorem cv457_2605 : cF457 2605 = -44 := by decide +kernel
theorem cv457_2609 : cF457 2609 = -94 := by decide +kernel
theorem cv457_2633 : cF457 2633 = -86 := by decide +kernel
theorem cv457_2637 : cF457 2637 = -102 := by decide +kernel
theorem cv457_2645 : cF457 2645 = -46 := by decide +kernel
theorem cv457_2657 : cF457 2657 = -98 := by decide +kernel
theorem cv457_2689 : cF457 2689 = -66 := by decide +kernel
theorem cv457_2701 : cF457 2701 = -12 := by decide +kernel
theorem cv457_2705 : cF457 2705 = -84 := by decide +kernel
theorem cv457_2713 : cF457 2713 = -6 := by decide +kernel
theorem cv457_2725 : cF457 2725 = -6 := by decide +kernel
theorem cv457_2729 : cF457 2729 = -10 := by decide +kernel
theorem cv457_2741 : cF457 2741 = -50 := by decide +kernel
theorem cv457_2745 : cF457 2745 = -60 := by decide +kernel
theorem cv457_2777 : cF457 2777 = -58 := by decide +kernel
theorem cv457_2789 : cF457 2789 = -34 := by decide +kernel
theorem cv457_2801 : cF457 2801 = -98 := by decide +kernel
theorem cv457_2817 : cF457 2817 = -78 := by decide +kernel
theorem cv457_2825 : cF457 2825 = -14 := by decide +kernel
theorem cv457_2857 : cF457 2857 = -102 := by decide +kernel
theorem cv457_2885 : cF457 2885 = -4 := by decide +kernel
theorem cv457_2897 : cF457 2897 = -62 := by decide +kernel
theorem cv457_2917 : cF457 2917 = -2 := by decide +kernel
theorem cv457_2925 : cF457 2925 = -18 := by decide +kernel
theorem cv457_2929 : cF457 2929 = -20 := by decide +kernel
theorem cv457_2953 : cF457 2953 = -106 := by decide +kernel
theorem cv457_2957 : cF457 2957 = -58 := by decide +kernel
theorem cv457_2965 : cF457 2965 = -92 := by decide +kernel
theorem cv457_2977 : cF457 2977 = -180 := by decide +kernel
theorem cv457_2989 : cF457 2989 = -70 := by decide +kernel
theorem cv457_3029 : cF457 3029 = -156 := by decide +kernel
theorem cv457_3041 : cF457 3041 = -110 := by decide +kernel
theorem cv457_3061 : cF457 3061 = -110 := by decide +kernel
theorem cv457_3089 : cF457 3089 = -110 := by decide +kernel
theorem cv457_3109 : cF457 3109 = -94 := by decide +kernel
theorem cv457_3137 : cF457 3137 = -2 := by decide +kernel
theorem cv457_3161 : cF457 3161 = -60 := by decide +kernel
theorem cv457_3181 : cF457 3181 = -90 := by decide +kernel
theorem cv457_3205 : cF457 3205 = -100 := by decide +kernel
theorem cv457_3209 : cF457 3209 = -106 := by decide +kernel
theorem cv457_3221 : cF457 3221 = -110 := by decide +kernel
theorem cv457_3229 : cF457 3229 = -54 := by decide +kernel
theorem cv457_3233 : cF457 3233 = -140 := by decide +kernel
theorem cv457_3253 : cF457 3253 = -114 := by decide +kernel
theorem cv457_3257 : cF457 3257 = -22 := by decide +kernel
theorem cv457_3265 : cF457 3265 = -52 := by decide +kernel
theorem cv457_3277 : cF457 3277 = -140 := by decide +kernel
theorem cv457_3293 : cF457 3293 = -20 := by decide +kernel
theorem cv457_3301 : cF457 3301 = -98 := by decide +kernel
theorem cv457_3305 : cF457 3305 = -100 := by decide +kernel
theorem cv457_3321 : cF457 3321 = -90 := by decide +kernel
theorem cv457_3341 : cF457 3341 = -12 := by decide +kernel
theorem cv457_3349 : cF457 3349 = -4 := by decide +kernel
theorem cv457_3357 : cF457 3357 = -42 := by decide +kernel
theorem cv457_3361 : cF457 3361 = -30 := by decide +kernel
theorem cv457_3365 : cF457 3365 = -92 := by decide +kernel
theorem cv457_3385 : cF457 3385 = -4 := by decide +kernel
theorem cv457_3393 : cF457 3393 = -180 := by decide +kernel
theorem cv457_3425 : cF457 3425 = -22 := by decide +kernel
theorem cv457_3481 : cF457 3481 = -59 := by decide +kernel
theorem cv457_3485 : cF457 3485 = -40 := by decide +kernel
theorem cv457_3517 : cF457 3517 = -118 := by decide +kernel
theorem cv457_3529 : cF457 3529 = -70 := by decide +kernel
theorem cv457_3541 : cF457 3541 = -50 := by decide +kernel
theorem cv457_3589 : cF457 3589 = -36 := by decide +kernel
theorem cv457_3601 : cF457 3601 = -108 := by decide +kernel
theorem cv457_3609 : cF457 3609 = -6 := by decide +kernel
theorem cv457_3613 : cF457 3613 = -86 := by decide +kernel
theorem cv457_3617 : cF457 3617 = -82 := by decide +kernel
theorem cv457_3645 : cF457 3645 = -54 := by decide +kernel
theorem cv457_3665 : cF457 3665 = -108 := by decide +kernel
theorem cv457_3697 : cF457 3697 = -98 := by decide +kernel
theorem cv457_3701 : cF457 3701 = -110 := by decide +kernel
theorem cv457_3761 : cF457 3761 = -50 := by decide +kernel
theorem cv457_3769 : cF457 3769 = -26 := by decide +kernel
theorem cv457_3785 : cF457 3785 = -36 := by decide +kernel
theorem cv457_3789 : cF457 3789 = -90 := by decide +kernel
theorem cv457_3793 : cF457 3793 = -66 := by decide +kernel
theorem cv457_3797 : cF457 3797 = -82 := by decide +kernel
theorem cv457_3805 : cF457 3805 = -76 := by decide +kernel
theorem cv457_3809 : cF457 3809 = -204 := by decide +kernel
theorem cv457_3821 : cF457 3821 = -122 := by decide +kernel
theorem cv457_3833 : cF457 3833 = -106 := by decide +kernel
theorem cv457_3845 : cF457 3845 = -100 := by decide +kernel
theorem cv457_3865 : cF457 3865 = -68 := by decide +kernel
theorem cv457_3877 : cF457 3877 = -62 := by decide +kernel
theorem cv457_3881 : cF457 3881 = -118 := by decide +kernel
theorem cv457_3897 : cF457 3897 = -102 := by decide +kernel
theorem cv457_3917 : cF457 3917 = -122 := by decide +kernel
theorem cv457_3925 : cF457 3925 = -22 := by decide +kernel
theorem cv457_3965 : cF457 3965 = -120 := by decide +kernel
theorem cv457_3969 : cF457 3969 = -63 := by decide +kernel
theorem cv457_3973 : cF457 3973 = -220 := by decide +kernel
theorem cv457_3985 : cF457 3985 = -44 := by decide +kernel
theorem cv457_4013 : cF457 4013 = -26 := by decide +kernel
theorem cv457_4021 : cF457 4021 = -78 := by decide +kernel
theorem cv457_4045 : cF457 4045 = -20 := by decide +kernel
theorem cv457_4049 : cF457 4049 = -110 := by decide +kernel
theorem cv457_4057 : cF457 4057 = -118 := by decide +kernel
theorem cv457_4069 : cF457 4069 = -156 := by decide +kernel
theorem cv457_4073 : cF457 4073 = -74 := by decide +kernel
theorem cv457_4093 : cF457 4093 = -54 := by decide +kernel
theorem cv457_4097 : cF457 4097 = -60 := by decide +kernel
theorem cv457_4129 : cF457 4129 = -46 := by decide +kernel
theorem cv457_4141 : cF457 4141 = -20 := by decide +kernel
theorem cv457_4145 : cF457 4145 = -108 := by decide +kernel
theorem cv457_4149 : cF457 4149 = -114 := by decide +kernel
theorem cv457_4157 : cF457 4157 = -118 := by decide +kernel
theorem cv457_4165 : cF457 4165 = -28 := by decide +kernel
theorem cv457_4225 : cF457 4225 = -23 := by decide +kernel
theorem cv457_4229 : cF457 4229 = -130 := by decide +kernel
theorem cv457_4265 : cF457 4265 = -92 := by decide +kernel
theorem cv457_4273 : cF457 4273 = -114 := by decide +kernel
theorem cv457_4289 : cF457 4289 = -130 := by decide +kernel
theorem cv457_4293 : cF457 4293 = -126 := by decide +kernel
theorem cv457_4297 : cF457 4297 = -122 := by decide +kernel
theorem cv457_4325 : cF457 4325 = -26 := by decide +kernel
theorem cv457_4349 : cF457 4349 = -86 := by decide +kernel
theorem cv457 : cF457 1 = 1 ∧ cF457 5 = 2 ∧ cF457 9 = -3 ∧ cF457 13 = -6 ∧ cF457 17 = 2 ∧ cF457 25 = -1 ∧ cF457 29 = -10 ∧ cF457 37 = 2 ∧ cF457 41 = -10 ∧ cF457 45 = -6 ∧ cF457 49 = -7 ∧ cF457 53 = -14 ∧ cF457 61 = 10 ∧ cF457 65 = -12 ∧ cF457 73 = -6 ∧ cF457 81 = 9 ∧ cF457 85 = 4 ∧ cF457 89 = -10 ∧ cF457 97 = -18 ∧ cF457 101 = 2 ∧ cF457 109 = 6 ∧ cF457 113 = 14 ∧ cF457 117 = 18 ∧ cF457 121 = -11 ∧ cF457 125 = -12 ∧ cF457 137 = 22 ∧ cF457 145 = -20 ∧ cF457 149 = -14 ∧ cF457 153 = -6 ∧ cF457 157 = 22 ∧ cF457 169 = 23 ∧ cF457 173 = 26 ∧ cF457 181 = 18 ∧ cF457 185 = 4 ∧ cF457 193 = 14 ∧ cF457 197 = -2 ∧ cF457 205 = -20 ∧ cF457 221 = -12 ∧ cF457 225 = 3 ∧ cF457 229 = 30 ∧ cF457 233 = 26 ∧ cF457 241 = -30 ∧ cF457 245 = -14 ∧ cF457 257 = 2 ∧ cF457 261 = 30 ∧ cF457 265 = -28 ∧ cF457 269 = -26 ∧ cF457 277 = 18 ∧ cF457 281 = -10 ∧ cF457 289 = -13 ∧ cF457 293 = 34 ∧ cF457 305 = 20 ∧ cF457 313 = 26 ∧ cF457 317 = -22 ∧ cF457 325 = 6 ∧ cF457 333 = -6 ∧ cF457 337 = -18 ∧ cF457 349 = -10 ∧ cF457 353 = -34 ∧ cF457 361 = -19 ∧ cF457 365 = -12 ∧ cF457 369 = 30 ∧ cF457 373 = 14 ∧ cF457 377 = 60 ∧ cF457 389 = -34 ∧ cF457 397 = -38 ∧ cF457 401 = 2 ∧ cF457 405 = 18 ∧ cF457 409 = -6 ∧ cF457 421 = 30 ∧ cF457 425 = -2 ∧ cF457 433 = 34 ∧ cF457 441 = 21 ∧ cF457 445 = -20 ∧ cF457 449 = -14 ∧ cF457 461 = 38 ∧ cF457 477 = 42 ∧ cF457 481 = -12 ∧ cF457 485 = -36 ∧ cF457 493 = -20 ∧ cF457 505 = 4 ∧ cF457 509 = 10 ∧ cF457 521 = -22 ∧ cF457 529 = -23 ∧ cF457 533 = 60 ∧ cF457 541 = -42 ∧ cF457 545 = 12 ∧ cF457 549 = -30 ∧ cF457 557 = 38 ∧ cF457 565 = 28 ∧ cF457 569 = 26 ∧ cF457 577 = -2 ∧ cF457 585 = 36 ∧ cF457 593 = -46 ∧ cF457 601 = 10 ∧ cF457 605 = -22 ∧ cF457 613 = 34 ∧ cF457 617 = 38 ∧ cF457 625 = -19 ∧ cF457 629 = 4 ∧ cF457 637 = 42 ∧ cF457 641 = -50 ∧ cF457 653 = -26 ∧ cF457 657 = 18 ∧ cF457 661 = -50 ∧ cF457 673 = -46 ∧ cF457 677 = -2 ∧ cF457 685 = 44 ∧ cF457 689 = 84 ∧ cF457 697 = -20 ∧ cF457 701 = 10 ∧ cF457 709 = 30 ∧ cF457 725 = 10 ∧ cF457 729 = -27 ∧ cF457 733 = -54 ∧ cF457 745 = -28 ∧ cF457 757 = -18 ∧ cF457 761 = -38 ∧ cF457 765 = -12 ∧ cF457 769 = -50 ∧ cF457 773 = -34 ∧ cF457 785 = 44 ∧ cF457 793 = -60 ∧ cF457 797 = -22 ∧ cF457 801 = 30 ∧ cF457 809 = -10 ∧ cF457 821 = 50 ∧ cF457 829 = -54 ∧ cF457 833 = -14 ∧ cF457 841 = 71 ∧ cF457 845 = 46 ∧ cF457 853 = -46 ∧ cF457 857 = 58 ∧ cF457 865 = 52 ∧ cF457 873 = 54 ∧ cF457 877 = 58 ∧ cF457 881 = -50 ∧ cF457 901 = -28 ∧ cF457 905 = 36 ∧ cF457 909 = -6 ∧ cF457 925 = -2 ∧ cF457 929 = 46 ∧ cF457 937 = 38 ∧ cF457 941 = -58 ∧ cF457 949 = 36 ∧ cF457 953 = -26 ∧ cF457 961 = -31 ∧ cF457 965 = 28 ∧ cF457 977 = -62 ∧ cF457 981 = -18 ∧ cF457 985 = -4 ∧ cF457 997 = -62 ∧ cF457 1009 = 30 ∧ cF457 1013 = -46 ∧ cF457 1017 = -42 ∧ cF457 1021 = 22 ∧ cF457 1025 = 10 ∧ cF457 1033 = -6 ∧ cF457 1037 = 20 ∧ cF457 1049 = -10 ∧ cF457 1053 = -54 ∧ cF457 1061 = 62 ∧ cF457 1069 = -26 ∧ cF457 1073 = -20 ∧ cF457 1089 = 33 ∧ cF457 1093 = 66 ∧ cF457 1097 = -58 ∧ cF457 1105 = -24 ∧ cF457 1109 = -50 ∧ cF457 1117 = -42 ∧ cF457 1125 = 36 ∧ cF457 1129 = -54 ∧ cF457 1145 = 60 ∧ cF457 1153 = 66 ∧ cF457 1157 = 60 ∧ cF457 1165 = 52 ∧ cF457 1181 = 10 ∧ cF457 1189 = 100 ∧ cF457 1193 = -26 ∧ cF457 1201 = -50 ∧ cF457 1205 = -60 ∧ cF457 1213 = 54 ∧ cF457 1217 = 62 ∧ cF457 1225 = 7 ∧ cF457 1229 = -70 ∧ cF457 1233 = -66 ∧ cF457 1237 = -18 ∧ cF457 1241 = -12 ∧ cF457 1249 = 30 ∧ cF457 1261 = 108 ∧ cF457 1297 = -2 ∧ cF457 1313 = -12 ∧ cF457 1345 = -52 ∧ cF457 1369 = -33 ∧ cF457 1373 = -74 ∧ cF457 1381 = -30 ∧ cF457 1405 = -20 ∧ cF457 1413 = -66 ∧ cF457 1417 = -36 ∧ cF457 1433 = -74 ∧ cF457 1445 = -26 ∧ cF457 1453 = -6 ∧ cF457 1469 = -84 ∧ cF457 1481 = -70 ∧ cF457 1489 = -66 ∧ cF457 1493 = -14 ∧ cF457 1513 = -20 ∧ cF457 1517 = -20 ∧ cF457 1521 = -69 ∧ cF457 1525 = -10 ∧ cF457 1549 = -70 ∧ cF457 1557 = -78 ∧ cF457 1585 = -44 ∧ cF457 1609 = -6 ∧ cF457 1613 = -26 ∧ cF457 1621 = -78 ∧ cF457 1629 = -54 ∧ cF457 1649 = -36 ∧ cF457 1657 = -38 ∧ cF457 1665 = -12 ∧ cF457 1669 = -30 ∧ cF457 1685 = -36 ∧ cF457 1721 = -22 ∧ cF457 1737 = -42 ∧ cF457 1741 = -58 ∧ cF457 1745 = -20 ∧ cF457 1753 = -54 ∧ cF457 1765 = -68 ∧ cF457 1769 = -100 ∧ cF457 1777 = -78 ∧ cF457 1781 = -132 ∧ cF457 1801 = -70 ∧ cF457 1805 = -38 ∧ cF457 1813 = -14 ∧ cF457 1849 = -43 ∧ cF457 1861 = -62 ∧ cF457 1873 = -66 ∧ cF457 1877 = -82 ∧ cF457 1889 = -34 ∧ cF457 1945 = -68 ∧ cF457 1961 = -28 ∧ cF457 1973 = -46 ∧ cF457 1985 = -76 ∧ cF457 1993 = -86 ∧ cF457 1997 = -58 ∧ cF457 2025 = -9 ∧ cF457 2029 = -90 ∧ cF457 2041 = -132 ∧ cF457 2045 = -12 ∧ cF457 2053 = -34 ∧ cF457 2057 = -22 ∧ cF457 2061 = -90 ∧ cF457 2069 = -50 ∧ cF457 2097 = -78 ∧ cF457 2113 = -66 ∧ cF457 2125 = -24 ∧ cF457 2137 = -58 ∧ cF457 2141 = -10 ∧ cF457 2153 = -74 ∧ cF457 2197 = -60 ∧ cF457 2209 = -47 ∧ cF457 2221 = -90 ∧ cF457 2245 = -28 ∧ cF457 2249 = -156 ∧ cF457 2269 = -74 ∧ cF457 2273 = -94 ∧ cF457 2297 = -38 ∧ cF457 2313 = -6 ∧ cF457 2349 = -90 ∧ cF457 2353 = -108 ∧ cF457 2357 = -82 ∧ cF457 2377 = -42 ∧ cF457 2405 = -24 ∧ cF457 2417 = -98 ∧ cF457 2437 = -98 ∧ cF457 2441 = -58 ∧ cF457 2465 = -40 ∧ cF457 2493 = -54 ∧ cF457 2501 = -100 ∧ cF457 2509 = -84 ∧ cF457 2525 = -2 ∧ cF457 2533 = -28 ∧ cF457 2549 = -14 ∧ cF457 2557 = -42 ∧ cF457 2593 = -34 ∧ cF457 2605 = -44 ∧ cF457 2609 = -94 ∧ cF457 2633 = -86 ∧ cF457 2637 = -102 ∧ cF457 2645 = -46 ∧ cF457 2657 = -98 ∧ cF457 2689 = -66 ∧ cF457 2701 = -12 ∧ cF457 2705 = -84 ∧ cF457 2713 = -6 ∧ cF457 2725 = -6 ∧ cF457 2729 = -10 ∧ cF457 2741 = -50 ∧ cF457 2745 = -60 ∧ cF457 2777 = -58 ∧ cF457 2789 = -34 ∧ cF457 2801 = -98 ∧ cF457 2817 = -78 ∧ cF457 2825 = -14 ∧ cF457 2857 = -102 ∧ cF457 2885 = -4 ∧ cF457 2897 = -62 ∧ cF457 2917 = -2 ∧ cF457 2925 = -18 ∧ cF457 2929 = -20 ∧ cF457 2953 = -106 ∧ cF457 2957 = -58 ∧ cF457 2965 = -92 ∧ cF457 2977 = -180 ∧ cF457 2989 = -70 ∧ cF457 3029 = -156 ∧ cF457 3041 = -110 ∧ cF457 3061 = -110 ∧ cF457 3089 = -110 ∧ cF457 3109 = -94 ∧ cF457 3137 = -2 ∧ cF457 3161 = -60 ∧ cF457 3181 = -90 ∧ cF457 3205 = -100 ∧ cF457 3209 = -106 ∧ cF457 3221 = -110 ∧ cF457 3229 = -54 ∧ cF457 3233 = -140 ∧ cF457 3253 = -114 ∧ cF457 3257 = -22 ∧ cF457 3265 = -52 ∧ cF457 3277 = -140 ∧ cF457 3293 = -20 ∧ cF457 3301 = -98 ∧ cF457 3305 = -100 ∧ cF457 3321 = -90 ∧ cF457 3341 = -12 ∧ cF457 3349 = -4 ∧ cF457 3357 = -42 ∧ cF457 3361 = -30 ∧ cF457 3365 = -92 ∧ cF457 3385 = -4 ∧ cF457 3393 = -180 ∧ cF457 3425 = -22 ∧ cF457 3481 = -59 ∧ cF457 3485 = -40 ∧ cF457 3517 = -118 ∧ cF457 3529 = -70 ∧ cF457 3541 = -50 ∧ cF457 3589 = -36 ∧ cF457 3601 = -108 ∧ cF457 3609 = -6 ∧ cF457 3613 = -86 ∧ cF457 3617 = -82 ∧ cF457 3645 = -54 ∧ cF457 3665 = -108 ∧ cF457 3697 = -98 ∧ cF457 3701 = -110 ∧ cF457 3761 = -50 ∧ cF457 3769 = -26 ∧ cF457 3785 = -36 ∧ cF457 3789 = -90 ∧ cF457 3793 = -66 ∧ cF457 3797 = -82 ∧ cF457 3805 = -76 ∧ cF457 3809 = -204 ∧ cF457 3821 = -122 ∧ cF457 3833 = -106 ∧ cF457 3845 = -100 ∧ cF457 3865 = -68 ∧ cF457 3877 = -62 ∧ cF457 3881 = -118 ∧ cF457 3897 = -102 ∧ cF457 3917 = -122 ∧ cF457 3925 = -22 ∧ cF457 3965 = -120 ∧ cF457 3969 = -63 ∧ cF457 3973 = -220 ∧ cF457 3985 = -44 ∧ cF457 4013 = -26 ∧ cF457 4021 = -78 ∧ cF457 4045 = -20 ∧ cF457 4049 = -110 ∧ cF457 4057 = -118 ∧ cF457 4069 = -156 ∧ cF457 4073 = -74 ∧ cF457 4093 = -54 ∧ cF457 4097 = -60 ∧ cF457 4129 = -46 ∧ cF457 4141 = -20 ∧ cF457 4145 = -108 ∧ cF457 4149 = -114 ∧ cF457 4157 = -118 ∧ cF457 4165 = -28 ∧ cF457 4225 = -23 ∧ cF457 4229 = -130 ∧ cF457 4265 = -92 ∧ cF457 4273 = -114 ∧ cF457 4289 = -130 ∧ cF457 4293 = -126 ∧ cF457 4297 = -122 ∧ cF457 4325 = -26 ∧ cF457 4349 = -86 :=
  ⟨cv457_1, cv457_5, cv457_9, cv457_13, cv457_17, cv457_25, cv457_29, cv457_37, cv457_41, cv457_45, cv457_49, cv457_53, cv457_61, cv457_65, cv457_73, cv457_81, cv457_85, cv457_89, cv457_97, cv457_101, cv457_109, cv457_113, cv457_117, cv457_121, cv457_125, cv457_137, cv457_145, cv457_149, cv457_153, cv457_157, cv457_169, cv457_173, cv457_181, cv457_185, cv457_193, cv457_197, cv457_205, cv457_221, cv457_225, cv457_229, cv457_233, cv457_241, cv457_245, cv457_257, cv457_261, cv457_265, cv457_269, cv457_277, cv457_281, cv457_289, cv457_293, cv457_305, cv457_313, cv457_317, cv457_325, cv457_333, cv457_337, cv457_349, cv457_353, cv457_361, cv457_365, cv457_369, cv457_373, cv457_377, cv457_389, cv457_397, cv457_401, cv457_405, cv457_409, cv457_421, cv457_425, cv457_433, cv457_441, cv457_445, cv457_449, cv457_461, cv457_477, cv457_481, cv457_485, cv457_493, cv457_505, cv457_509, cv457_521, cv457_529, cv457_533, cv457_541, cv457_545, cv457_549, cv457_557, cv457_565, cv457_569, cv457_577, cv457_585, cv457_593, cv457_601, cv457_605, cv457_613, cv457_617, cv457_625, cv457_629, cv457_637, cv457_641, cv457_653, cv457_657, cv457_661, cv457_673, cv457_677, cv457_685, cv457_689, cv457_697, cv457_701, cv457_709, cv457_725, cv457_729, cv457_733, cv457_745, cv457_757, cv457_761, cv457_765, cv457_769, cv457_773, cv457_785, cv457_793, cv457_797, cv457_801, cv457_809, cv457_821, cv457_829, cv457_833, cv457_841, cv457_845, cv457_853, cv457_857, cv457_865, cv457_873, cv457_877, cv457_881, cv457_901, cv457_905, cv457_909, cv457_925, cv457_929, cv457_937, cv457_941, cv457_949, cv457_953, cv457_961, cv457_965, cv457_977, cv457_981, cv457_985, cv457_997, cv457_1009, cv457_1013, cv457_1017, cv457_1021, cv457_1025, cv457_1033, cv457_1037, cv457_1049, cv457_1053, cv457_1061, cv457_1069, cv457_1073, cv457_1089, cv457_1093, cv457_1097, cv457_1105, cv457_1109, cv457_1117, cv457_1125, cv457_1129, cv457_1145, cv457_1153, cv457_1157, cv457_1165, cv457_1181, cv457_1189, cv457_1193, cv457_1201, cv457_1205, cv457_1213, cv457_1217, cv457_1225, cv457_1229, cv457_1233, cv457_1237, cv457_1241, cv457_1249, cv457_1261, cv457_1297, cv457_1313, cv457_1345, cv457_1369, cv457_1373, cv457_1381, cv457_1405, cv457_1413, cv457_1417, cv457_1433, cv457_1445, cv457_1453, cv457_1469, cv457_1481, cv457_1489, cv457_1493, cv457_1513, cv457_1517, cv457_1521, cv457_1525, cv457_1549, cv457_1557, cv457_1585, cv457_1609, cv457_1613, cv457_1621, cv457_1629, cv457_1649, cv457_1657, cv457_1665, cv457_1669, cv457_1685, cv457_1721, cv457_1737, cv457_1741, cv457_1745, cv457_1753, cv457_1765, cv457_1769, cv457_1777, cv457_1781, cv457_1801, cv457_1805, cv457_1813, cv457_1849, cv457_1861, cv457_1873, cv457_1877, cv457_1889, cv457_1945, cv457_1961, cv457_1973, cv457_1985, cv457_1993, cv457_1997, cv457_2025, cv457_2029, cv457_2041, cv457_2045, cv457_2053, cv457_2057, cv457_2061, cv457_2069, cv457_2097, cv457_2113, cv457_2125, cv457_2137, cv457_2141, cv457_2153, cv457_2197, cv457_2209, cv457_2221, cv457_2245, cv457_2249, cv457_2269, cv457_2273, cv457_2297, cv457_2313, cv457_2349, cv457_2353, cv457_2357, cv457_2377, cv457_2405, cv457_2417, cv457_2437, cv457_2441, cv457_2465, cv457_2493, cv457_2501, cv457_2509, cv457_2525, cv457_2533, cv457_2549, cv457_2557, cv457_2593, cv457_2605, cv457_2609, cv457_2633, cv457_2637, cv457_2645, cv457_2657, cv457_2689, cv457_2701, cv457_2705, cv457_2713, cv457_2725, cv457_2729, cv457_2741, cv457_2745, cv457_2777, cv457_2789, cv457_2801, cv457_2817, cv457_2825, cv457_2857, cv457_2885, cv457_2897, cv457_2917, cv457_2925, cv457_2929, cv457_2953, cv457_2957, cv457_2965, cv457_2977, cv457_2989, cv457_3029, cv457_3041, cv457_3061, cv457_3089, cv457_3109, cv457_3137, cv457_3161, cv457_3181, cv457_3205, cv457_3209, cv457_3221, cv457_3229, cv457_3233, cv457_3253, cv457_3257, cv457_3265, cv457_3277, cv457_3293, cv457_3301, cv457_3305, cv457_3321, cv457_3341, cv457_3349, cv457_3357, cv457_3361, cv457_3365, cv457_3385, cv457_3393, cv457_3425, cv457_3481, cv457_3485, cv457_3517, cv457_3529, cv457_3541, cv457_3589, cv457_3601, cv457_3609, cv457_3613, cv457_3617, cv457_3645, cv457_3665, cv457_3697, cv457_3701, cv457_3761, cv457_3769, cv457_3785, cv457_3789, cv457_3793, cv457_3797, cv457_3805, cv457_3809, cv457_3821, cv457_3833, cv457_3845, cv457_3865, cv457_3877, cv457_3881, cv457_3897, cv457_3917, cv457_3925, cv457_3965, cv457_3969, cv457_3973, cv457_3985, cv457_4013, cv457_4021, cv457_4045, cv457_4049, cv457_4057, cv457_4069, cv457_4073, cv457_4093, cv457_4097, cv457_4129, cv457_4141, cv457_4145, cv457_4149, cv457_4157, cv457_4165, cv457_4225, cv457_4229, cv457_4265, cv457_4273, cv457_4289, cv457_4293, cv457_4297, cv457_4325, cv457_4349⟩
def spec457 : List ℕ := [5, 9, 13, 17, 25, 29, 37, 41, 45, 49, 53, 61, 65, 73, 81, 85, 89, 97, 101, 109, 113, 117, 121, 125, 137, 145, 149, 153, 157, 169, 173, 181, 185, 193, 197, 205, 221, 225, 229, 233, 241, 245, 257, 261, 265, 269, 277, 281, 289, 293, 305, 313, 317, 325, 333, 337, 349, 353, 361, 365, 369, 373, 377, 389, 397, 401, 405, 409, 421, 425, 433, 441, 445, 449, 461, 477, 481, 485, 493, 505, 509, 521, 529, 533, 541, 545, 549, 557, 565, 569, 577, 585, 593, 601, 605, 613, 617, 625, 629, 637, 641, 653, 657, 661, 673, 677, 685, 689, 697, 701, 709, 725, 729, 733, 745, 757, 761, 765, 769, 773, 785, 793, 797, 801, 809, 821, 829, 833, 841, 845, 853, 857, 865, 873, 877, 881, 901, 905, 909, 925, 929, 937, 941, 949, 953, 961, 965, 977, 981, 985, 997, 1009, 1013, 1017, 1021, 1025, 1033, 1037, 1049, 1053, 1061, 1069, 1073, 1089, 1093, 1097, 1105, 1109, 1117, 1125, 1129, 1145, 1153, 1157, 1165, 1181, 1189, 1193, 1201, 1205, 1213, 1217, 1225, 1229, 1233, 1237, 1241, 1249, 1261, 1297, 1313, 1345, 1369, 1373, 1381, 1405, 1413, 1417, 1433, 1445, 1453, 1469, 1481, 1489, 1493, 1513, 1517, 1521, 1525, 1549, 1557, 1585, 1609, 1613, 1621, 1629, 1649, 1657, 1665, 1669, 1685, 1721, 1737, 1741, 1745, 1753, 1765, 1769, 1777, 1781, 1801, 1805, 1813, 1849, 1861, 1873, 1877, 1889, 1945, 1961, 1973, 1985, 1993, 1997, 2025, 2029, 2041, 2045, 2053, 2057, 2061, 2069, 2097, 2113, 2125, 2137, 2141, 2153, 2197, 2209, 2221, 2245, 2249, 2269, 2273, 2297, 2313, 2349, 2353, 2357, 2377, 2405, 2417, 2437, 2441, 2465, 2493, 2501, 2509, 2525, 2533, 2549, 2557, 2593, 2605, 2609, 2633, 2637, 2645, 2657, 2689, 2701, 2705, 2713, 2725, 2729, 2741, 2745, 2777, 2789, 2801, 2817, 2825, 2857, 2885, 2897, 2917, 2925, 2929, 2953, 2957, 2965, 2977, 2989, 3029, 3041, 3061, 3089, 3109, 3137, 3161, 3181, 3205, 3209, 3221, 3229, 3233, 3253, 3257, 3265, 3277, 3293, 3301, 3305, 3321, 3341, 3349, 3357, 3361, 3365, 3385, 3393, 3425, 3481, 3485, 3517, 3529, 3541, 3589, 3601, 3609, 3613, 3617, 3645, 3665, 3697, 3701, 3761, 3769, 3785, 3789, 3793, 3797, 3805, 3809, 3821, 3833, 3845, 3865, 3877, 3881, 3897, 3917, 3925, 3965, 3969, 3973, 3985, 4013, 4021, 4045, 4049, 4057, 4069, 4073, 4093, 4097, 4129, 4141, 4145, 4149, 4157, 4165, 4225, 4229, 4265, 4273, 4289, 4293, 4297, 4325, 4349]
theorem cnC457_0 : (List.range' 0 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_1 : (List.range' 25 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_2 : (List.range' 50 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_3 : (List.range' 75 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_4 : (List.range' 100 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_5 : (List.range' 125 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_6 : (List.range' 150 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_7 : (List.range' 175 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_8 : (List.range' 200 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_9 : (List.range' 225 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_10 : (List.range' 250 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_11 : (List.range' 275 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_12 : (List.range' 300 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_13 : (List.range' 325 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_14 : (List.range' 350 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_15 : (List.range' 375 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_16 : (List.range' 400 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_17 : (List.range' 425 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_18 : (List.range' 450 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_19 : (List.range' 475 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_20 : (List.range' 500 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_21 : (List.range' 525 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_22 : (List.range' 550 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_23 : (List.range' 575 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_24 : (List.range' 600 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_25 : (List.range' 625 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_26 : (List.range' 650 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_27 : (List.range' 675 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_28 : (List.range' 700 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_29 : (List.range' 725 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_30 : (List.range' 750 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_31 : (List.range' 775 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_32 : (List.range' 800 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_33 : (List.range' 825 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_34 : (List.range' 850 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_35 : (List.range' 875 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_36 : (List.range' 900 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_37 : (List.range' 925 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_38 : (List.range' 950 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_39 : (List.range' 975 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_40 : (List.range' 1000 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_41 : (List.range' 1025 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_42 : (List.range' 1050 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_43 : (List.range' 1075 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_44 : (List.range' 1100 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_45 : (List.range' 1125 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_46 : (List.range' 1150 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_47 : (List.range' 1175 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_48 : (List.range' 1200 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_49 : (List.range' 1225 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_50 : (List.range' 1250 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_51 : (List.range' 1275 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_52 : (List.range' 1300 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_53 : (List.range' 1325 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_54 : (List.range' 1350 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_55 : (List.range' 1375 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_56 : (List.range' 1400 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_57 : (List.range' 1425 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_58 : (List.range' 1450 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_59 : (List.range' 1475 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_60 : (List.range' 1500 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_61 : (List.range' 1525 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_62 : (List.range' 1550 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_63 : (List.range' 1575 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_64 : (List.range' 1600 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_65 : (List.range' 1625 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_66 : (List.range' 1650 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_67 : (List.range' 1675 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_68 : (List.range' 1700 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_69 : (List.range' 1725 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_70 : (List.range' 1750 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_71 : (List.range' 1775 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_72 : (List.range' 1800 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_73 : (List.range' 1825 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_74 : (List.range' 1850 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_75 : (List.range' 1875 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_76 : (List.range' 1900 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_77 : (List.range' 1925 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_78 : (List.range' 1950 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_79 : (List.range' 1975 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_80 : (List.range' 2000 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_81 : (List.range' 2025 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_82 : (List.range' 2050 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_83 : (List.range' 2075 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_84 : (List.range' 2100 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_85 : (List.range' 2125 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_86 : (List.range' 2150 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_87 : (List.range' 2175 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_88 : (List.range' 2200 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_89 : (List.range' 2225 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_90 : (List.range' 2250 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_91 : (List.range' 2275 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_92 : (List.range' 2300 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_93 : (List.range' 2325 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_94 : (List.range' 2350 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_95 : (List.range' 2375 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_96 : (List.range' 2400 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_97 : (List.range' 2425 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_98 : (List.range' 2450 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_99 : (List.range' 2475 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_100 : (List.range' 2500 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_101 : (List.range' 2525 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_102 : (List.range' 2550 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_103 : (List.range' 2575 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_104 : (List.range' 2600 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_105 : (List.range' 2625 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_106 : (List.range' 2650 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_107 : (List.range' 2675 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_108 : (List.range' 2700 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_109 : (List.range' 2725 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_110 : (List.range' 2750 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_111 : (List.range' 2775 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_112 : (List.range' 2800 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_113 : (List.range' 2825 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_114 : (List.range' 2850 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_115 : (List.range' 2875 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_116 : (List.range' 2900 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_117 : (List.range' 2925 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_118 : (List.range' 2950 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_119 : (List.range' 2975 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_120 : (List.range' 3000 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_121 : (List.range' 3025 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_122 : (List.range' 3050 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_123 : (List.range' 3075 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_124 : (List.range' 3100 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_125 : (List.range' 3125 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_126 : (List.range' 3150 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_127 : (List.range' 3175 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_128 : (List.range' 3200 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_129 : (List.range' 3225 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_130 : (List.range' 3250 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_131 : (List.range' 3275 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_132 : (List.range' 3300 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_133 : (List.range' 3325 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_134 : (List.range' 3350 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_135 : (List.range' 3375 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_136 : (List.range' 3400 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_137 : (List.range' 3425 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_138 : (List.range' 3450 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_139 : (List.range' 3475 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_140 : (List.range' 3500 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_141 : (List.range' 3525 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_142 : (List.range' 3550 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_143 : (List.range' 3575 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_144 : (List.range' 3600 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_145 : (List.range' 3625 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_146 : (List.range' 3650 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_147 : (List.range' 3675 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_148 : (List.range' 3700 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_149 : (List.range' 3725 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_150 : (List.range' 3750 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_151 : (List.range' 3775 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_152 : (List.range' 3800 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_153 : (List.range' 3825 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_154 : (List.range' 3850 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_155 : (List.range' 3875 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_156 : (List.range' 3900 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_157 : (List.range' 3925 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_158 : (List.range' 3950 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_159 : (List.range' 3975 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_160 : (List.range' 4000 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_161 : (List.range' 4025 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_162 : (List.range' 4050 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_163 : (List.range' 4075 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_164 : (List.range' 4100 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_165 : (List.range' 4125 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_166 : (List.range' 4150 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_167 : (List.range' 4175 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_168 : (List.range' 4200 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_169 : (List.range' 4225 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_170 : (List.range' 4250 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_171 : (List.range' 4275 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_172 : (List.range' 4300 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_173 : (List.range' 4325 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_174 : (List.range' 4350 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cnC457_175 : (List.range' 4375 25).all (fun m => spec457.contains m || decide (0 ≤ cF457 m)) = true := by
  decide +kernel
theorem cn4570 : ∀ m < 4400, m ∈ spec457 ∨ 0 ≤ cF457 m := by
  intro m hm
  have h1 : m / 25 * 25 ≤ m := by omega
  have h2 : m < m / 25 * 25 + 25 := by omega
  have hi : m / 25 < 176 := by omega
  generalize m / 25 = i at h1 h2 hi
  interval_cases i
  · exact of_chunk spec457 cF457 0 25 m cnC457_0 (by omega) (by omega)
  · exact of_chunk spec457 cF457 25 25 m cnC457_1 (by omega) (by omega)
  · exact of_chunk spec457 cF457 50 25 m cnC457_2 (by omega) (by omega)
  · exact of_chunk spec457 cF457 75 25 m cnC457_3 (by omega) (by omega)
  · exact of_chunk spec457 cF457 100 25 m cnC457_4 (by omega) (by omega)
  · exact of_chunk spec457 cF457 125 25 m cnC457_5 (by omega) (by omega)
  · exact of_chunk spec457 cF457 150 25 m cnC457_6 (by omega) (by omega)
  · exact of_chunk spec457 cF457 175 25 m cnC457_7 (by omega) (by omega)
  · exact of_chunk spec457 cF457 200 25 m cnC457_8 (by omega) (by omega)
  · exact of_chunk spec457 cF457 225 25 m cnC457_9 (by omega) (by omega)
  · exact of_chunk spec457 cF457 250 25 m cnC457_10 (by omega) (by omega)
  · exact of_chunk spec457 cF457 275 25 m cnC457_11 (by omega) (by omega)
  · exact of_chunk spec457 cF457 300 25 m cnC457_12 (by omega) (by omega)
  · exact of_chunk spec457 cF457 325 25 m cnC457_13 (by omega) (by omega)
  · exact of_chunk spec457 cF457 350 25 m cnC457_14 (by omega) (by omega)
  · exact of_chunk spec457 cF457 375 25 m cnC457_15 (by omega) (by omega)
  · exact of_chunk spec457 cF457 400 25 m cnC457_16 (by omega) (by omega)
  · exact of_chunk spec457 cF457 425 25 m cnC457_17 (by omega) (by omega)
  · exact of_chunk spec457 cF457 450 25 m cnC457_18 (by omega) (by omega)
  · exact of_chunk spec457 cF457 475 25 m cnC457_19 (by omega) (by omega)
  · exact of_chunk spec457 cF457 500 25 m cnC457_20 (by omega) (by omega)
  · exact of_chunk spec457 cF457 525 25 m cnC457_21 (by omega) (by omega)
  · exact of_chunk spec457 cF457 550 25 m cnC457_22 (by omega) (by omega)
  · exact of_chunk spec457 cF457 575 25 m cnC457_23 (by omega) (by omega)
  · exact of_chunk spec457 cF457 600 25 m cnC457_24 (by omega) (by omega)
  · exact of_chunk spec457 cF457 625 25 m cnC457_25 (by omega) (by omega)
  · exact of_chunk spec457 cF457 650 25 m cnC457_26 (by omega) (by omega)
  · exact of_chunk spec457 cF457 675 25 m cnC457_27 (by omega) (by omega)
  · exact of_chunk spec457 cF457 700 25 m cnC457_28 (by omega) (by omega)
  · exact of_chunk spec457 cF457 725 25 m cnC457_29 (by omega) (by omega)
  · exact of_chunk spec457 cF457 750 25 m cnC457_30 (by omega) (by omega)
  · exact of_chunk spec457 cF457 775 25 m cnC457_31 (by omega) (by omega)
  · exact of_chunk spec457 cF457 800 25 m cnC457_32 (by omega) (by omega)
  · exact of_chunk spec457 cF457 825 25 m cnC457_33 (by omega) (by omega)
  · exact of_chunk spec457 cF457 850 25 m cnC457_34 (by omega) (by omega)
  · exact of_chunk spec457 cF457 875 25 m cnC457_35 (by omega) (by omega)
  · exact of_chunk spec457 cF457 900 25 m cnC457_36 (by omega) (by omega)
  · exact of_chunk spec457 cF457 925 25 m cnC457_37 (by omega) (by omega)
  · exact of_chunk spec457 cF457 950 25 m cnC457_38 (by omega) (by omega)
  · exact of_chunk spec457 cF457 975 25 m cnC457_39 (by omega) (by omega)
  · exact of_chunk spec457 cF457 1000 25 m cnC457_40 (by omega) (by omega)
  · exact of_chunk spec457 cF457 1025 25 m cnC457_41 (by omega) (by omega)
  · exact of_chunk spec457 cF457 1050 25 m cnC457_42 (by omega) (by omega)
  · exact of_chunk spec457 cF457 1075 25 m cnC457_43 (by omega) (by omega)
  · exact of_chunk spec457 cF457 1100 25 m cnC457_44 (by omega) (by omega)
  · exact of_chunk spec457 cF457 1125 25 m cnC457_45 (by omega) (by omega)
  · exact of_chunk spec457 cF457 1150 25 m cnC457_46 (by omega) (by omega)
  · exact of_chunk spec457 cF457 1175 25 m cnC457_47 (by omega) (by omega)
  · exact of_chunk spec457 cF457 1200 25 m cnC457_48 (by omega) (by omega)
  · exact of_chunk spec457 cF457 1225 25 m cnC457_49 (by omega) (by omega)
  · exact of_chunk spec457 cF457 1250 25 m cnC457_50 (by omega) (by omega)
  · exact of_chunk spec457 cF457 1275 25 m cnC457_51 (by omega) (by omega)
  · exact of_chunk spec457 cF457 1300 25 m cnC457_52 (by omega) (by omega)
  · exact of_chunk spec457 cF457 1325 25 m cnC457_53 (by omega) (by omega)
  · exact of_chunk spec457 cF457 1350 25 m cnC457_54 (by omega) (by omega)
  · exact of_chunk spec457 cF457 1375 25 m cnC457_55 (by omega) (by omega)
  · exact of_chunk spec457 cF457 1400 25 m cnC457_56 (by omega) (by omega)
  · exact of_chunk spec457 cF457 1425 25 m cnC457_57 (by omega) (by omega)
  · exact of_chunk spec457 cF457 1450 25 m cnC457_58 (by omega) (by omega)
  · exact of_chunk spec457 cF457 1475 25 m cnC457_59 (by omega) (by omega)
  · exact of_chunk spec457 cF457 1500 25 m cnC457_60 (by omega) (by omega)
  · exact of_chunk spec457 cF457 1525 25 m cnC457_61 (by omega) (by omega)
  · exact of_chunk spec457 cF457 1550 25 m cnC457_62 (by omega) (by omega)
  · exact of_chunk spec457 cF457 1575 25 m cnC457_63 (by omega) (by omega)
  · exact of_chunk spec457 cF457 1600 25 m cnC457_64 (by omega) (by omega)
  · exact of_chunk spec457 cF457 1625 25 m cnC457_65 (by omega) (by omega)
  · exact of_chunk spec457 cF457 1650 25 m cnC457_66 (by omega) (by omega)
  · exact of_chunk spec457 cF457 1675 25 m cnC457_67 (by omega) (by omega)
  · exact of_chunk spec457 cF457 1700 25 m cnC457_68 (by omega) (by omega)
  · exact of_chunk spec457 cF457 1725 25 m cnC457_69 (by omega) (by omega)
  · exact of_chunk spec457 cF457 1750 25 m cnC457_70 (by omega) (by omega)
  · exact of_chunk spec457 cF457 1775 25 m cnC457_71 (by omega) (by omega)
  · exact of_chunk spec457 cF457 1800 25 m cnC457_72 (by omega) (by omega)
  · exact of_chunk spec457 cF457 1825 25 m cnC457_73 (by omega) (by omega)
  · exact of_chunk spec457 cF457 1850 25 m cnC457_74 (by omega) (by omega)
  · exact of_chunk spec457 cF457 1875 25 m cnC457_75 (by omega) (by omega)
  · exact of_chunk spec457 cF457 1900 25 m cnC457_76 (by omega) (by omega)
  · exact of_chunk spec457 cF457 1925 25 m cnC457_77 (by omega) (by omega)
  · exact of_chunk spec457 cF457 1950 25 m cnC457_78 (by omega) (by omega)
  · exact of_chunk spec457 cF457 1975 25 m cnC457_79 (by omega) (by omega)
  · exact of_chunk spec457 cF457 2000 25 m cnC457_80 (by omega) (by omega)
  · exact of_chunk spec457 cF457 2025 25 m cnC457_81 (by omega) (by omega)
  · exact of_chunk spec457 cF457 2050 25 m cnC457_82 (by omega) (by omega)
  · exact of_chunk spec457 cF457 2075 25 m cnC457_83 (by omega) (by omega)
  · exact of_chunk spec457 cF457 2100 25 m cnC457_84 (by omega) (by omega)
  · exact of_chunk spec457 cF457 2125 25 m cnC457_85 (by omega) (by omega)
  · exact of_chunk spec457 cF457 2150 25 m cnC457_86 (by omega) (by omega)
  · exact of_chunk spec457 cF457 2175 25 m cnC457_87 (by omega) (by omega)
  · exact of_chunk spec457 cF457 2200 25 m cnC457_88 (by omega) (by omega)
  · exact of_chunk spec457 cF457 2225 25 m cnC457_89 (by omega) (by omega)
  · exact of_chunk spec457 cF457 2250 25 m cnC457_90 (by omega) (by omega)
  · exact of_chunk spec457 cF457 2275 25 m cnC457_91 (by omega) (by omega)
  · exact of_chunk spec457 cF457 2300 25 m cnC457_92 (by omega) (by omega)
  · exact of_chunk spec457 cF457 2325 25 m cnC457_93 (by omega) (by omega)
  · exact of_chunk spec457 cF457 2350 25 m cnC457_94 (by omega) (by omega)
  · exact of_chunk spec457 cF457 2375 25 m cnC457_95 (by omega) (by omega)
  · exact of_chunk spec457 cF457 2400 25 m cnC457_96 (by omega) (by omega)
  · exact of_chunk spec457 cF457 2425 25 m cnC457_97 (by omega) (by omega)
  · exact of_chunk spec457 cF457 2450 25 m cnC457_98 (by omega) (by omega)
  · exact of_chunk spec457 cF457 2475 25 m cnC457_99 (by omega) (by omega)
  · exact of_chunk spec457 cF457 2500 25 m cnC457_100 (by omega) (by omega)
  · exact of_chunk spec457 cF457 2525 25 m cnC457_101 (by omega) (by omega)
  · exact of_chunk spec457 cF457 2550 25 m cnC457_102 (by omega) (by omega)
  · exact of_chunk spec457 cF457 2575 25 m cnC457_103 (by omega) (by omega)
  · exact of_chunk spec457 cF457 2600 25 m cnC457_104 (by omega) (by omega)
  · exact of_chunk spec457 cF457 2625 25 m cnC457_105 (by omega) (by omega)
  · exact of_chunk spec457 cF457 2650 25 m cnC457_106 (by omega) (by omega)
  · exact of_chunk spec457 cF457 2675 25 m cnC457_107 (by omega) (by omega)
  · exact of_chunk spec457 cF457 2700 25 m cnC457_108 (by omega) (by omega)
  · exact of_chunk spec457 cF457 2725 25 m cnC457_109 (by omega) (by omega)
  · exact of_chunk spec457 cF457 2750 25 m cnC457_110 (by omega) (by omega)
  · exact of_chunk spec457 cF457 2775 25 m cnC457_111 (by omega) (by omega)
  · exact of_chunk spec457 cF457 2800 25 m cnC457_112 (by omega) (by omega)
  · exact of_chunk spec457 cF457 2825 25 m cnC457_113 (by omega) (by omega)
  · exact of_chunk spec457 cF457 2850 25 m cnC457_114 (by omega) (by omega)
  · exact of_chunk spec457 cF457 2875 25 m cnC457_115 (by omega) (by omega)
  · exact of_chunk spec457 cF457 2900 25 m cnC457_116 (by omega) (by omega)
  · exact of_chunk spec457 cF457 2925 25 m cnC457_117 (by omega) (by omega)
  · exact of_chunk spec457 cF457 2950 25 m cnC457_118 (by omega) (by omega)
  · exact of_chunk spec457 cF457 2975 25 m cnC457_119 (by omega) (by omega)
  · exact of_chunk spec457 cF457 3000 25 m cnC457_120 (by omega) (by omega)
  · exact of_chunk spec457 cF457 3025 25 m cnC457_121 (by omega) (by omega)
  · exact of_chunk spec457 cF457 3050 25 m cnC457_122 (by omega) (by omega)
  · exact of_chunk spec457 cF457 3075 25 m cnC457_123 (by omega) (by omega)
  · exact of_chunk spec457 cF457 3100 25 m cnC457_124 (by omega) (by omega)
  · exact of_chunk spec457 cF457 3125 25 m cnC457_125 (by omega) (by omega)
  · exact of_chunk spec457 cF457 3150 25 m cnC457_126 (by omega) (by omega)
  · exact of_chunk spec457 cF457 3175 25 m cnC457_127 (by omega) (by omega)
  · exact of_chunk spec457 cF457 3200 25 m cnC457_128 (by omega) (by omega)
  · exact of_chunk spec457 cF457 3225 25 m cnC457_129 (by omega) (by omega)
  · exact of_chunk spec457 cF457 3250 25 m cnC457_130 (by omega) (by omega)
  · exact of_chunk spec457 cF457 3275 25 m cnC457_131 (by omega) (by omega)
  · exact of_chunk spec457 cF457 3300 25 m cnC457_132 (by omega) (by omega)
  · exact of_chunk spec457 cF457 3325 25 m cnC457_133 (by omega) (by omega)
  · exact of_chunk spec457 cF457 3350 25 m cnC457_134 (by omega) (by omega)
  · exact of_chunk spec457 cF457 3375 25 m cnC457_135 (by omega) (by omega)
  · exact of_chunk spec457 cF457 3400 25 m cnC457_136 (by omega) (by omega)
  · exact of_chunk spec457 cF457 3425 25 m cnC457_137 (by omega) (by omega)
  · exact of_chunk spec457 cF457 3450 25 m cnC457_138 (by omega) (by omega)
  · exact of_chunk spec457 cF457 3475 25 m cnC457_139 (by omega) (by omega)
  · exact of_chunk spec457 cF457 3500 25 m cnC457_140 (by omega) (by omega)
  · exact of_chunk spec457 cF457 3525 25 m cnC457_141 (by omega) (by omega)
  · exact of_chunk spec457 cF457 3550 25 m cnC457_142 (by omega) (by omega)
  · exact of_chunk spec457 cF457 3575 25 m cnC457_143 (by omega) (by omega)
  · exact of_chunk spec457 cF457 3600 25 m cnC457_144 (by omega) (by omega)
  · exact of_chunk spec457 cF457 3625 25 m cnC457_145 (by omega) (by omega)
  · exact of_chunk spec457 cF457 3650 25 m cnC457_146 (by omega) (by omega)
  · exact of_chunk spec457 cF457 3675 25 m cnC457_147 (by omega) (by omega)
  · exact of_chunk spec457 cF457 3700 25 m cnC457_148 (by omega) (by omega)
  · exact of_chunk spec457 cF457 3725 25 m cnC457_149 (by omega) (by omega)
  · exact of_chunk spec457 cF457 3750 25 m cnC457_150 (by omega) (by omega)
  · exact of_chunk spec457 cF457 3775 25 m cnC457_151 (by omega) (by omega)
  · exact of_chunk spec457 cF457 3800 25 m cnC457_152 (by omega) (by omega)
  · exact of_chunk spec457 cF457 3825 25 m cnC457_153 (by omega) (by omega)
  · exact of_chunk spec457 cF457 3850 25 m cnC457_154 (by omega) (by omega)
  · exact of_chunk spec457 cF457 3875 25 m cnC457_155 (by omega) (by omega)
  · exact of_chunk spec457 cF457 3900 25 m cnC457_156 (by omega) (by omega)
  · exact of_chunk spec457 cF457 3925 25 m cnC457_157 (by omega) (by omega)
  · exact of_chunk spec457 cF457 3950 25 m cnC457_158 (by omega) (by omega)
  · exact of_chunk spec457 cF457 3975 25 m cnC457_159 (by omega) (by omega)
  · exact of_chunk spec457 cF457 4000 25 m cnC457_160 (by omega) (by omega)
  · exact of_chunk spec457 cF457 4025 25 m cnC457_161 (by omega) (by omega)
  · exact of_chunk spec457 cF457 4050 25 m cnC457_162 (by omega) (by omega)
  · exact of_chunk spec457 cF457 4075 25 m cnC457_163 (by omega) (by omega)
  · exact of_chunk spec457 cF457 4100 25 m cnC457_164 (by omega) (by omega)
  · exact of_chunk spec457 cF457 4125 25 m cnC457_165 (by omega) (by omega)
  · exact of_chunk spec457 cF457 4150 25 m cnC457_166 (by omega) (by omega)
  · exact of_chunk spec457 cF457 4175 25 m cnC457_167 (by omega) (by omega)
  · exact of_chunk spec457 cF457 4200 25 m cnC457_168 (by omega) (by omega)
  · exact of_chunk spec457 cF457 4225 25 m cnC457_169 (by omega) (by omega)
  · exact of_chunk spec457 cF457 4250 25 m cnC457_170 (by omega) (by omega)
  · exact of_chunk spec457 cF457 4275 25 m cnC457_171 (by omega) (by omega)
  · exact of_chunk spec457 cF457 4300 25 m cnC457_172 (by omega) (by omega)
  · exact of_chunk spec457 cF457 4325 25 m cnC457_173 (by omega) (by omega)
  · exact of_chunk spec457 cF457 4350 25 m cnC457_174 (by omega) (by omega)
  · exact of_chunk spec457 cF457 4375 25 m cnC457_175 (by omega) (by omega)
theorem cn457 : ∀ m < 4400, m ≠ 5 → m ≠ 9 → m ≠ 13 → m ≠ 17 → m ≠ 25 → m ≠ 29 → m ≠ 37 → m ≠ 41 → m ≠ 45 → m ≠ 49 → m ≠ 53 → m ≠ 61 → m ≠ 65 → m ≠ 73 → m ≠ 81 → m ≠ 85 → m ≠ 89 → m ≠ 97 → m ≠ 101 → m ≠ 109 → m ≠ 113 → m ≠ 117 → m ≠ 121 → m ≠ 125 → m ≠ 137 → m ≠ 145 → m ≠ 149 → m ≠ 153 → m ≠ 157 → m ≠ 169 → m ≠ 173 → m ≠ 181 → m ≠ 185 → m ≠ 193 → m ≠ 197 → m ≠ 205 → m ≠ 221 → m ≠ 225 → m ≠ 229 → m ≠ 233 → m ≠ 241 → m ≠ 245 → m ≠ 257 → m ≠ 261 → m ≠ 265 → m ≠ 269 → m ≠ 277 → m ≠ 281 → m ≠ 289 → m ≠ 293 → m ≠ 305 → m ≠ 313 → m ≠ 317 → m ≠ 325 → m ≠ 333 → m ≠ 337 → m ≠ 349 → m ≠ 353 → m ≠ 361 → m ≠ 365 → m ≠ 369 → m ≠ 373 → m ≠ 377 → m ≠ 389 → m ≠ 397 → m ≠ 401 → m ≠ 405 → m ≠ 409 → m ≠ 421 → m ≠ 425 → m ≠ 433 → m ≠ 441 → m ≠ 445 → m ≠ 449 → m ≠ 461 → m ≠ 477 → m ≠ 481 → m ≠ 485 → m ≠ 493 → m ≠ 505 → m ≠ 509 → m ≠ 521 → m ≠ 529 → m ≠ 533 → m ≠ 541 → m ≠ 545 → m ≠ 549 → m ≠ 557 → m ≠ 565 → m ≠ 569 → m ≠ 577 → m ≠ 585 → m ≠ 593 → m ≠ 601 → m ≠ 605 → m ≠ 613 → m ≠ 617 → m ≠ 625 → m ≠ 629 → m ≠ 637 → m ≠ 641 → m ≠ 653 → m ≠ 657 → m ≠ 661 → m ≠ 673 → m ≠ 677 → m ≠ 685 → m ≠ 689 → m ≠ 697 → m ≠ 701 → m ≠ 709 → m ≠ 725 → m ≠ 729 → m ≠ 733 → m ≠ 745 → m ≠ 757 → m ≠ 761 → m ≠ 765 → m ≠ 769 → m ≠ 773 → m ≠ 785 → m ≠ 793 → m ≠ 797 → m ≠ 801 → m ≠ 809 → m ≠ 821 → m ≠ 829 → m ≠ 833 → m ≠ 841 → m ≠ 845 → m ≠ 853 → m ≠ 857 → m ≠ 865 → m ≠ 873 → m ≠ 877 → m ≠ 881 → m ≠ 901 → m ≠ 905 → m ≠ 909 → m ≠ 925 → m ≠ 929 → m ≠ 937 → m ≠ 941 → m ≠ 949 → m ≠ 953 → m ≠ 961 → m ≠ 965 → m ≠ 977 → m ≠ 981 → m ≠ 985 → m ≠ 997 → m ≠ 1009 → m ≠ 1013 → m ≠ 1017 → m ≠ 1021 → m ≠ 1025 → m ≠ 1033 → m ≠ 1037 → m ≠ 1049 → m ≠ 1053 → m ≠ 1061 → m ≠ 1069 → m ≠ 1073 → m ≠ 1089 → m ≠ 1093 → m ≠ 1097 → m ≠ 1105 → m ≠ 1109 → m ≠ 1117 → m ≠ 1125 → m ≠ 1129 → m ≠ 1145 → m ≠ 1153 → m ≠ 1157 → m ≠ 1165 → m ≠ 1181 → m ≠ 1189 → m ≠ 1193 → m ≠ 1201 → m ≠ 1205 → m ≠ 1213 → m ≠ 1217 → m ≠ 1225 → m ≠ 1229 → m ≠ 1233 → m ≠ 1237 → m ≠ 1241 → m ≠ 1249 → m ≠ 1261 → m ≠ 1297 → m ≠ 1313 → m ≠ 1345 → m ≠ 1369 → m ≠ 1373 → m ≠ 1381 → m ≠ 1405 → m ≠ 1413 → m ≠ 1417 → m ≠ 1433 → m ≠ 1445 → m ≠ 1453 → m ≠ 1469 → m ≠ 1481 → m ≠ 1489 → m ≠ 1493 → m ≠ 1513 → m ≠ 1517 → m ≠ 1521 → m ≠ 1525 → m ≠ 1549 → m ≠ 1557 → m ≠ 1585 → m ≠ 1609 → m ≠ 1613 → m ≠ 1621 → m ≠ 1629 → m ≠ 1649 → m ≠ 1657 → m ≠ 1665 → m ≠ 1669 → m ≠ 1685 → m ≠ 1721 → m ≠ 1737 → m ≠ 1741 → m ≠ 1745 → m ≠ 1753 → m ≠ 1765 → m ≠ 1769 → m ≠ 1777 → m ≠ 1781 → m ≠ 1801 → m ≠ 1805 → m ≠ 1813 → m ≠ 1849 → m ≠ 1861 → m ≠ 1873 → m ≠ 1877 → m ≠ 1889 → m ≠ 1945 → m ≠ 1961 → m ≠ 1973 → m ≠ 1985 → m ≠ 1993 → m ≠ 1997 → m ≠ 2025 → m ≠ 2029 → m ≠ 2041 → m ≠ 2045 → m ≠ 2053 → m ≠ 2057 → m ≠ 2061 → m ≠ 2069 → m ≠ 2097 → m ≠ 2113 → m ≠ 2125 → m ≠ 2137 → m ≠ 2141 → m ≠ 2153 → m ≠ 2197 → m ≠ 2209 → m ≠ 2221 → m ≠ 2245 → m ≠ 2249 → m ≠ 2269 → m ≠ 2273 → m ≠ 2297 → m ≠ 2313 → m ≠ 2349 → m ≠ 2353 → m ≠ 2357 → m ≠ 2377 → m ≠ 2405 → m ≠ 2417 → m ≠ 2437 → m ≠ 2441 → m ≠ 2465 → m ≠ 2493 → m ≠ 2501 → m ≠ 2509 → m ≠ 2525 → m ≠ 2533 → m ≠ 2549 → m ≠ 2557 → m ≠ 2593 → m ≠ 2605 → m ≠ 2609 → m ≠ 2633 → m ≠ 2637 → m ≠ 2645 → m ≠ 2657 → m ≠ 2689 → m ≠ 2701 → m ≠ 2705 → m ≠ 2713 → m ≠ 2725 → m ≠ 2729 → m ≠ 2741 → m ≠ 2745 → m ≠ 2777 → m ≠ 2789 → m ≠ 2801 → m ≠ 2817 → m ≠ 2825 → m ≠ 2857 → m ≠ 2885 → m ≠ 2897 → m ≠ 2917 → m ≠ 2925 → m ≠ 2929 → m ≠ 2953 → m ≠ 2957 → m ≠ 2965 → m ≠ 2977 → m ≠ 2989 → m ≠ 3029 → m ≠ 3041 → m ≠ 3061 → m ≠ 3089 → m ≠ 3109 → m ≠ 3137 → m ≠ 3161 → m ≠ 3181 → m ≠ 3205 → m ≠ 3209 → m ≠ 3221 → m ≠ 3229 → m ≠ 3233 → m ≠ 3253 → m ≠ 3257 → m ≠ 3265 → m ≠ 3277 → m ≠ 3293 → m ≠ 3301 → m ≠ 3305 → m ≠ 3321 → m ≠ 3341 → m ≠ 3349 → m ≠ 3357 → m ≠ 3361 → m ≠ 3365 → m ≠ 3385 → m ≠ 3393 → m ≠ 3425 → m ≠ 3481 → m ≠ 3485 → m ≠ 3517 → m ≠ 3529 → m ≠ 3541 → m ≠ 3589 → m ≠ 3601 → m ≠ 3609 → m ≠ 3613 → m ≠ 3617 → m ≠ 3645 → m ≠ 3665 → m ≠ 3697 → m ≠ 3701 → m ≠ 3761 → m ≠ 3769 → m ≠ 3785 → m ≠ 3789 → m ≠ 3793 → m ≠ 3797 → m ≠ 3805 → m ≠ 3809 → m ≠ 3821 → m ≠ 3833 → m ≠ 3845 → m ≠ 3865 → m ≠ 3877 → m ≠ 3881 → m ≠ 3897 → m ≠ 3917 → m ≠ 3925 → m ≠ 3965 → m ≠ 3969 → m ≠ 3973 → m ≠ 3985 → m ≠ 4013 → m ≠ 4021 → m ≠ 4045 → m ≠ 4049 → m ≠ 4057 → m ≠ 4069 → m ≠ 4073 → m ≠ 4093 → m ≠ 4097 → m ≠ 4129 → m ≠ 4141 → m ≠ 4145 → m ≠ 4149 → m ≠ 4157 → m ≠ 4165 → m ≠ 4225 → m ≠ 4229 → m ≠ 4265 → m ≠ 4273 → m ≠ 4289 → m ≠ 4293 → m ≠ 4297 → m ≠ 4325 → m ≠ 4349 → 0 ≤ cF457 m := by
  intro m hm h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35 h36 h37 h38 h39 h40 h41 h42 h43 h44 h45 h46 h47 h48 h49 h50 h51 h52 h53 h54 h55 h56 h57 h58 h59 h60 h61 h62 h63 h64 h65 h66 h67 h68 h69 h70 h71 h72 h73 h74 h75 h76 h77 h78 h79 h80 h81 h82 h83 h84 h85 h86 h87 h88 h89 h90 h91 h92 h93 h94 h95 h96 h97 h98 h99 h100 h101 h102 h103 h104 h105 h106 h107 h108 h109 h110 h111 h112 h113 h114 h115 h116 h117 h118 h119 h120 h121 h122 h123 h124 h125 h126 h127 h128 h129 h130 h131 h132 h133 h134 h135 h136 h137 h138 h139 h140 h141 h142 h143 h144 h145 h146 h147 h148 h149 h150 h151 h152 h153 h154 h155 h156 h157 h158 h159 h160 h161 h162 h163 h164 h165 h166 h167 h168 h169 h170 h171 h172 h173 h174 h175 h176 h177 h178 h179 h180 h181 h182 h183 h184 h185 h186 h187 h188 h189 h190 h191 h192 h193 h194 h195 h196 h197 h198 h199 h200 h201 h202 h203 h204 h205 h206 h207 h208 h209 h210 h211 h212 h213 h214 h215 h216 h217 h218 h219 h220 h221 h222 h223 h224 h225 h226 h227 h228 h229 h230 h231 h232 h233 h234 h235 h236 h237 h238 h239 h240 h241 h242 h243 h244 h245 h246 h247 h248 h249 h250 h251 h252 h253 h254 h255 h256 h257 h258 h259 h260 h261 h262 h263 h264 h265 h266 h267 h268 h269 h270 h271 h272 h273 h274 h275 h276 h277 h278 h279 h280 h281 h282 h283 h284 h285 h286 h287 h288 h289 h290 h291 h292 h293 h294 h295 h296 h297 h298 h299 h300 h301 h302 h303 h304 h305 h306 h307 h308 h309 h310 h311 h312 h313 h314 h315 h316 h317 h318 h319 h320 h321 h322 h323 h324 h325 h326 h327 h328 h329 h330 h331 h332 h333 h334 h335 h336 h337 h338 h339 h340 h341 h342 h343 h344 h345 h346 h347 h348 h349 h350 h351 h352 h353 h354 h355 h356 h357 h358 h359 h360 h361 h362 h363 h364 h365 h366 h367 h368 h369 h370 h371 h372 h373 h374 h375 h376 h377 h378 h379 h380 h381 h382 h383 h384 h385 h386 h387 h388 h389 h390 h391 h392 h393 h394 h395 h396 h397 h398 h399 h400 h401
  rcases cn4570 m hm with h | h
  · simp only [spec457, List.mem_cons, List.not_mem_nil, or_false] at h
    omega
  · exact h
def Lq457 (k : ℕ) : ℚ := if k = 0 then (11071 : ℚ) else if k = 4 then (1091523971 / 500000 : ℚ) else if k = 8 then (-2538875007 / 1000000 : ℚ) else if k = 12 then (-725175429 / 250000 : ℚ) else if k = 16 then (15238533 / 50000 : ℚ) else if k = 24 then (-86312377 / 500000 : ℚ) else if k = 28 then (-136757699 / 100000 : ℚ) else if k = 36 then (9283353 / 125000 : ℚ) else if k = 40 then (-2383066 / 3125 : ℚ) else if k = 44 then (-192310143 / 500000 : ℚ) else if k = 48 then (-76809887 / 200000 : ℚ) else if k = 52 then (-16679257 / 25000 : ℚ) else if k = 60 then (1689541 / 12500 : ℚ) else if k = 64 then (-2002587 / 5000 : ℚ) else if k = 72 then (-20559813 / 125000 : ℚ) else if k = 80 then (65247471 / 1000000 : ℚ) else if k = 84 then (6493037 / 250000 : ℚ) else if k = 88 then (-18177301 / 100000 : ℚ) else if k = 96 then (-67843089 / 250000 : ℚ) else if k = 100 then (4328661 / 500000 : ℚ) else if k = 108 then (337242 / 15625 : ℚ) else if k = 112 then (1439949 / 31250 : ℚ) else if k = 116 then (27162441 / 500000 : ℚ) else if k = 120 then (-51871281 / 500000 : ℚ) else if k = 124 then (-26439441 / 250000 : ℚ) else if k = 136 then (1106963 / 25000 : ℚ) else if k = 144 then (-3245277 / 25000 : ℚ) else if k = 148 then (-5372353 / 62500 : ℚ) else if k = 152 then (-8726133 / 250000 : ℚ) else if k = 156 then (15332273 / 500000 : ℚ) else if k = 168 then (13046267 / 500000 : ℚ) else if k = 172 then (6899503 / 250000 : ℚ) else if k = 180 then (8388099 / 500000 : ℚ) else if k = 184 then (874559 / 250000 : ℚ) else if k = 192 then (5404651 / 500000 : ℚ) else if k = 196 then (-3266451 / 500000 : ℚ) else if k = 204 then (-366453 / 6250 : ℚ) else if k = 220 then (-7174587 / 250000 : ℚ) else if k = 224 then (1450647 / 1000000 : ℚ) else if k = 228 then (54891 / 4000 : ℚ) else if k = 232 then (5628467 / 500000 : ℚ) else if k = 240 then (-5678343 / 100000 : ℚ) else if k = 244 then (-12674767 / 500000 : ℚ) else if k = 256 then (62937 / 100000 : ℚ) else if k = 260 then (224151 / 25000 : ℚ) else if k = 264 then (-10263659 / 250000 : ℚ) else if k = 268 then (-18309733 / 500000 : ℚ) else if k = 276 then (2197197 / 500000 : ℚ) else if k = 280 then (-1252881 / 100000 : ℚ) else if k = 288 then (-120861 / 8000 : ℚ) else if k = 292 then (3409843 / 500000 : ℚ) else if k = 304 then (173683 / 50000 : ℚ) else if k = 312 then (82173 / 20000 : ℚ) else if k = 316 then (-9982687 / 500000 : ℚ) else if k = 324 then (412311 / 500000 : ℚ) else if k = 332 then (-95487 / 20000 : ℚ) else if k = 336 then (-6936957 / 500000 : ℚ) else if k = 348 then (-7021 / 1000 : ℚ) else if k = 352 then (-361828 / 15625 : ℚ) else if k = 360 then (-2438061 / 200000 : ℚ) else if k = 364 then (-1869081 / 250000 : ℚ) else if k = 368 then (126087 / 50000 : ℚ) else if k = 372 then (281757 / 250000 : ℚ) else if k = 376 then (115671 / 25000 : ℚ) else if k = 388 then (-4469351 / 250000 : ℚ) else if k = 396 then (-1182883 / 62500 : ℚ) else if k = 400 then (59853 / 500000 : ℚ) else if k = 404 then (25839 / 25000 : ℚ) else if k = 408 then (-690123 / 250000 : ℚ) else if k = 420 then (146199 / 100000 : ℚ) else if k = 424 then (-83077 / 100000 : ℚ) else if k = 432 then (29359 / 20000 : ℚ) else if k = 440 then (41853 / 50000 : ℚ) else if k = 444 then (-183749 / 25000 : ℚ) else if k = 448 then (-2511887 / 500000 : ℚ) else if k = 460 then (62187 / 50000 : ℚ) else if k = 476 then (588483 / 500000 : ℚ) else if k = 480 then (-89607 / 25000 : ℚ) else if k = 484 then (-2629503 / 250000 : ℚ) else if k = 492 then (-139609 / 25000 : ℚ) else if k = 504 then (10721 / 125000 : ℚ) else if k = 508 then (5161 / 25000 : ℚ) else if k = 520 then (-314919 / 62500 : ℚ) else if k = 528 then (-2493407 / 500000 : ℚ) else if k = 532 then (3087 / 3125 : ℚ) else if k = 540 then (-4199811 / 500000 : ℚ) else if k = 544 then (44133 / 250000 : ℚ) else if k = 548 then (-284517 / 50000 : ℚ) else if k = 556 then (249793 / 500000 : ℚ) else if k = 564 then (85393 / 250000 : ℚ) else if k = 568 then (611 / 2000 : ℚ) else if k = 576 then (-158461 / 500000 : ℚ) else if k = 584 then (45513 / 125000 : ℚ) else if k = 592 then (-206287 / 31250 : ℚ) else if k = 600 then (8703 / 100000 : ℚ) else if k = 604 then (-1467807 / 500000 : ℚ) else if k = 612 then (33031 / 125000 : ℚ) else if k = 616 then (35549 / 125000 : ℚ) else if k = 624 then (-281561 / 125000 : ℚ) else if k = 628 then (6679 / 250000 : ℚ) else if k = 636 then (129969 / 500000 : ℚ) else if k = 640 then (-108121 / 20000 : ℚ) else if k = 652 then (-656799 / 250000 : ℚ) else if k = 656 then (4599 / 50000 : ℚ) else if k = 660 then (-96651 / 20000 : ℚ) else if k = 672 then (-4163 / 1000 : ℚ) else if k = 676 then (-88559 / 500000 : ℚ) else if k = 684 then (42823 / 250000 : ℚ) else if k = 688 then (78603 / 250000 : ℚ) else if k = 696 then (-15921 / 10000 : ℚ) else if k = 700 then (1663 / 50000 : ℚ) else if k = 708 then (288 / 3125 : ℚ) else if k = 724 then (2617 / 100000 : ℚ) else if k = 728 then (-1823013 / 1000000 : ℚ) else if k = 732 then (-71469 / 20000 : ℚ) else if k = 744 then (-218197 / 125000 : ℚ) else if k = 756 then (-529047 / 500000 : ℚ) else if k = 760 then (-547713 / 250000 : ℚ) else if k = 764 then (-169659 / 250000 : ℚ) else if k = 768 then (-55477 / 20000 : ℚ) else if k = 772 then (-925259 / 500000 : ℚ) else if k = 784 then (1551 / 25000 : ℚ) else if k = 792 then (-74307 / 25000 : ℚ) else if k = 796 then (-133727 / 125000 : ℚ) else if k = 800 then (3567 / 100000 : ℚ) else if k = 808 then (-2301 / 5000 : ℚ) else if k = 820 then (957 / 20000 : ℚ) else if k = 828 then (-283851 / 125000 : ℚ) else if k = 832 then (-289177 / 500000 : ℚ) else if k = 840 then (852 / 15625 : ℚ) else if k = 844 then (8441 / 250000 : ℚ) else if k = 852 then (-217603 / 125000 : ℚ) else if k = 856 then (9309 / 250000 : ℚ) else if k = 864 then (3809 / 125000 : ℚ) else if k = 872 then (2889 / 100000 : ℚ) else if k = 876 then (1479 / 50000 : ℚ) else if k = 880 then (-16791 / 10000 : ℚ) else if k = 900 then (-43267 / 50000 : ℚ) else if k = 904 then (3303 / 250000 : ℚ) else if k = 908 then (-89727 / 500000 : ℚ) else if k = 924 then (-28037 / 500000 : ℚ) else if k = 928 then (253 / 20000 : ℚ) else if k = 936 then (4731 / 500000 : ℚ) else if k = 940 then (-763019 / 500000 : ℚ) else if k = 948 then (387 / 50000 : ℚ) else if k = 952 then (-326339 / 500000 : ℚ) else if k = 960 then (-754447 / 1000000 : ℚ) else if k = 964 then (49 / 10000 : ℚ) else if k = 976 then (-709621 / 500000 : ℚ) else if k = 980 then (-202923 / 500000 : ℚ) else if k = 984 then (-22209 / 250000 : ℚ) else if k = 996 then (-658223 / 500000 : ℚ) else if k = 1008 then (147 / 50000 : ℚ) else if k = 1012 then (-92069 / 100000 : ℚ) else if k = 1016 then (-103551 / 125000 : ℚ) else if k = 1020 then (913 / 500000 : ℚ) else if k = 1024 then (79 / 100000 : ℚ) else if k = 1032 then (-27921 / 250000 : ℚ) else if k = 1036 then (33 / 25000 : ℚ) else if k = 1048 then (-17581 / 100000 : ℚ) else if k = 1052 then (-93609 / 100000 : ℚ) else if k = 1060 then (1457 / 500000 : ℚ) else if k = 1068 then (-213083 / 500000 : ℚ) else if k = 1072 then (-3233 / 10000 : ℚ) else if k = 1088 then (1023 / 1000000 : ℚ) else if k = 1092 then (957 / 500000 : ℚ) else if k = 1096 then (-43181 / 50000 : ℚ) else if k = 1104 then (-43479 / 125000 : ℚ) else if k = 1108 then (-143 / 200 : ℚ) else if k = 1116 then (-292383 / 500000 : ℚ) else if k = 1124 then (153 / 250000 : ℚ) else if k = 1128 then (-180657 / 250000 : ℚ) else if k = 1144 then (9 / 12500 : ℚ) else if k = 1152 then (363 / 500000 : ℚ) else if k = 1156 then (3 / 5000 : ℚ) else if k = 1164 then (13 / 31250 : ℚ) else if k = 1180 then (3 / 50000 : ℚ) else if k = 1188 then (1 / 2000 : ℚ) else if k = 1192 then (-141739 / 500000 : ℚ) else if k = 1200 then (-2659 / 5000 : ℚ) else if k = 1204 then (-15759 / 25000 : ℚ) else if k = 1212 then (81 / 500000 : ℚ) else if k = 1216 then (93 / 500000 : ℚ) else if k = 1224 then (7 / 500000 : ℚ) else if k = 1228 then (-17087 / 25000 : ℚ) else if k = 1232 then (-318351 / 500000 : ℚ) else if k = 1236 then (-85779 / 500000 : ℚ) else if k = 1240 then (-14127 / 125000 : ℚ) else if k = 1248 then (3 / 100000 : ℚ) else if k = 1260 then (27 / 250000 : ℚ) else if k = 1296 then (-1599 / 100000 : ℚ) else if k = 1312 then (-22917 / 250000 : ℚ) else if k = 1344 then (-90831 / 250000 : ℚ) else if k = 1368 then (-215919 / 1000000 : ℚ) else if k = 1372 then (-239501 / 500000 : ℚ) else if k = 1380 then (-3801 / 20000 : ℚ) else if k = 1404 then (-5943 / 50000 : ℚ) else if k = 1412 then (-192027 / 500000 : ℚ) else if k = 1416 then (-51831 / 250000 : ℚ) else if k = 1432 then (-51097 / 125000 : ℚ) else if k = 1444 then (-17407 / 125000 : ℚ) else if k = 1452 then (-492 / 15625 : ℚ) else if k = 1468 then (-1323 / 3125 : ℚ) else if k = 1480 then (-3423 / 10000 : ℚ) else if k = 1488 then (-79101 / 250000 : ℚ) else if k = 1492 then (-16611 / 250000 : ℚ) else if k = 1512 then (-4519 / 50000 : ℚ) else if k = 1516 then (-179 / 2000 : ℚ) else if k = 1520 then (-305739 / 1000000 : ℚ) else if k = 1524 then (-4389 / 100000 : ℚ) else if k = 1548 then (-29001 / 100000 : ℚ) else if k = 1556 then (-31707 / 100000 : ℚ) else if k = 1584 then (-20933 / 125000 : ℚ) else if k = 1608 then (-10803 / 500000 : ℚ) else if k = 1612 then (-2899 / 31250 : ℚ) else if k = 1620 then (-136617 / 500000 : ℚ) else if k = 1628 then (-1161 / 6250 : ℚ) else if k = 1648 then (-29601 / 250000 : ℚ) else if k = 1656 then (-61389 / 500000 : ℚ) else if k = 1664 then (-4761 / 125000 : ℚ) else if k = 1668 then (-4719 / 50000 : ℚ) else if k = 1684 then (-13671 / 125000 : ℚ) else if k = 1720 then (-3091 / 50000 : ℚ) else if k = 1736 then (-14259 / 125000 : ℚ) else if k = 1740 then (-78097 / 500000 : ℚ) else if k = 1744 then (-2671 / 50000 : ℚ) else if k = 1752 then (-35451 / 250000 : ℚ) else if k = 1764 then (-43537 / 250000 : ℚ) else if k = 1768 then (-127 / 500 : ℚ) else if k = 1776 then (-48711 / 250000 : ℚ) else if k = 1780 then (-40887 / 125000 : ℚ) else if k = 1800 then (-8323 / 50000 : ℚ) else if k = 1804 then (-44821 / 500000 : ℚ) else if k = 1812 then (-16247 / 500000 : ℚ) else if k = 1848 then (-1161 / 12500 : ℚ) else if k = 1860 then (-65379 / 500000 : ℚ) else if k = 1872 then (-3399 / 25000 : ℚ) else if k = 1876 then (-20951 / 125000 : ℚ) else if k = 1888 then (-33949 / 500000 : ℚ) else if k = 1944 then (-6103 / 50000 : ℚ) else if k = 1960 then (-6097 / 125000 : ℚ) else if k = 1972 then (-39169 / 500000 : ℚ) else if k = 1984 then (-15827 / 125000 : ℚ) else if k = 1992 then (-35303 / 250000 : ℚ) else if k = 1996 then (-4727 / 50000 : ℚ) else if k = 2024 then (-13941 / 1000000 : ℚ) else if k = 2028 then (-6921 / 50000 : ℚ) else if k = 2040 then (-9933 / 50000 : ℚ) else if k = 2044 then (-897 / 50000 : ℚ) else if k = 2052 then (-12529 / 250000 : ℚ) else if k = 2056 then (-16093 / 500000 : ℚ) else if k = 2060 then (-13077 / 100000 : ℚ) else if k = 2068 then (-1433 / 20000 : ℚ) else if k = 2096 then (-13299 / 125000 : ℚ) else if k = 2112 then (-43791 / 500000 : ℚ) else if k = 2124 then (-39 / 1250 : ℚ) else if k = 2136 then (-18473 / 250000 : ℚ) else if k = 2140 then (-253 / 20000 : ℚ) else if k = 2152 then (-1147 / 12500 : ℚ) else if k = 2196 then (-216 / 3125 : ℚ) else if k = 2208 then (-53063 / 1000000 : ℚ) else if k = 2220 then (-2493 / 25000 : ℚ) else if k = 2244 then (-1491 / 50000 : ℚ) else if k = 2248 then (-20631 / 125000 : ℚ) else if k = 2268 then (-1517 / 20000 : ℚ) else if k = 2272 then (-47893 / 500000 : ℚ) else if k = 2296 then (-18639 / 500000 : ℚ) else if k = 2312 then (-717 / 125000 : ℚ) else if k = 2348 then (-1017 / 12500 : ℚ) else if k = 2352 then (-24273 / 250000 : ℚ) else if k = 2356 then (-36613 / 500000 : ℚ) else if k = 2376 then (-18207 / 500000 : ℚ) else if k = 2404 then (-2493 / 125000 : ℚ) else if k = 2416 then (-2499 / 31250 : ℚ) else if k = 2436 then (-38563 / 500000 : ℚ) else if k = 2440 then (-22649 / 500000 : ℚ) else if k = 2464 then (-373 / 12500 : ℚ) else if k = 2492 then (-4779 / 125000 : ℚ) else if k = 2500 then (-697 / 10000 : ℚ) else if k = 2508 then (-14427 / 250000 : ℚ) else if k = 2524 then (-667 / 500000 : ℚ) else if k = 2532 then (-4599 / 250000 : ℚ) else if k = 2548 then (-2233 / 250000 : ℚ) else if k = 2556 then (-13209 / 500000 : ℚ) else if k = 2592 then (-10013 / 500000 : ℚ) else if k = 2604 then (-396 / 15625 : ℚ) else if k = 2608 then (-6721 / 125000 : ℚ) else if k = 2632 then (-5891 / 125000 : ℚ) else if k = 2636 then (-867 / 15625 : ℚ) else if k = 2644 then (-1541 / 62500 : ℚ) else if k = 2656 then (-1029 / 20000 : ℚ) else if k = 2688 then (-1023 / 31250 : ℚ) else if k = 2700 then (-729 / 125000 : ℚ) else if k = 2704 then (-10143 / 250000 : ℚ) else if k = 2712 then (-357 / 125000 : ℚ) else if k = 2724 then (-699 / 250000 : ℚ) else if k = 2728 then (-463 / 100000 : ℚ) else if k = 2740 then (-227 / 10000 : ℚ) else if k = 2744 then (-1353 / 50000 : ℚ) else if k = 2776 then (-12383 / 500000 : ℚ) else if k = 2788 then (-3553 / 250000 : ℚ) else if k = 2800 then (-2009 / 50000 : ℚ) else if k = 2816 then (-15561 / 500000 : ℚ) else if k = 2824 then (-1379 / 250000 : ℚ) else if k = 2856 then (-19023 / 500000 : ℚ) else if k = 2884 then (-89 / 62500 : ℚ) else if k = 2896 then (-217 / 10000 : ℚ) else if k = 2916 then (-169 / 250000 : ℚ) else if k = 2924 then (-1503 / 250000 : ℚ) else if k = 2928 then (-83 / 12500 : ℚ) else if k = 2952 then (-16907 / 500000 : ℚ) else if k = 2956 then (-9193 / 500000 : ℚ) else if k = 2964 then (-7199 / 250000 : ℚ) else if k = 2976 then (-2763 / 50000 : ℚ) else if k = 2988 then (-1057 / 50000 : ℚ) else if k = 3028 then (-11037 / 250000 : ℚ) else if k = 3040 then (-1529 / 50000 : ℚ) else if k = 3060 then (-2959 / 100000 : ℚ) else if k = 3088 then (-1419 / 50000 : ℚ) else if k = 3108 then (-47 / 2000 : ℚ) else if k = 3136 then (-3 / 6250 : ℚ) else if k = 3160 then (-693 / 50000 : ℚ) else if k = 3180 then (-81 / 4000 : ℚ) else if k = 3204 then (-217 / 10000 : ℚ) else if k = 3208 then (-1431 / 62500 : ℚ) else if k = 3220 then (-583 / 25000 : ℚ) else if k = 3228 then (-5643 / 500000 : ℚ) else if k = 3232 then (-91 / 3125 : ℚ) else if k = 3252 then (-5757 / 250000 : ℚ) else if k = 3256 then (-2211 / 500000 : ℚ) else if k = 3264 then (-2587 / 250000 : ℚ) else if k = 3276 then (-273 / 10000 : ℚ) else if k = 3292 then (-191 / 50000 : ℚ) else if k = 3300 then (-2303 / 125000 : ℚ) else if k = 3304 then (-187 / 10000 : ℚ) else if k = 3320 then (-1647 / 100000 : ℚ) else if k = 3340 then (-267 / 125000 : ℚ) else if k = 3348 then (-11 / 15625 : ℚ) else if k = 3356 then (-1827 / 250000 : ℚ) else if k = 3360 then (-519 / 100000 : ℚ) else if k = 3364 then (-989 / 62500 : ℚ) else if k = 3384 then (-167 / 250000 : ℚ) else if k = 3392 then (-297 / 10000 : ℚ) else if k = 3424 then (-869 / 250000 : ℚ) else if k = 3480 then (-4307 / 500000 : ℚ) else if k = 3484 then (-73 / 12500 : ℚ) else if k = 3516 then (-8201 / 500000 : ℚ) else if k = 3528 then (-959 / 100000 : ℚ) else if k = 3540 then (-27 / 4000 : ℚ) else if k = 3588 then (-1143 / 250000 : ℚ) else if k = 3600 then (-27 / 2000 : ℚ) else if k = 3608 then (-369 / 500000 : ℚ) else if k = 3612 then (-5289 / 500000 : ℚ) else if k = 3616 then (-2501 / 250000 : ℚ) else if k = 3644 then (-1593 / 250000 : ℚ) else if k = 3664 then (-621 / 50000 : ℚ) else if k = 3696 then (-539 / 50000 : ℚ) else if k = 3700 then (-1199 / 100000 : ℚ) else if k = 3760 then (-101 / 20000 : ℚ) else if k = 3768 then (-13 / 5000 : ℚ) else if k = 3784 then (-441 / 125000 : ℚ) else if k = 3788 then (-441 / 50000 : ℚ) else if k = 3792 then (-3201 / 500000 : ℚ) else if k = 3796 then (-3977 / 500000 : ℚ) else if k = 3804 then (-114 / 15625 : ℚ) else if k = 3808 then (-969 / 50000 : ℚ) else if k = 3820 then (-2867 / 250000 : ℚ) else if k = 3832 then (-4929 / 500000 : ℚ) else if k = 3844 then (-91 / 10000 : ℚ) else if k = 3864 then (-1513 / 250000 : ℚ) else if k = 3876 then (-341 / 62500 : ℚ) else if k = 3880 then (-5133 / 500000 : ℚ) else if k = 3896 then (-2193 / 250000 : ℚ) else if k = 3916 then (-1281 / 125000 : ℚ) else if k = 3924 then (-913 / 500000 : ℚ) else if k = 3964 then (-237 / 25000 : ℚ) else if k = 3968 then (-2457 / 500000 : ℚ) else if k = 3972 then (-429 / 25000 : ℚ) else if k = 3984 then (-847 / 250000 : ℚ) else if k = 4012 then (-481 / 250000 : ℚ) else if k = 4020 then (-1443 / 250000 : ℚ) else if k = 4044 then (-9 / 6250 : ℚ) else if k = 4048 then (-781 / 100000 : ℚ) else if k = 4056 then (-4189 / 500000 : ℚ) else if k = 4068 then (-273 / 25000 : ℚ) else if k = 4072 then (-2553 / 500000 : ℚ) else if k = 4092 then (-459 / 125000 : ℚ) else if k = 4096 then (-201 / 50000 : ℚ) else if k = 4128 then (-299 / 100000 : ℚ) else if k = 4140 then (-4 / 3125 : ℚ) else if k = 4144 then (-108 / 15625 : ℚ) else if k = 4148 then (-3591 / 500000 : ℚ) else if k = 4156 then (-3717 / 500000 : ℚ) else if k = 4164 then (-217 / 125000 : ℚ) else if k = 4224 then (-667 / 500000 : ℚ) else if k = 4228 then (-377 / 50000 : ℚ) else if k = 4264 then (-161 / 31250 : ℚ) else if k = 4272 then (-627 / 100000 : ℚ) else if k = 4288 then (-351 / 50000 : ℚ) else if k = 4292 then (-1701 / 250000 : ℚ) else if k = 4296 then (-1647 / 250000 : ℚ) else if k = 4324 then (-169 / 125000 : ℚ) else if k = 4348 then (-2193 / 500000 : ℚ) else 0
theorem Lsum457 : ∑ k ∈ Finset.range 4399, Lq457 k = (3015397469 / 1000000 : ℚ) := by
  decide +kernel
set_option maxHeartbeats 0 in
theorem head457 (c : ℝ) (hc1 : (121523 / 50000000 : ℝ) ≤ c) (hc2 : c ≤ (1215231 / 500000000 : ℝ)) :
    (1000 : ℝ) ≤ ∑ k ∈ Finset.range 4399, (((EnT41.EnQ 457).LFunction (k + 1) : ℤ) : ℝ) *
      ∫ t in Ioi (1 : ℝ), Real.log t ^ 2 * Real.exp (-(c * (k + 1) * t)) := by
  have hc : 0 < c := by linarith
  set w : ℕ → ℝ := fun k => ∫ t in Ioi (1 : ℝ), Real.log t ^ 2 * Real.exp (-(c * (k + 1) * t)) with hwdef
  set a : ℕ → ℝ := fun k => (((EnT41.EnQ 457).LFunction (k + 1) : ℤ) : ℝ) with hadef
  have hw0 : ∀ k, 0 ≤ w k := fun k =>
    setIntegral_nonneg measurableSet_Ioi fun t _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have ha : ∀ k, a k = (cF457 (k + 1) : ℝ) := fun k => by
    simp only [hadef]; rw [aval457 (k + 1) (Nat.succ_ne_zero k)]
  obtain ⟨v1, v5, v9, v13, v17, v25, v29, v37, v41, v45, v49, v53, v61, v65, v73, v81, v85, v89, v97, v101, v109, v113, v117, v121, v125, v137, v145, v149, v153, v157, v169, v173, v181, v185, v193, v197, v205, v221, v225, v229, v233, v241, v245, v257, v261, v265, v269, v277, v281, v289, v293, v305, v313, v317, v325, v333, v337, v349, v353, v361, v365, v369, v373, v377, v389, v397, v401, v405, v409, v421, v425, v433, v441, v445, v449, v461, v477, v481, v485, v493, v505, v509, v521, v529, v533, v541, v545, v549, v557, v565, v569, v577, v585, v593, v601, v605, v613, v617, v625, v629, v637, v641, v653, v657, v661, v673, v677, v685, v689, v697, v701, v709, v725, v729, v733, v745, v757, v761, v765, v769, v773, v785, v793, v797, v801, v809, v821, v829, v833, v841, v845, v853, v857, v865, v873, v877, v881, v901, v905, v909, v925, v929, v937, v941, v949, v953, v961, v965, v977, v981, v985, v997, v1009, v1013, v1017, v1021, v1025, v1033, v1037, v1049, v1053, v1061, v1069, v1073, v1089, v1093, v1097, v1105, v1109, v1117, v1125, v1129, v1145, v1153, v1157, v1165, v1181, v1189, v1193, v1201, v1205, v1213, v1217, v1225, v1229, v1233, v1237, v1241, v1249, v1261, v1297, v1313, v1345, v1369, v1373, v1381, v1405, v1413, v1417, v1433, v1445, v1453, v1469, v1481, v1489, v1493, v1513, v1517, v1521, v1525, v1549, v1557, v1585, v1609, v1613, v1621, v1629, v1649, v1657, v1665, v1669, v1685, v1721, v1737, v1741, v1745, v1753, v1765, v1769, v1777, v1781, v1801, v1805, v1813, v1849, v1861, v1873, v1877, v1889, v1945, v1961, v1973, v1985, v1993, v1997, v2025, v2029, v2041, v2045, v2053, v2057, v2061, v2069, v2097, v2113, v2125, v2137, v2141, v2153, v2197, v2209, v2221, v2245, v2249, v2269, v2273, v2297, v2313, v2349, v2353, v2357, v2377, v2405, v2417, v2437, v2441, v2465, v2493, v2501, v2509, v2525, v2533, v2549, v2557, v2593, v2605, v2609, v2633, v2637, v2645, v2657, v2689, v2701, v2705, v2713, v2725, v2729, v2741, v2745, v2777, v2789, v2801, v2817, v2825, v2857, v2885, v2897, v2917, v2925, v2929, v2953, v2957, v2965, v2977, v2989, v3029, v3041, v3061, v3089, v3109, v3137, v3161, v3181, v3205, v3209, v3221, v3229, v3233, v3253, v3257, v3265, v3277, v3293, v3301, v3305, v3321, v3341, v3349, v3357, v3361, v3365, v3385, v3393, v3425, v3481, v3485, v3517, v3529, v3541, v3589, v3601, v3609, v3613, v3617, v3645, v3665, v3697, v3701, v3761, v3769, v3785, v3789, v3793, v3797, v3805, v3809, v3821, v3833, v3845, v3865, v3877, v3881, v3897, v3917, v3925, v3965, v3969, v3973, v3985, v4013, v4021, v4045, v4049, v4057, v4069, v4073, v4093, v4097, v4129, v4141, v4145, v4149, v4157, v4165, v4225, v4229, v4265, v4273, v4289, v4293, v4297, v4325, v4349⟩ := cv457
  have Wb : ∀ k j : ℕ, w k ≤ (1 / (1 + ((k : ℝ) + 1) * (121523 / 50000000 : ℝ) + (((k : ℝ) + 1) * (121523 / 50000000 : ℝ)) ^ 2 / 2)) *
      ((((j : ℝ) * (6931471808 / 10 ^ 10) - 1 + 1 / 2 ^ j)) ^ 2 / (((k : ℝ) + 1) * (121523 / 50000000 : ℝ)) +
        3 * ((j : ℝ) * (6931471808 / 10 ^ 10) - 1 + 1 / 2 ^ j) / (2 ^ j * (((k : ℝ) + 1) * (121523 / 50000000 : ℝ)) ^ 2) +
        4 / ((2 ^ j) ^ 2 * (((k : ℝ) + 1) * (121523 / 50000000 : ℝ)) ^ 3)) := by
    intro k j
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    exact w2_U (c * (k + 1)) (((k : ℝ) + 1) * (121523 / 50000000 : ℝ)) j (by positivity) (by nlinarith)
  have Lw : ∀ k J : ℕ, ((k : ℝ) + 1) * (1215231 / 500000000 : ℝ) * 2 ^ J ≤ 8 →
      (∑ j ∈ Finset.range J, (6931471803 / 10 ^ 10 : ℝ) ^ 2 * (2 * (j : ℝ) + 1) *
        (1 - ((k : ℝ) + 1) * (1215231 / 500000000 : ℝ) * 2 ^ (j + 1) / 8) ^ 8) / (((k : ℝ) + 1) * (1215231 / 500000000 : ℝ)) ≤ w k := by
    intro k J hJ
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    exact w2_L (c * (k + 1)) (((k : ℝ) + 1) * (1215231 / 500000000 : ℝ)) J (by positivity) (by nlinarith) hJ
  have W0 : (11071 : ℝ) ≤ w 0 :=
    le_trans (by norm_num [Finset.sum_range_succ]) (Lw 0 11 (by norm_num))
  have W8 : w 8 ≤ (846291669 / 1000000 : ℝ) := le_trans (Wb 8 6) (by norm_num)
  have W12 : w 12 ≤ (241725143 / 500000 : ℝ) := le_trans (Wb 12 6) (by norm_num)
  have W24 : w 24 ≤ (86312377 / 500000 : ℝ) := le_trans (Wb 24 5) (by norm_num)
  have W28 : w 28 ≤ (136757699 / 1000000 : ℝ) := le_trans (Wb 28 5) (by norm_num)
  have W40 : w 40 ≤ (1191533 / 15625 : ℝ) := le_trans (Wb 40 4) (by norm_num)
  have W44 : w 44 ≤ (64103381 / 1000000 : ℝ) := le_trans (Wb 44 4) (by norm_num)
  have W48 : w 48 ≤ (10972841 / 200000 : ℝ) := le_trans (Wb 48 4) (by norm_num)
  have W52 : w 52 ≤ (2382751 / 50000 : ℝ) := le_trans (Wb 52 4) (by norm_num)
  have W64 : w 64 ≤ (667529 / 20000 : ℝ) := le_trans (Wb 64 4) (by norm_num)
  have W72 : w 72 ≤ (6853271 / 250000 : ℝ) := le_trans (Wb 72 4) (by norm_num)
  have W88 : w 88 ≤ (18177301 / 1000000 : ℝ) := le_trans (Wb 88 3) (by norm_num)
  have W96 : w 96 ≤ (7538121 / 500000 : ℝ) := le_trans (Wb 96 3) (by norm_num)
  have W120 : w 120 ≤ (4715571 / 500000 : ℝ) := le_trans (Wb 120 3) (by norm_num)
  have W124 : w 124 ≤ (8813147 / 1000000 : ℝ) := le_trans (Wb 124 3) (by norm_num)
  have W144 : w 144 ≤ (3245277 / 500000 : ℝ) := le_trans (Wb 144 3) (by norm_num)
  have W148 : w 148 ≤ (767479 / 125000 : ℝ) := le_trans (Wb 148 3) (by norm_num)
  have W152 : w 152 ≤ (2908711 / 500000 : ℝ) := le_trans (Wb 152 3) (by norm_num)
  have W196 : w 196 ≤ (3266451 / 1000000 : ℝ) := le_trans (Wb 196 2) (by norm_num)
  have W204 : w 204 ≤ (366453 / 125000 : ℝ) := le_trans (Wb 204 2) (by norm_num)
  have W220 : w 220 ≤ (2391529 / 1000000 : ℝ) := le_trans (Wb 220 2) (by norm_num)
  have W240 : w 240 ≤ (1892781 / 1000000 : ℝ) := le_trans (Wb 240 2) (by norm_num)
  have W244 : w 244 ≤ (1810681 / 1000000 : ℝ) := le_trans (Wb 244 2) (by norm_num)
  have W264 : w 264 ≤ (1466237 / 1000000 : ℝ) := le_trans (Wb 264 2) (by norm_num)
  have W268 : w 268 ≤ (1408441 / 1000000 : ℝ) := le_trans (Wb 268 2) (by norm_num)
  have W280 : w 280 ≤ (1252881 / 1000000 : ℝ) := le_trans (Wb 280 2) (by norm_num)
  have W288 : w 288 ≤ (9297 / 8000 : ℝ) := le_trans (Wb 288 2) (by norm_num)
  have W316 : w 316 ≤ (907517 / 1000000 : ℝ) := le_trans (Wb 316 2) (by norm_num)
  have W332 : w 332 ≤ (31829 / 40000 : ℝ) := le_trans (Wb 332 2) (by norm_num)
  have W336 : w 336 ≤ (770773 / 1000000 : ℝ) := le_trans (Wb 336 2) (by norm_num)
  have W348 : w 348 ≤ (7021 / 10000 : ℝ) := le_trans (Wb 348 2) (by norm_num)
  have W352 : w 352 ≤ (10642 / 15625 : ℝ) := le_trans (Wb 352 2) (by norm_num)
  have W360 : w 360 ≤ (128319 / 200000 : ℝ) := le_trans (Wb 360 2) (by norm_num)
  have W364 : w 364 ≤ (623027 / 1000000 : ℝ) := le_trans (Wb 364 2) (by norm_num)
  have W388 : w 388 ≤ (262903 / 500000 : ℝ) := le_trans (Wb 388 2) (by norm_num)
  have W396 : w 396 ≤ (62257 / 125000 : ℝ) := le_trans (Wb 396 2) (by norm_num)
  have W408 : w 408 ≤ (230041 / 500000 : ℝ) := le_trans (Wb 408 2) (by norm_num)
  have W424 : w 424 ≤ (83077 / 200000 : ℝ) := le_trans (Wb 424 2) (by norm_num)
  have W444 : w 444 ≤ (183749 / 500000 : ℝ) := le_trans (Wb 444 2) (by norm_num)
  have W448 : w 448 ≤ (358841 / 1000000 : ℝ) := le_trans (Wb 448 2) (by norm_num)
  have W480 : w 480 ≤ (29869 / 100000 : ℝ) := le_trans (Wb 480 2) (by norm_num)
  have W484 : w 484 ≤ (292167 / 1000000 : ℝ) := le_trans (Wb 484 2) (by norm_num)
  have W492 : w 492 ≤ (139609 / 500000 : ℝ) := le_trans (Wb 492 1) (by norm_num)
  have W520 : w 520 ≤ (28629 / 125000 : ℝ) := le_trans (Wb 520 1) (by norm_num)
  have W528 : w 528 ≤ (108409 / 500000 : ℝ) := le_trans (Wb 528 1) (by norm_num)
  have W540 : w 540 ≤ (199991 / 1000000 : ℝ) := le_trans (Wb 540 1) (by norm_num)
  have W548 : w 548 ≤ (94839 / 500000 : ℝ) := le_trans (Wb 548 1) (by norm_num)
  have W576 : w 576 ≤ (158461 / 1000000 : ℝ) := le_trans (Wb 576 1) (by norm_num)
  have W592 : w 592 ≤ (8969 / 62500 : ℝ) := le_trans (Wb 592 1) (by norm_num)
  have W604 : w 604 ≤ (133437 / 1000000 : ℝ) := le_trans (Wb 604 1) (by norm_num)
  have W624 : w 624 ≤ (14819 / 125000 : ℝ) := le_trans (Wb 624 1) (by norm_num)
  have W640 : w 640 ≤ (108121 / 1000000 : ℝ) := le_trans (Wb 640 1) (by norm_num)
  have W652 : w 652 ≤ (50523 / 500000 : ℝ) := le_trans (Wb 652 1) (by norm_num)
  have W660 : w 660 ≤ (96651 / 1000000 : ℝ) := le_trans (Wb 660 1) (by norm_num)
  have W672 : w 672 ≤ (181 / 2000 : ℝ) := le_trans (Wb 672 1) (by norm_num)
  have W676 : w 676 ≤ (88559 / 1000000 : ℝ) := le_trans (Wb 676 1) (by norm_num)
  have W696 : w 696 ≤ (15921 / 200000 : ℝ) := le_trans (Wb 696 1) (by norm_num)
  have W728 : w 728 ≤ (67519 / 1000000 : ℝ) := le_trans (Wb 728 1) (by norm_num)
  have W732 : w 732 ≤ (2647 / 40000 : ℝ) := le_trans (Wb 732 1) (by norm_num)
  have W744 : w 744 ≤ (31171 / 500000 : ℝ) := le_trans (Wb 744 1) (by norm_num)
  have W756 : w 756 ≤ (58783 / 1000000 : ℝ) := le_trans (Wb 756 1) (by norm_num)
  have W760 : w 760 ≤ (28827 / 500000 : ℝ) := le_trans (Wb 760 1) (by norm_num)
  have W764 : w 764 ≤ (56553 / 1000000 : ℝ) := le_trans (Wb 764 1) (by norm_num)
  have W768 : w 768 ≤ (55477 / 1000000 : ℝ) := le_trans (Wb 768 1) (by norm_num)
  have W772 : w 772 ≤ (54427 / 1000000 : ℝ) := le_trans (Wb 772 1) (by norm_num)
  have W792 : w 792 ≤ (24769 / 500000 : ℝ) := le_trans (Wb 792 1) (by norm_num)
  have W796 : w 796 ≤ (12157 / 250000 : ℝ) := le_trans (Wb 796 1) (by norm_num)
  have W808 : w 808 ≤ (2301 / 50000 : ℝ) := le_trans (Wb 808 1) (by norm_num)
  have W828 : w 828 ≤ (10513 / 250000 : ℝ) := le_trans (Wb 828 1) (by norm_num)
  have W832 : w 832 ≤ (41311 / 1000000 : ℝ) := le_trans (Wb 832 1) (by norm_num)
  have W852 : w 852 ≤ (9461 / 250000 : ℝ) := le_trans (Wb 852 1) (by norm_num)
  have W880 : w 880 ≤ (16791 / 500000 : ℝ) := le_trans (Wb 880 1) (by norm_num)
  have W900 : w 900 ≤ (6181 / 200000 : ℝ) := le_trans (Wb 900 1) (by norm_num)
  have W908 : w 908 ≤ (29909 / 1000000 : ℝ) := le_trans (Wb 908 1) (by norm_num)
  have W924 : w 924 ≤ (28037 / 1000000 : ℝ) := le_trans (Wb 924 1) (by norm_num)
  have W940 : w 940 ≤ (26311 / 1000000 : ℝ) := le_trans (Wb 940 1) (by norm_num)
  have W952 : w 952 ≤ (25103 / 1000000 : ℝ) := le_trans (Wb 952 1) (by norm_num)
  have W960 : w 960 ≤ (24337 / 1000000 : ℝ) := le_trans (Wb 960 1) (by norm_num)
  have W976 : w 976 ≤ (22891 / 1000000 : ℝ) := le_trans (Wb 976 1) (by norm_num)
  have W980 : w 980 ≤ (22547 / 1000000 : ℝ) := le_trans (Wb 980 1) (by norm_num)
  have W984 : w 984 ≤ (22209 / 1000000 : ℝ) := le_trans (Wb 984 1) (by norm_num)
  have W996 : w 996 ≤ (21233 / 1000000 : ℝ) := le_trans (Wb 996 1) (by norm_num)
  have W1012 : w 1012 ≤ (4003 / 200000 : ℝ) := le_trans (Wb 1012 1) (by norm_num)
  have W1016 : w 1016 ≤ (4931 / 250000 : ℝ) := le_trans (Wb 1016 1) (by norm_num)
  have W1032 : w 1032 ≤ (9307 / 500000 : ℝ) := le_trans (Wb 1032 1) (by norm_num)
  have W1048 : w 1048 ≤ (17581 / 1000000 : ℝ) := le_trans (Wb 1048 1) (by norm_num)
  have W1052 : w 1052 ≤ (3467 / 200000 : ℝ) := le_trans (Wb 1052 1) (by norm_num)
  have W1068 : w 1068 ≤ (16391 / 1000000 : ℝ) := le_trans (Wb 1068 1) (by norm_num)
  have W1072 : w 1072 ≤ (3233 / 200000 : ℝ) := le_trans (Wb 1072 1) (by norm_num)
  have W1096 : w 1096 ≤ (1489 / 100000 : ℝ) := le_trans (Wb 1096 1) (by norm_num)
  have W1104 : w 1104 ≤ (14493 / 1000000 : ℝ) := le_trans (Wb 1104 1) (by norm_num)
  have W1108 : w 1108 ≤ (143 / 10000 : ℝ) := le_trans (Wb 1108 1) (by norm_num)
  have W1116 : w 1116 ≤ (13923 / 1000000 : ℝ) := le_trans (Wb 1116 1) (by norm_num)
  have W1128 : w 1128 ≤ (6691 / 500000 : ℝ) := le_trans (Wb 1128 1) (by norm_num)
  have W1192 : w 1192 ≤ (10903 / 1000000 : ℝ) := le_trans (Wb 1192 1) (by norm_num)
  have W1200 : w 1200 ≤ (2659 / 250000 : ℝ) := le_trans (Wb 1200 1) (by norm_num)
  have W1204 : w 1204 ≤ (5253 / 500000 : ℝ) := le_trans (Wb 1204 1) (by norm_num)
  have W1228 : w 1228 ≤ (2441 / 250000 : ℝ) := le_trans (Wb 1228 1) (by norm_num)
  have W1232 : w 1232 ≤ (9647 / 1000000 : ℝ) := le_trans (Wb 1232 1) (by norm_num)
  have W1236 : w 1236 ≤ (9531 / 1000000 : ℝ) := le_trans (Wb 1236 1) (by norm_num)
  have W1240 : w 1240 ≤ (4709 / 500000 : ℝ) := le_trans (Wb 1240 1) (by norm_num)
  have W1296 : w 1296 ≤ (1599 / 200000 : ℝ) := le_trans (Wb 1296 1) (by norm_num)
  have W1312 : w 1312 ≤ (7639 / 1000000 : ℝ) := le_trans (Wb 1312 1) (by norm_num)
  have W1344 : w 1344 ≤ (6987 / 1000000 : ℝ) := le_trans (Wb 1344 1) (by norm_num)
  have W1368 : w 1368 ≤ (6543 / 1000000 : ℝ) := le_trans (Wb 1368 1) (by norm_num)
  have W1372 : w 1372 ≤ (6473 / 1000000 : ℝ) := le_trans (Wb 1372 1) (by norm_num)
  have W1380 : w 1380 ≤ (1267 / 200000 : ℝ) := le_trans (Wb 1380 1) (by norm_num)
  have W1404 : w 1404 ≤ (5943 / 1000000 : ℝ) := le_trans (Wb 1404 1) (by norm_num)
  have W1412 : w 1412 ≤ (5819 / 1000000 : ℝ) := le_trans (Wb 1412 1) (by norm_num)
  have W1416 : w 1416 ≤ (5759 / 1000000 : ℝ) := le_trans (Wb 1416 1) (by norm_num)
  have W1432 : w 1432 ≤ (1381 / 250000 : ℝ) := le_trans (Wb 1432 1) (by norm_num)
  have W1444 : w 1444 ≤ (1339 / 250000 : ℝ) := le_trans (Wb 1444 1) (by norm_num)
  have W1452 : w 1452 ≤ (82 / 15625 : ℝ) := le_trans (Wb 1452 1) (by norm_num)
  have W1468 : w 1468 ≤ (63 / 12500 : ℝ) := le_trans (Wb 1468 1) (by norm_num)
  have W1480 : w 1480 ≤ (489 / 100000 : ℝ) := le_trans (Wb 1480 1) (by norm_num)
  have W1488 : w 1488 ≤ (2397 / 500000 : ℝ) := le_trans (Wb 1488 1) (by norm_num)
  have W1492 : w 1492 ≤ (2373 / 500000 : ℝ) := le_trans (Wb 1492 1) (by norm_num)
  have W1512 : w 1512 ≤ (4519 / 1000000 : ℝ) := le_trans (Wb 1512 1) (by norm_num)
  have W1516 : w 1516 ≤ (179 / 40000 : ℝ) := le_trans (Wb 1516 1) (by norm_num)
  have W1520 : w 1520 ≤ (4431 / 1000000 : ℝ) := le_trans (Wb 1520 1) (by norm_num)
  have W1524 : w 1524 ≤ (4389 / 1000000 : ℝ) := le_trans (Wb 1524 1) (by norm_num)
  have W1548 : w 1548 ≤ (4143 / 1000000 : ℝ) := le_trans (Wb 1548 1) (by norm_num)
  have W1556 : w 1556 ≤ (813 / 200000 : ℝ) := le_trans (Wb 1556 1) (by norm_num)
  have W1584 : w 1584 ≤ (1903 / 500000 : ℝ) := le_trans (Wb 1584 1) (by norm_num)
  have W1608 : w 1608 ≤ (3601 / 1000000 : ℝ) := le_trans (Wb 1608 1) (by norm_num)
  have W1612 : w 1612 ≤ (223 / 62500 : ℝ) := le_trans (Wb 1612 1) (by norm_num)
  have W1620 : w 1620 ≤ (3503 / 1000000 : ℝ) := le_trans (Wb 1620 1) (by norm_num)
  have W1628 : w 1628 ≤ (43 / 12500 : ℝ) := le_trans (Wb 1628 1) (by norm_num)
  have W1648 : w 1648 ≤ (3289 / 1000000 : ℝ) := le_trans (Wb 1648 1) (by norm_num)
  have W1656 : w 1656 ≤ (3231 / 1000000 : ℝ) := le_trans (Wb 1656 1) (by norm_num)
  have W1664 : w 1664 ≤ (1587 / 500000 : ℝ) := le_trans (Wb 1664 1) (by norm_num)
  have W1668 : w 1668 ≤ (1573 / 500000 : ℝ) := le_trans (Wb 1668 1) (by norm_num)
  have W1684 : w 1684 ≤ (1519 / 500000 : ℝ) := le_trans (Wb 1684 1) (by norm_num)
  have W1720 : w 1720 ≤ (281 / 100000 : ℝ) := le_trans (Wb 1720 1) (by norm_num)
  have W1736 : w 1736 ≤ (679 / 250000 : ℝ) := le_trans (Wb 1736 1) (by norm_num)
  have W1740 : w 1740 ≤ (2693 / 1000000 : ℝ) := le_trans (Wb 1740 1) (by norm_num)
  have W1744 : w 1744 ≤ (2671 / 1000000 : ℝ) := le_trans (Wb 1744 1) (by norm_num)
  have W1752 : w 1752 ≤ (1313 / 500000 : ℝ) := le_trans (Wb 1752 1) (by norm_num)
  have W1764 : w 1764 ≤ (2561 / 1000000 : ℝ) := le_trans (Wb 1764 1) (by norm_num)
  have W1768 : w 1768 ≤ (127 / 50000 : ℝ) := le_trans (Wb 1768 1) (by norm_num)
  have W1776 : w 1776 ≤ (1249 / 500000 : ℝ) := le_trans (Wb 1776 1) (by norm_num)
  have W1780 : w 1780 ≤ (1239 / 500000 : ℝ) := le_trans (Wb 1780 1) (by norm_num)
  have W1800 : w 1800 ≤ (1189 / 500000 : ℝ) := le_trans (Wb 1800 1) (by norm_num)
  have W1804 : w 1804 ≤ (2359 / 1000000 : ℝ) := le_trans (Wb 1804 1) (by norm_num)
  have W1812 : w 1812 ≤ (2321 / 1000000 : ℝ) := le_trans (Wb 1812 1) (by norm_num)
  have W1848 : w 1848 ≤ (27 / 12500 : ℝ) := le_trans (Wb 1848 1) (by norm_num)
  have W1860 : w 1860 ≤ (2109 / 1000000 : ℝ) := le_trans (Wb 1860 1) (by norm_num)
  have W1872 : w 1872 ≤ (103 / 50000 : ℝ) := le_trans (Wb 1872 1) (by norm_num)
  have W1876 : w 1876 ≤ (511 / 250000 : ℝ) := le_trans (Wb 1876 1) (by norm_num)
  have W1888 : w 1888 ≤ (1997 / 1000000 : ℝ) := le_trans (Wb 1888 1) (by norm_num)
  have W1944 : w 1944 ≤ (359 / 200000 : ℝ) := le_trans (Wb 1944 1) (by norm_num)
  have W1960 : w 1960 ≤ (871 / 500000 : ℝ) := le_trans (Wb 1960 1) (by norm_num)
  have W1972 : w 1972 ≤ (1703 / 1000000 : ℝ) := le_trans (Wb 1972 1) (by norm_num)
  have W1984 : w 1984 ≤ (833 / 500000 : ℝ) := le_trans (Wb 1984 1) (by norm_num)
  have W1992 : w 1992 ≤ (821 / 500000 : ℝ) := le_trans (Wb 1992 1) (by norm_num)
  have W1996 : w 1996 ≤ (163 / 100000 : ℝ) := le_trans (Wb 1996 1) (by norm_num)
  have W2024 : w 2024 ≤ (1549 / 1000000 : ℝ) := le_trans (Wb 2024 1) (by norm_num)
  have W2028 : w 2028 ≤ (769 / 500000 : ℝ) := le_trans (Wb 2028 1) (by norm_num)
  have W2040 : w 2040 ≤ (301 / 200000 : ℝ) := le_trans (Wb 2040 1) (by norm_num)
  have W2044 : w 2044 ≤ (299 / 200000 : ℝ) := le_trans (Wb 2044 1) (by norm_num)
  have W2052 : w 2052 ≤ (737 / 500000 : ℝ) := le_trans (Wb 2052 1) (by norm_num)
  have W2056 : w 2056 ≤ (1463 / 1000000 : ℝ) := le_trans (Wb 2056 1) (by norm_num)
  have W2060 : w 2060 ≤ (1453 / 1000000 : ℝ) := le_trans (Wb 2060 1) (by norm_num)
  have W2068 : w 2068 ≤ (1433 / 1000000 : ℝ) := le_trans (Wb 2068 1) (by norm_num)
  have W2096 : w 2096 ≤ (341 / 250000 : ℝ) := le_trans (Wb 2096 1) (by norm_num)
  have W2112 : w 2112 ≤ (1327 / 1000000 : ℝ) := le_trans (Wb 2112 1) (by norm_num)
  have W2124 : w 2124 ≤ (13 / 10000 : ℝ) := le_trans (Wb 2124 1) (by norm_num)
  have W2136 : w 2136 ≤ (637 / 500000 : ℝ) := le_trans (Wb 2136 1) (by norm_num)
  have W2140 : w 2140 ≤ (253 / 200000 : ℝ) := le_trans (Wb 2140 1) (by norm_num)
  have W2152 : w 2152 ≤ (31 / 25000 : ℝ) := le_trans (Wb 2152 1) (by norm_num)
  have W2196 : w 2196 ≤ (18 / 15625 : ℝ) := le_trans (Wb 2196 1) (by norm_num)
  have W2208 : w 2208 ≤ (1129 / 1000000 : ℝ) := le_trans (Wb 2208 1) (by norm_num)
  have W2220 : w 2220 ≤ (277 / 250000 : ℝ) := le_trans (Wb 2220 1) (by norm_num)
  have W2244 : w 2244 ≤ (213 / 200000 : ℝ) := le_trans (Wb 2244 1) (by norm_num)
  have W2248 : w 2248 ≤ (529 / 500000 : ℝ) := le_trans (Wb 2248 1) (by norm_num)
  have W2268 : w 2268 ≤ (41 / 40000 : ℝ) := le_trans (Wb 2268 1) (by norm_num)
  have W2272 : w 2272 ≤ (1019 / 1000000 : ℝ) := le_trans (Wb 2272 1) (by norm_num)
  have W2296 : w 2296 ≤ (981 / 1000000 : ℝ) := le_trans (Wb 2296 1) (by norm_num)
  have W2312 : w 2312 ≤ (239 / 250000 : ℝ) := le_trans (Wb 2312 1) (by norm_num)
  have W2348 : w 2348 ≤ (113 / 125000 : ℝ) := le_trans (Wb 2348 1) (by norm_num)
  have W2352 : w 2352 ≤ (899 / 1000000 : ℝ) := le_trans (Wb 2352 1) (by norm_num)
  have W2356 : w 2356 ≤ (893 / 1000000 : ℝ) := le_trans (Wb 2356 1) (by norm_num)
  have W2376 : w 2376 ≤ (867 / 1000000 : ℝ) := le_trans (Wb 2376 1) (by norm_num)
  have W2404 : w 2404 ≤ (831 / 1000000 : ℝ) := le_trans (Wb 2404 1) (by norm_num)
  have W2416 : w 2416 ≤ (51 / 62500 : ℝ) := le_trans (Wb 2416 1) (by norm_num)
  have W2436 : w 2436 ≤ (787 / 1000000 : ℝ) := le_trans (Wb 2436 0) (by norm_num)
  have W2440 : w 2440 ≤ (781 / 1000000 : ℝ) := le_trans (Wb 2440 0) (by norm_num)
  have W2464 : w 2464 ≤ (373 / 500000 : ℝ) := le_trans (Wb 2464 0) (by norm_num)
  have W2492 : w 2492 ≤ (177 / 250000 : ℝ) := le_trans (Wb 2492 0) (by norm_num)
  have W2500 : w 2500 ≤ (697 / 1000000 : ℝ) := le_trans (Wb 2500 0) (by norm_num)
  have W2508 : w 2508 ≤ (687 / 1000000 : ℝ) := le_trans (Wb 2508 0) (by norm_num)
  have W2524 : w 2524 ≤ (667 / 1000000 : ℝ) := le_trans (Wb 2524 0) (by norm_num)
  have W2532 : w 2532 ≤ (657 / 1000000 : ℝ) := le_trans (Wb 2532 0) (by norm_num)
  have W2548 : w 2548 ≤ (319 / 500000 : ℝ) := le_trans (Wb 2548 0) (by norm_num)
  have W2556 : w 2556 ≤ (629 / 1000000 : ℝ) := le_trans (Wb 2556 0) (by norm_num)
  have W2592 : w 2592 ≤ (589 / 1000000 : ℝ) := le_trans (Wb 2592 0) (by norm_num)
  have W2604 : w 2604 ≤ (9 / 15625 : ℝ) := le_trans (Wb 2604 0) (by norm_num)
  have W2608 : w 2608 ≤ (143 / 250000 : ℝ) := le_trans (Wb 2608 0) (by norm_num)
  have W2632 : w 2632 ≤ (137 / 250000 : ℝ) := le_trans (Wb 2632 0) (by norm_num)
  have W2636 : w 2636 ≤ (17 / 31250 : ℝ) := le_trans (Wb 2636 0) (by norm_num)
  have W2644 : w 2644 ≤ (67 / 125000 : ℝ) := le_trans (Wb 2644 0) (by norm_num)
  have W2656 : w 2656 ≤ (21 / 40000 : ℝ) := le_trans (Wb 2656 0) (by norm_num)
  have W2688 : w 2688 ≤ (31 / 62500 : ℝ) := le_trans (Wb 2688 0) (by norm_num)
  have W2700 : w 2700 ≤ (243 / 500000 : ℝ) := le_trans (Wb 2700 0) (by norm_num)
  have W2704 : w 2704 ≤ (483 / 1000000 : ℝ) := le_trans (Wb 2704 0) (by norm_num)
  have W2712 : w 2712 ≤ (119 / 250000 : ℝ) := le_trans (Wb 2712 0) (by norm_num)
  have W2724 : w 2724 ≤ (233 / 500000 : ℝ) := le_trans (Wb 2724 0) (by norm_num)
  have W2728 : w 2728 ≤ (463 / 1000000 : ℝ) := le_trans (Wb 2728 0) (by norm_num)
  have W2740 : w 2740 ≤ (227 / 500000 : ℝ) := le_trans (Wb 2740 0) (by norm_num)
  have W2744 : w 2744 ≤ (451 / 1000000 : ℝ) := le_trans (Wb 2744 0) (by norm_num)
  have W2776 : w 2776 ≤ (427 / 1000000 : ℝ) := le_trans (Wb 2776 0) (by norm_num)
  have W2788 : w 2788 ≤ (209 / 500000 : ℝ) := le_trans (Wb 2788 0) (by norm_num)
  have W2800 : w 2800 ≤ (41 / 100000 : ℝ) := le_trans (Wb 2800 0) (by norm_num)
  have W2816 : w 2816 ≤ (399 / 1000000 : ℝ) := le_trans (Wb 2816 0) (by norm_num)
  have W2824 : w 2824 ≤ (197 / 500000 : ℝ) := le_trans (Wb 2824 0) (by norm_num)
  have W2856 : w 2856 ≤ (373 / 1000000 : ℝ) := le_trans (Wb 2856 0) (by norm_num)
  have W2884 : w 2884 ≤ (89 / 250000 : ℝ) := le_trans (Wb 2884 0) (by norm_num)
  have W2896 : w 2896 ≤ (7 / 20000 : ℝ) := le_trans (Wb 2896 0) (by norm_num)
  have W2916 : w 2916 ≤ (169 / 500000 : ℝ) := le_trans (Wb 2916 0) (by norm_num)
  have W2924 : w 2924 ≤ (167 / 500000 : ℝ) := le_trans (Wb 2924 0) (by norm_num)
  have W2928 : w 2928 ≤ (83 / 250000 : ℝ) := le_trans (Wb 2928 0) (by norm_num)
  have W2952 : w 2952 ≤ (319 / 1000000 : ℝ) := le_trans (Wb 2952 0) (by norm_num)
  have W2956 : w 2956 ≤ (317 / 1000000 : ℝ) := le_trans (Wb 2956 0) (by norm_num)
  have W2964 : w 2964 ≤ (313 / 1000000 : ℝ) := le_trans (Wb 2964 0) (by norm_num)
  have W2976 : w 2976 ≤ (307 / 1000000 : ℝ) := le_trans (Wb 2976 0) (by norm_num)
  have W2988 : w 2988 ≤ (151 / 500000 : ℝ) := le_trans (Wb 2988 0) (by norm_num)
  have W3028 : w 3028 ≤ (283 / 1000000 : ℝ) := le_trans (Wb 3028 0) (by norm_num)
  have W3040 : w 3040 ≤ (139 / 500000 : ℝ) := le_trans (Wb 3040 0) (by norm_num)
  have W3060 : w 3060 ≤ (269 / 1000000 : ℝ) := le_trans (Wb 3060 0) (by norm_num)
  have W3088 : w 3088 ≤ (129 / 500000 : ℝ) := le_trans (Wb 3088 0) (by norm_num)
  have W3108 : w 3108 ≤ (1 / 4000 : ℝ) := le_trans (Wb 3108 0) (by norm_num)
  have W3136 : w 3136 ≤ (3 / 12500 : ℝ) := le_trans (Wb 3136 0) (by norm_num)
  have W3160 : w 3160 ≤ (231 / 1000000 : ℝ) := le_trans (Wb 3160 0) (by norm_num)
  have W3180 : w 3180 ≤ (9 / 40000 : ℝ) := le_trans (Wb 3180 0) (by norm_num)
  have W3204 : w 3204 ≤ (217 / 1000000 : ℝ) := le_trans (Wb 3204 0) (by norm_num)
  have W3208 : w 3208 ≤ (27 / 125000 : ℝ) := le_trans (Wb 3208 0) (by norm_num)
  have W3220 : w 3220 ≤ (53 / 250000 : ℝ) := le_trans (Wb 3220 0) (by norm_num)
  have W3228 : w 3228 ≤ (209 / 1000000 : ℝ) := le_trans (Wb 3228 0) (by norm_num)
  have W3232 : w 3232 ≤ (13 / 62500 : ℝ) := le_trans (Wb 3232 0) (by norm_num)
  have W3252 : w 3252 ≤ (101 / 500000 : ℝ) := le_trans (Wb 3252 0) (by norm_num)
  have W3256 : w 3256 ≤ (201 / 1000000 : ℝ) := le_trans (Wb 3256 0) (by norm_num)
  have W3264 : w 3264 ≤ (199 / 1000000 : ℝ) := le_trans (Wb 3264 0) (by norm_num)
  have W3276 : w 3276 ≤ (39 / 200000 : ℝ) := le_trans (Wb 3276 0) (by norm_num)
  have W3292 : w 3292 ≤ (191 / 1000000 : ℝ) := le_trans (Wb 3292 0) (by norm_num)
  have W3300 : w 3300 ≤ (47 / 250000 : ℝ) := le_trans (Wb 3300 0) (by norm_num)
  have W3304 : w 3304 ≤ (187 / 1000000 : ℝ) := le_trans (Wb 3304 0) (by norm_num)
  have W3320 : w 3320 ≤ (183 / 1000000 : ℝ) := le_trans (Wb 3320 0) (by norm_num)
  have W3340 : w 3340 ≤ (89 / 500000 : ℝ) := le_trans (Wb 3340 0) (by norm_num)
  have W3348 : w 3348 ≤ (11 / 62500 : ℝ) := le_trans (Wb 3348 0) (by norm_num)
  have W3356 : w 3356 ≤ (87 / 500000 : ℝ) := le_trans (Wb 3356 0) (by norm_num)
  have W3360 : w 3360 ≤ (173 / 1000000 : ℝ) := le_trans (Wb 3360 0) (by norm_num)
  have W3364 : w 3364 ≤ (43 / 250000 : ℝ) := le_trans (Wb 3364 0) (by norm_num)
  have W3384 : w 3384 ≤ (167 / 1000000 : ℝ) := le_trans (Wb 3384 0) (by norm_num)
  have W3392 : w 3392 ≤ (33 / 200000 : ℝ) := le_trans (Wb 3392 0) (by norm_num)
  have W3424 : w 3424 ≤ (79 / 500000 : ℝ) := le_trans (Wb 3424 0) (by norm_num)
  have W3480 : w 3480 ≤ (73 / 500000 : ℝ) := le_trans (Wb 3480 0) (by norm_num)
  have W3484 : w 3484 ≤ (73 / 500000 : ℝ) := le_trans (Wb 3484 0) (by norm_num)
  have W3516 : w 3516 ≤ (139 / 1000000 : ℝ) := le_trans (Wb 3516 0) (by norm_num)
  have W3528 : w 3528 ≤ (137 / 1000000 : ℝ) := le_trans (Wb 3528 0) (by norm_num)
  have W3540 : w 3540 ≤ (27 / 200000 : ℝ) := le_trans (Wb 3540 0) (by norm_num)
  have W3588 : w 3588 ≤ (127 / 1000000 : ℝ) := le_trans (Wb 3588 0) (by norm_num)
  have W3600 : w 3600 ≤ (1 / 8000 : ℝ) := le_trans (Wb 3600 0) (by norm_num)
  have W3608 : w 3608 ≤ (123 / 1000000 : ℝ) := le_trans (Wb 3608 0) (by norm_num)
  have W3612 : w 3612 ≤ (123 / 1000000 : ℝ) := le_trans (Wb 3612 0) (by norm_num)
  have W3616 : w 3616 ≤ (61 / 500000 : ℝ) := le_trans (Wb 3616 0) (by norm_num)
  have W3644 : w 3644 ≤ (59 / 500000 : ℝ) := le_trans (Wb 3644 0) (by norm_num)
  have W3664 : w 3664 ≤ (23 / 200000 : ℝ) := le_trans (Wb 3664 0) (by norm_num)
  have W3696 : w 3696 ≤ (11 / 100000 : ℝ) := le_trans (Wb 3696 0) (by norm_num)
  have W3700 : w 3700 ≤ (109 / 1000000 : ℝ) := le_trans (Wb 3700 0) (by norm_num)
  have W3760 : w 3760 ≤ (101 / 1000000 : ℝ) := le_trans (Wb 3760 0) (by norm_num)
  have W3768 : w 3768 ≤ (1 / 10000 : ℝ) := le_trans (Wb 3768 0) (by norm_num)
  have W3784 : w 3784 ≤ (49 / 500000 : ℝ) := le_trans (Wb 3784 0) (by norm_num)
  have W3788 : w 3788 ≤ (49 / 500000 : ℝ) := le_trans (Wb 3788 0) (by norm_num)
  have W3792 : w 3792 ≤ (97 / 1000000 : ℝ) := le_trans (Wb 3792 0) (by norm_num)
  have W3796 : w 3796 ≤ (97 / 1000000 : ℝ) := le_trans (Wb 3796 0) (by norm_num)
  have W3804 : w 3804 ≤ (3 / 31250 : ℝ) := le_trans (Wb 3804 0) (by norm_num)
  have W3808 : w 3808 ≤ (19 / 200000 : ℝ) := le_trans (Wb 3808 0) (by norm_num)
  have W3820 : w 3820 ≤ (47 / 500000 : ℝ) := le_trans (Wb 3820 0) (by norm_num)
  have W3832 : w 3832 ≤ (93 / 1000000 : ℝ) := le_trans (Wb 3832 0) (by norm_num)
  have W3844 : w 3844 ≤ (91 / 1000000 : ℝ) := le_trans (Wb 3844 0) (by norm_num)
  have W3864 : w 3864 ≤ (89 / 1000000 : ℝ) := le_trans (Wb 3864 0) (by norm_num)
  have W3876 : w 3876 ≤ (11 / 125000 : ℝ) := le_trans (Wb 3876 0) (by norm_num)
  have W3880 : w 3880 ≤ (87 / 1000000 : ℝ) := le_trans (Wb 3880 0) (by norm_num)
  have W3896 : w 3896 ≤ (43 / 500000 : ℝ) := le_trans (Wb 3896 0) (by norm_num)
  have W3916 : w 3916 ≤ (21 / 250000 : ℝ) := le_trans (Wb 3916 0) (by norm_num)
  have W3924 : w 3924 ≤ (83 / 1000000 : ℝ) := le_trans (Wb 3924 0) (by norm_num)
  have W3964 : w 3964 ≤ (79 / 1000000 : ℝ) := le_trans (Wb 3964 0) (by norm_num)
  have W3968 : w 3968 ≤ (39 / 500000 : ℝ) := le_trans (Wb 3968 0) (by norm_num)
  have W3972 : w 3972 ≤ (39 / 500000 : ℝ) := le_trans (Wb 3972 0) (by norm_num)
  have W3984 : w 3984 ≤ (77 / 1000000 : ℝ) := le_trans (Wb 3984 0) (by norm_num)
  have W4012 : w 4012 ≤ (37 / 500000 : ℝ) := le_trans (Wb 4012 0) (by norm_num)
  have W4020 : w 4020 ≤ (37 / 500000 : ℝ) := le_trans (Wb 4020 0) (by norm_num)
  have W4044 : w 4044 ≤ (9 / 125000 : ℝ) := le_trans (Wb 4044 0) (by norm_num)
  have W4048 : w 4048 ≤ (71 / 1000000 : ℝ) := le_trans (Wb 4048 0) (by norm_num)
  have W4056 : w 4056 ≤ (71 / 1000000 : ℝ) := le_trans (Wb 4056 0) (by norm_num)
  have W4068 : w 4068 ≤ (7 / 100000 : ℝ) := le_trans (Wb 4068 0) (by norm_num)
  have W4072 : w 4072 ≤ (69 / 1000000 : ℝ) := le_trans (Wb 4072 0) (by norm_num)
  have W4092 : w 4092 ≤ (17 / 250000 : ℝ) := le_trans (Wb 4092 0) (by norm_num)
  have W4096 : w 4096 ≤ (67 / 1000000 : ℝ) := le_trans (Wb 4096 0) (by norm_num)
  have W4128 : w 4128 ≤ (13 / 200000 : ℝ) := le_trans (Wb 4128 0) (by norm_num)
  have W4140 : w 4140 ≤ (1 / 15625 : ℝ) := le_trans (Wb 4140 0) (by norm_num)
  have W4144 : w 4144 ≤ (1 / 15625 : ℝ) := le_trans (Wb 4144 0) (by norm_num)
  have W4148 : w 4148 ≤ (63 / 1000000 : ℝ) := le_trans (Wb 4148 0) (by norm_num)
  have W4156 : w 4156 ≤ (63 / 1000000 : ℝ) := le_trans (Wb 4156 0) (by norm_num)
  have W4164 : w 4164 ≤ (31 / 500000 : ℝ) := le_trans (Wb 4164 0) (by norm_num)
  have W4224 : w 4224 ≤ (29 / 500000 : ℝ) := le_trans (Wb 4224 0) (by norm_num)
  have W4228 : w 4228 ≤ (29 / 500000 : ℝ) := le_trans (Wb 4228 0) (by norm_num)
  have W4264 : w 4264 ≤ (7 / 125000 : ℝ) := le_trans (Wb 4264 0) (by norm_num)
  have W4272 : w 4272 ≤ (11 / 200000 : ℝ) := le_trans (Wb 4272 0) (by norm_num)
  have W4288 : w 4288 ≤ (27 / 500000 : ℝ) := le_trans (Wb 4288 0) (by norm_num)
  have W4292 : w 4292 ≤ (27 / 500000 : ℝ) := le_trans (Wb 4292 0) (by norm_num)
  have W4296 : w 4296 ≤ (27 / 500000 : ℝ) := le_trans (Wb 4296 0) (by norm_num)
  have W4324 : w 4324 ≤ (13 / 250000 : ℝ) := le_trans (Wb 4324 0) (by norm_num)
  have W4348 : w 4348 ≤ (51 / 1000000 : ℝ) := le_trans (Wb 4348 0) (by norm_num)
  have W4 : (1091523971 / 1000000 : ℝ) ≤ w 4 := le_trans (by norm_num [Finset.sum_range_succ]) (Lw 4 9 (by norm_num))
  have W16 : (15238533 / 100000 : ℝ) ≤ w 16 := le_trans (by norm_num [Finset.sum_range_succ]) (Lw 16 7 (by norm_num))
  have W36 : (9283353 / 250000 : ℝ) ≤ w 36 := le_trans (by norm_num [Finset.sum_range_succ]) (Lw 36 6 (by norm_num))
  have W60 : (1689541 / 125000 : ℝ) ≤ w 60 := le_trans (by norm_num [Finset.sum_range_succ]) (Lw 60 5 (by norm_num))
  have W80 : (7249719 / 1000000 : ℝ) ≤ w 80 := le_trans (by norm_num [Finset.sum_range_succ]) (Lw 80 5 (by norm_num))
  have W84 : (6493037 / 1000000 : ℝ) ≤ w 84 := le_trans (by norm_num [Finset.sum_range_succ]) (Lw 84 5 (by norm_num))
  have W100 : (4328661 / 1000000 : ℝ) ≤ w 100 := le_trans (by norm_num [Finset.sum_range_succ]) (Lw 100 5 (by norm_num))
  have W108 : (56207 / 15625 : ℝ) ≤ w 108 := le_trans (by norm_num [Finset.sum_range_succ]) (Lw 108 4 (by norm_num))
  have W112 : (205707 / 62500 : ℝ) ≤ w 112 := le_trans (by norm_num [Finset.sum_range_succ]) (Lw 112 4 (by norm_num))
  have W116 : (3018049 / 1000000 : ℝ) ≤ w 116 := le_trans (by norm_num [Finset.sum_range_succ]) (Lw 116 4 (by norm_num))
  have W136 : (100633 / 50000 : ℝ) ≤ w 136 := le_trans (by norm_num [Finset.sum_range_succ]) (Lw 136 4 (by norm_num))
  have W156 : (1393843 / 1000000 : ℝ) ≤ w 156 := le_trans (by norm_num [Finset.sum_range_succ]) (Lw 156 4 (by norm_num))
  have W168 : (567229 / 500000 : ℝ) ≤ w 168 := le_trans (by norm_num [Finset.sum_range_succ]) (Lw 168 4 (by norm_num))
  have W172 : (530731 / 500000 : ℝ) ≤ w 172 := le_trans (by norm_num [Finset.sum_range_succ]) (Lw 172 4 (by norm_num))
  have W180 : (932011 / 1000000 : ℝ) ≤ w 180 := le_trans (by norm_num [Finset.sum_range_succ]) (Lw 180 4 (by norm_num))
  have W184 : (874559 / 1000000 : ℝ) ≤ w 184 := le_trans (by norm_num [Finset.sum_range_succ]) (Lw 184 4 (by norm_num))
  have W192 : (772093 / 1000000 : ℝ) ≤ w 192 := le_trans (by norm_num [Finset.sum_range_succ]) (Lw 192 4 (by norm_num))
  have W224 : (483549 / 1000000 : ℝ) ≤ w 224 := le_trans (by norm_num [Finset.sum_range_succ]) (Lw 224 3 (by norm_num))
  have W228 : (18297 / 40000 : ℝ) ≤ w 228 := le_trans (by norm_num [Finset.sum_range_succ]) (Lw 228 3 (by norm_num))
  have W232 : (432959 / 1000000 : ℝ) ≤ w 232 := le_trans (by norm_num [Finset.sum_range_succ]) (Lw 232 3 (by norm_num))
  have W256 : (62937 / 200000 : ℝ) ≤ w 256 := le_trans (by norm_num [Finset.sum_range_succ]) (Lw 256 3 (by norm_num))
  have W260 : (74717 / 250000 : ℝ) ≤ w 260 := le_trans (by norm_num [Finset.sum_range_succ]) (Lw 260 3 (by norm_num))
  have W276 : (244133 / 1000000 : ℝ) ≤ w 276 := le_trans (by norm_num [Finset.sum_range_succ]) (Lw 276 3 (by norm_num))
  have W292 : (200579 / 1000000 : ℝ) ≤ w 292 := le_trans (by norm_num [Finset.sum_range_succ]) (Lw 292 3 (by norm_num))
  have W304 : (173683 / 1000000 : ℝ) ≤ w 304 := le_trans (by norm_num [Finset.sum_range_succ]) (Lw 304 3 (by norm_num))
  have W312 : (6321 / 40000 : ℝ) ≤ w 312 := le_trans (by norm_num [Finset.sum_range_succ]) (Lw 312 3 (by norm_num))
  have W324 : (137437 / 1000000 : ℝ) ≤ w 324 := le_trans (by norm_num [Finset.sum_range_succ]) (Lw 324 3 (by norm_num))
  have W368 : (42029 / 500000 : ℝ) ≤ w 368 := le_trans (by norm_num [Finset.sum_range_succ]) (Lw 368 3 (by norm_num))
  have W372 : (40251 / 500000 : ℝ) ≤ w 372 := le_trans (by norm_num [Finset.sum_range_succ]) (Lw 372 3 (by norm_num))
  have W376 : (38557 / 500000 : ℝ) ≤ w 376 := le_trans (by norm_num [Finset.sum_range_succ]) (Lw 376 3 (by norm_num))
  have W400 : (59853 / 1000000 : ℝ) ≤ w 400 := le_trans (by norm_num [Finset.sum_range_succ]) (Lw 400 3 (by norm_num))
  have W404 : (2871 / 50000 : ℝ) ≤ w 404 := le_trans (by norm_num [Finset.sum_range_succ]) (Lw 404 3 (by norm_num))
  have W420 : (48733 / 1000000 : ℝ) ≤ w 420 := le_trans (by norm_num [Finset.sum_range_succ]) (Lw 420 2 (by norm_num))
  have W432 : (1727 / 40000 : ℝ) ≤ w 432 := le_trans (by norm_num [Finset.sum_range_succ]) (Lw 432 2 (by norm_num))
  have W440 : (1993 / 50000 : ℝ) ≤ w 440 := le_trans (by norm_num [Finset.sum_range_succ]) (Lw 440 2 (by norm_num))
  have W460 : (3273 / 100000 : ℝ) ≤ w 460 := le_trans (by norm_num [Finset.sum_range_succ]) (Lw 460 2 (by norm_num))
  have W476 : (28023 / 1000000 : ℝ) ≤ w 476 := le_trans (by norm_num [Finset.sum_range_succ]) (Lw 476 2 (by norm_num))
  have W504 : (10721 / 500000 : ℝ) ≤ w 504 := le_trans (by norm_num [Finset.sum_range_succ]) (Lw 504 2 (by norm_num))
  have W508 : (5161 / 250000 : ℝ) ≤ w 508 := le_trans (by norm_num [Finset.sum_range_succ]) (Lw 508 2 (by norm_num))
  have W532 : (1029 / 62500 : ℝ) ≤ w 532 := le_trans (by norm_num [Finset.sum_range_succ]) (Lw 532 2 (by norm_num))
  have W544 : (14711 / 1000000 : ℝ) ≤ w 544 := le_trans (by norm_num [Finset.sum_range_succ]) (Lw 544 2 (by norm_num))
  have W556 : (13147 / 1000000 : ℝ) ≤ w 556 := le_trans (by norm_num [Finset.sum_range_succ]) (Lw 556 2 (by norm_num))
  have W564 : (12199 / 1000000 : ℝ) ≤ w 564 := le_trans (by norm_num [Finset.sum_range_succ]) (Lw 564 2 (by norm_num))
  have W568 : (47 / 4000 : ℝ) ≤ w 568 := le_trans (by norm_num [Finset.sum_range_succ]) (Lw 568 2 (by norm_num))
  have W584 : (5057 / 500000 : ℝ) ≤ w 584 := le_trans (by norm_num [Finset.sum_range_succ]) (Lw 584 2 (by norm_num))
  have W600 : (8703 / 1000000 : ℝ) ≤ w 600 := le_trans (by norm_num [Finset.sum_range_succ]) (Lw 600 2 (by norm_num))
  have W612 : (1943 / 250000 : ℝ) ≤ w 612 := le_trans (by norm_num [Finset.sum_range_succ]) (Lw 612 2 (by norm_num))
  have W616 : (1871 / 250000 : ℝ) ≤ w 616 := le_trans (by norm_num [Finset.sum_range_succ]) (Lw 616 2 (by norm_num))
  have W628 : (6679 / 1000000 : ℝ) ≤ w 628 := le_trans (by norm_num [Finset.sum_range_succ]) (Lw 628 2 (by norm_num))
  have W636 : (6189 / 1000000 : ℝ) ≤ w 636 := le_trans (by norm_num [Finset.sum_range_succ]) (Lw 636 2 (by norm_num))
  have W656 : (511 / 100000 : ℝ) ≤ w 656 := le_trans (by norm_num [Finset.sum_range_succ]) (Lw 656 2 (by norm_num))
  have W684 : (3893 / 1000000 : ℝ) ≤ w 684 := le_trans (by norm_num [Finset.sum_range_succ]) (Lw 684 2 (by norm_num))
  have W688 : (3743 / 1000000 : ℝ) ≤ w 688 := le_trans (by norm_num [Finset.sum_range_succ]) (Lw 688 2 (by norm_num))
  have W700 : (1663 / 500000 : ℝ) ≤ w 700 := le_trans (by norm_num [Finset.sum_range_succ]) (Lw 700 2 (by norm_num))
  have W708 : (48 / 15625 : ℝ) ≤ w 708 := le_trans (by norm_num [Finset.sum_range_succ]) (Lw 708 2 (by norm_num))
  have W724 : (2617 / 1000000 : ℝ) ≤ w 724 := le_trans (by norm_num [Finset.sum_range_succ]) (Lw 724 2 (by norm_num))
  have W784 : (141 / 100000 : ℝ) ≤ w 784 := le_trans (by norm_num [Finset.sum_range_succ]) (Lw 784 2 (by norm_num))
  have W800 : (1189 / 1000000 : ℝ) ≤ w 800 := le_trans (by norm_num [Finset.sum_range_succ]) (Lw 800 2 (by norm_num))
  have W820 : (957 / 1000000 : ℝ) ≤ w 820 := le_trans (by norm_num [Finset.sum_range_succ]) (Lw 820 2 (by norm_num))
  have W840 : (12 / 15625 : ℝ) ≤ w 840 := le_trans (by norm_num [Finset.sum_range_succ]) (Lw 840 1 (by norm_num))
  have W844 : (367 / 500000 : ℝ) ≤ w 844 := le_trans (by norm_num [Finset.sum_range_succ]) (Lw 844 1 (by norm_num))
  have W856 : (321 / 500000 : ℝ) ≤ w 856 := le_trans (by norm_num [Finset.sum_range_succ]) (Lw 856 1 (by norm_num))
  have W864 : (293 / 500000 : ℝ) ≤ w 864 := le_trans (by norm_num [Finset.sum_range_succ]) (Lw 864 1 (by norm_num))
  have W872 : (107 / 200000 : ℝ) ≤ w 872 := le_trans (by norm_num [Finset.sum_range_succ]) (Lw 872 1 (by norm_num))
  have W876 : (51 / 100000 : ℝ) ≤ w 876 := le_trans (by norm_num [Finset.sum_range_succ]) (Lw 876 1 (by norm_num))
  have W904 : (367 / 1000000 : ℝ) ≤ w 904 := le_trans (by norm_num [Finset.sum_range_succ]) (Lw 904 1 (by norm_num))
  have W928 : (11 / 40000 : ℝ) ≤ w 928 := le_trans (by norm_num [Finset.sum_range_succ]) (Lw 928 1 (by norm_num))
  have W936 : (249 / 1000000 : ℝ) ≤ w 936 := le_trans (by norm_num [Finset.sum_range_succ]) (Lw 936 1 (by norm_num))
  have W948 : (43 / 200000 : ℝ) ≤ w 948 := le_trans (by norm_num [Finset.sum_range_succ]) (Lw 948 1 (by norm_num))
  have W964 : (7 / 40000 : ℝ) ≤ w 964 := le_trans (by norm_num [Finset.sum_range_succ]) (Lw 964 1 (by norm_num))
  have W1008 : (49 / 500000 : ℝ) ≤ w 1008 := le_trans (by norm_num [Finset.sum_range_succ]) (Lw 1008 1 (by norm_num))
  have W1020 : (83 / 1000000 : ℝ) ≤ w 1020 := le_trans (by norm_num [Finset.sum_range_succ]) (Lw 1020 1 (by norm_num))
  have W1024 : (79 / 1000000 : ℝ) ≤ w 1024 := le_trans (by norm_num [Finset.sum_range_succ]) (Lw 1024 1 (by norm_num))
  have W1036 : (33 / 500000 : ℝ) ≤ w 1036 := le_trans (by norm_num [Finset.sum_range_succ]) (Lw 1036 1 (by norm_num))
  have W1060 : (47 / 1000000 : ℝ) ≤ w 1060 := le_trans (by norm_num [Finset.sum_range_succ]) (Lw 1060 1 (by norm_num))
  have W1088 : (31 / 1000000 : ℝ) ≤ w 1088 := le_trans (by norm_num [Finset.sum_range_succ]) (Lw 1088 1 (by norm_num))
  have W1092 : (29 / 1000000 : ℝ) ≤ w 1092 := le_trans (by norm_num [Finset.sum_range_succ]) (Lw 1092 1 (by norm_num))
  have W1124 : (17 / 1000000 : ℝ) ≤ w 1124 := le_trans (by norm_num [Finset.sum_range_succ]) (Lw 1124 1 (by norm_num))
  have W1144 : (3 / 250000 : ℝ) ≤ w 1144 := le_trans (by norm_num [Finset.sum_range_succ]) (Lw 1144 1 (by norm_num))
  have W1152 : (11 / 1000000 : ℝ) ≤ w 1152 := le_trans (by norm_num [Finset.sum_range_succ]) (Lw 1152 1 (by norm_num))
  have W1156 : (1 / 100000 : ℝ) ≤ w 1156 := le_trans (by norm_num [Finset.sum_range_succ]) (Lw 1156 1 (by norm_num))
  have W1164 : (1 / 125000 : ℝ) ≤ w 1164 := le_trans (by norm_num [Finset.sum_range_succ]) (Lw 1164 1 (by norm_num))
  have W1180 : (3 / 500000 : ℝ) ≤ w 1180 := le_trans (by norm_num [Finset.sum_range_succ]) (Lw 1180 1 (by norm_num))
  have W1188 : (1 / 200000 : ℝ) ≤ w 1188 := le_trans (by norm_num [Finset.sum_range_succ]) (Lw 1188 1 (by norm_num))
  have W1212 : (3 / 1000000 : ℝ) ≤ w 1212 := le_trans (by norm_num [Finset.sum_range_succ]) (Lw 1212 1 (by norm_num))
  have W1216 : (3 / 1000000 : ℝ) ≤ w 1216 := le_trans (by norm_num [Finset.sum_range_succ]) (Lw 1216 1 (by norm_num))
  have W1224 : (1 / 500000 : ℝ) ≤ w 1224 := le_trans (by norm_num [Finset.sum_range_succ]) (Lw 1224 1 (by norm_num))
  have W1248 : (1 / 1000000 : ℝ) ≤ w 1248 := le_trans (by norm_num [Finset.sum_range_succ]) (Lw 1248 1 (by norm_num))
  have W1260 : (1 / 1000000 : ℝ) ≤ w 1260 := le_trans (by norm_num [Finset.sum_range_succ]) (Lw 1260 1 (by norm_num))
  have hterm : ∀ k ∈ Finset.range 4399, ((Lq457 k : ℚ) : ℝ) ≤ a k * w k := by
    intro k hk
    have hkK : k < 4399 := Finset.mem_range.mp hk
    by_cases e0 : k = 0
    · subst e0; rw [ha, v1]; norm_num [Lq457] <;> linarith [W0]
    by_cases e4 : k = 4
    · subst e4; rw [ha, v5]; norm_num [Lq457] <;> linarith [W4]
    by_cases e8 : k = 8
    · subst e8; rw [ha, v9]; norm_num [Lq457] <;> linarith [W8]
    by_cases e12 : k = 12
    · subst e12; rw [ha, v13]; norm_num [Lq457] <;> linarith [W12]
    by_cases e16 : k = 16
    · subst e16; rw [ha, v17]; norm_num [Lq457] <;> linarith [W16]
    by_cases e24 : k = 24
    · subst e24; rw [ha, v25]; norm_num [Lq457] <;> linarith [W24]
    by_cases e28 : k = 28
    · subst e28; rw [ha, v29]; norm_num [Lq457] <;> linarith [W28]
    by_cases e36 : k = 36
    · subst e36; rw [ha, v37]; norm_num [Lq457] <;> linarith [W36]
    by_cases e40 : k = 40
    · subst e40; rw [ha, v41]; norm_num [Lq457] <;> linarith [W40]
    by_cases e44 : k = 44
    · subst e44; rw [ha, v45]; norm_num [Lq457] <;> linarith [W44]
    by_cases e48 : k = 48
    · subst e48; rw [ha, v49]; norm_num [Lq457] <;> linarith [W48]
    by_cases e52 : k = 52
    · subst e52; rw [ha, v53]; norm_num [Lq457] <;> linarith [W52]
    by_cases e60 : k = 60
    · subst e60; rw [ha, v61]; norm_num [Lq457] <;> linarith [W60]
    by_cases e64 : k = 64
    · subst e64; rw [ha, v65]; norm_num [Lq457] <;> linarith [W64]
    by_cases e72 : k = 72
    · subst e72; rw [ha, v73]; norm_num [Lq457] <;> linarith [W72]
    by_cases e80 : k = 80
    · subst e80; rw [ha, v81]; norm_num [Lq457] <;> linarith [W80]
    by_cases e84 : k = 84
    · subst e84; rw [ha, v85]; norm_num [Lq457] <;> linarith [W84]
    by_cases e88 : k = 88
    · subst e88; rw [ha, v89]; norm_num [Lq457] <;> linarith [W88]
    by_cases e96 : k = 96
    · subst e96; rw [ha, v97]; norm_num [Lq457] <;> linarith [W96]
    by_cases e100 : k = 100
    · subst e100; rw [ha, v101]; norm_num [Lq457] <;> linarith [W100]
    by_cases e108 : k = 108
    · subst e108; rw [ha, v109]; norm_num [Lq457] <;> linarith [W108]
    by_cases e112 : k = 112
    · subst e112; rw [ha, v113]; norm_num [Lq457] <;> linarith [W112]
    by_cases e116 : k = 116
    · subst e116; rw [ha, v117]; norm_num [Lq457] <;> linarith [W116]
    by_cases e120 : k = 120
    · subst e120; rw [ha, v121]; norm_num [Lq457] <;> linarith [W120]
    by_cases e124 : k = 124
    · subst e124; rw [ha, v125]; norm_num [Lq457] <;> linarith [W124]
    by_cases e136 : k = 136
    · subst e136; rw [ha, v137]; norm_num [Lq457] <;> linarith [W136]
    by_cases e144 : k = 144
    · subst e144; rw [ha, v145]; norm_num [Lq457] <;> linarith [W144]
    by_cases e148 : k = 148
    · subst e148; rw [ha, v149]; norm_num [Lq457] <;> linarith [W148]
    by_cases e152 : k = 152
    · subst e152; rw [ha, v153]; norm_num [Lq457] <;> linarith [W152]
    by_cases e156 : k = 156
    · subst e156; rw [ha, v157]; norm_num [Lq457] <;> linarith [W156]
    by_cases e168 : k = 168
    · subst e168; rw [ha, v169]; norm_num [Lq457] <;> linarith [W168]
    by_cases e172 : k = 172
    · subst e172; rw [ha, v173]; norm_num [Lq457] <;> linarith [W172]
    by_cases e180 : k = 180
    · subst e180; rw [ha, v181]; norm_num [Lq457] <;> linarith [W180]
    by_cases e184 : k = 184
    · subst e184; rw [ha, v185]; norm_num [Lq457] <;> linarith [W184]
    by_cases e192 : k = 192
    · subst e192; rw [ha, v193]; norm_num [Lq457] <;> linarith [W192]
    by_cases e196 : k = 196
    · subst e196; rw [ha, v197]; norm_num [Lq457] <;> linarith [W196]
    by_cases e204 : k = 204
    · subst e204; rw [ha, v205]; norm_num [Lq457] <;> linarith [W204]
    by_cases e220 : k = 220
    · subst e220; rw [ha, v221]; norm_num [Lq457] <;> linarith [W220]
    by_cases e224 : k = 224
    · subst e224; rw [ha, v225]; norm_num [Lq457] <;> linarith [W224]
    by_cases e228 : k = 228
    · subst e228; rw [ha, v229]; norm_num [Lq457] <;> linarith [W228]
    by_cases e232 : k = 232
    · subst e232; rw [ha, v233]; norm_num [Lq457] <;> linarith [W232]
    by_cases e240 : k = 240
    · subst e240; rw [ha, v241]; norm_num [Lq457] <;> linarith [W240]
    by_cases e244 : k = 244
    · subst e244; rw [ha, v245]; norm_num [Lq457] <;> linarith [W244]
    by_cases e256 : k = 256
    · subst e256; rw [ha, v257]; norm_num [Lq457] <;> linarith [W256]
    by_cases e260 : k = 260
    · subst e260; rw [ha, v261]; norm_num [Lq457] <;> linarith [W260]
    by_cases e264 : k = 264
    · subst e264; rw [ha, v265]; norm_num [Lq457] <;> linarith [W264]
    by_cases e268 : k = 268
    · subst e268; rw [ha, v269]; norm_num [Lq457] <;> linarith [W268]
    by_cases e276 : k = 276
    · subst e276; rw [ha, v277]; norm_num [Lq457] <;> linarith [W276]
    by_cases e280 : k = 280
    · subst e280; rw [ha, v281]; norm_num [Lq457] <;> linarith [W280]
    by_cases e288 : k = 288
    · subst e288; rw [ha, v289]; norm_num [Lq457] <;> linarith [W288]
    by_cases e292 : k = 292
    · subst e292; rw [ha, v293]; norm_num [Lq457] <;> linarith [W292]
    by_cases e304 : k = 304
    · subst e304; rw [ha, v305]; norm_num [Lq457] <;> linarith [W304]
    by_cases e312 : k = 312
    · subst e312; rw [ha, v313]; norm_num [Lq457] <;> linarith [W312]
    by_cases e316 : k = 316
    · subst e316; rw [ha, v317]; norm_num [Lq457] <;> linarith [W316]
    by_cases e324 : k = 324
    · subst e324; rw [ha, v325]; norm_num [Lq457] <;> linarith [W324]
    by_cases e332 : k = 332
    · subst e332; rw [ha, v333]; norm_num [Lq457] <;> linarith [W332]
    by_cases e336 : k = 336
    · subst e336; rw [ha, v337]; norm_num [Lq457] <;> linarith [W336]
    by_cases e348 : k = 348
    · subst e348; rw [ha, v349]; norm_num [Lq457] <;> linarith [W348]
    by_cases e352 : k = 352
    · subst e352; rw [ha, v353]; norm_num [Lq457] <;> linarith [W352]
    by_cases e360 : k = 360
    · subst e360; rw [ha, v361]; norm_num [Lq457] <;> linarith [W360]
    by_cases e364 : k = 364
    · subst e364; rw [ha, v365]; norm_num [Lq457] <;> linarith [W364]
    by_cases e368 : k = 368
    · subst e368; rw [ha, v369]; norm_num [Lq457] <;> linarith [W368]
    by_cases e372 : k = 372
    · subst e372; rw [ha, v373]; norm_num [Lq457] <;> linarith [W372]
    by_cases e376 : k = 376
    · subst e376; rw [ha, v377]; norm_num [Lq457] <;> linarith [W376]
    by_cases e388 : k = 388
    · subst e388; rw [ha, v389]; norm_num [Lq457] <;> linarith [W388]
    by_cases e396 : k = 396
    · subst e396; rw [ha, v397]; norm_num [Lq457] <;> linarith [W396]
    by_cases e400 : k = 400
    · subst e400; rw [ha, v401]; norm_num [Lq457] <;> linarith [W400]
    by_cases e404 : k = 404
    · subst e404; rw [ha, v405]; norm_num [Lq457] <;> linarith [W404]
    by_cases e408 : k = 408
    · subst e408; rw [ha, v409]; norm_num [Lq457] <;> linarith [W408]
    by_cases e420 : k = 420
    · subst e420; rw [ha, v421]; norm_num [Lq457] <;> linarith [W420]
    by_cases e424 : k = 424
    · subst e424; rw [ha, v425]; norm_num [Lq457] <;> linarith [W424]
    by_cases e432 : k = 432
    · subst e432; rw [ha, v433]; norm_num [Lq457] <;> linarith [W432]
    by_cases e440 : k = 440
    · subst e440; rw [ha, v441]; norm_num [Lq457] <;> linarith [W440]
    by_cases e444 : k = 444
    · subst e444; rw [ha, v445]; norm_num [Lq457] <;> linarith [W444]
    by_cases e448 : k = 448
    · subst e448; rw [ha, v449]; norm_num [Lq457] <;> linarith [W448]
    by_cases e460 : k = 460
    · subst e460; rw [ha, v461]; norm_num [Lq457] <;> linarith [W460]
    by_cases e476 : k = 476
    · subst e476; rw [ha, v477]; norm_num [Lq457] <;> linarith [W476]
    by_cases e480 : k = 480
    · subst e480; rw [ha, v481]; norm_num [Lq457] <;> linarith [W480]
    by_cases e484 : k = 484
    · subst e484; rw [ha, v485]; norm_num [Lq457] <;> linarith [W484]
    by_cases e492 : k = 492
    · subst e492; rw [ha, v493]; norm_num [Lq457] <;> linarith [W492]
    by_cases e504 : k = 504
    · subst e504; rw [ha, v505]; norm_num [Lq457] <;> linarith [W504]
    by_cases e508 : k = 508
    · subst e508; rw [ha, v509]; norm_num [Lq457] <;> linarith [W508]
    by_cases e520 : k = 520
    · subst e520; rw [ha, v521]; norm_num [Lq457] <;> linarith [W520]
    by_cases e528 : k = 528
    · subst e528; rw [ha, v529]; norm_num [Lq457] <;> linarith [W528]
    by_cases e532 : k = 532
    · subst e532; rw [ha, v533]; norm_num [Lq457] <;> linarith [W532]
    by_cases e540 : k = 540
    · subst e540; rw [ha, v541]; norm_num [Lq457] <;> linarith [W540]
    by_cases e544 : k = 544
    · subst e544; rw [ha, v545]; norm_num [Lq457] <;> linarith [W544]
    by_cases e548 : k = 548
    · subst e548; rw [ha, v549]; norm_num [Lq457] <;> linarith [W548]
    by_cases e556 : k = 556
    · subst e556; rw [ha, v557]; norm_num [Lq457] <;> linarith [W556]
    by_cases e564 : k = 564
    · subst e564; rw [ha, v565]; norm_num [Lq457] <;> linarith [W564]
    by_cases e568 : k = 568
    · subst e568; rw [ha, v569]; norm_num [Lq457] <;> linarith [W568]
    by_cases e576 : k = 576
    · subst e576; rw [ha, v577]; norm_num [Lq457] <;> linarith [W576]
    by_cases e584 : k = 584
    · subst e584; rw [ha, v585]; norm_num [Lq457] <;> linarith [W584]
    by_cases e592 : k = 592
    · subst e592; rw [ha, v593]; norm_num [Lq457] <;> linarith [W592]
    by_cases e600 : k = 600
    · subst e600; rw [ha, v601]; norm_num [Lq457] <;> linarith [W600]
    by_cases e604 : k = 604
    · subst e604; rw [ha, v605]; norm_num [Lq457] <;> linarith [W604]
    by_cases e612 : k = 612
    · subst e612; rw [ha, v613]; norm_num [Lq457] <;> linarith [W612]
    by_cases e616 : k = 616
    · subst e616; rw [ha, v617]; norm_num [Lq457] <;> linarith [W616]
    by_cases e624 : k = 624
    · subst e624; rw [ha, v625]; norm_num [Lq457] <;> linarith [W624]
    by_cases e628 : k = 628
    · subst e628; rw [ha, v629]; norm_num [Lq457] <;> linarith [W628]
    by_cases e636 : k = 636
    · subst e636; rw [ha, v637]; norm_num [Lq457] <;> linarith [W636]
    by_cases e640 : k = 640
    · subst e640; rw [ha, v641]; norm_num [Lq457] <;> linarith [W640]
    by_cases e652 : k = 652
    · subst e652; rw [ha, v653]; norm_num [Lq457] <;> linarith [W652]
    by_cases e656 : k = 656
    · subst e656; rw [ha, v657]; norm_num [Lq457] <;> linarith [W656]
    by_cases e660 : k = 660
    · subst e660; rw [ha, v661]; norm_num [Lq457] <;> linarith [W660]
    by_cases e672 : k = 672
    · subst e672; rw [ha, v673]; norm_num [Lq457] <;> linarith [W672]
    by_cases e676 : k = 676
    · subst e676; rw [ha, v677]; norm_num [Lq457] <;> linarith [W676]
    by_cases e684 : k = 684
    · subst e684; rw [ha, v685]; norm_num [Lq457] <;> linarith [W684]
    by_cases e688 : k = 688
    · subst e688; rw [ha, v689]; norm_num [Lq457] <;> linarith [W688]
    by_cases e696 : k = 696
    · subst e696; rw [ha, v697]; norm_num [Lq457] <;> linarith [W696]
    by_cases e700 : k = 700
    · subst e700; rw [ha, v701]; norm_num [Lq457] <;> linarith [W700]
    by_cases e708 : k = 708
    · subst e708; rw [ha, v709]; norm_num [Lq457] <;> linarith [W708]
    by_cases e724 : k = 724
    · subst e724; rw [ha, v725]; norm_num [Lq457] <;> linarith [W724]
    by_cases e728 : k = 728
    · subst e728; rw [ha, v729]; norm_num [Lq457] <;> linarith [W728]
    by_cases e732 : k = 732
    · subst e732; rw [ha, v733]; norm_num [Lq457] <;> linarith [W732]
    by_cases e744 : k = 744
    · subst e744; rw [ha, v745]; norm_num [Lq457] <;> linarith [W744]
    by_cases e756 : k = 756
    · subst e756; rw [ha, v757]; norm_num [Lq457] <;> linarith [W756]
    by_cases e760 : k = 760
    · subst e760; rw [ha, v761]; norm_num [Lq457] <;> linarith [W760]
    by_cases e764 : k = 764
    · subst e764; rw [ha, v765]; norm_num [Lq457] <;> linarith [W764]
    by_cases e768 : k = 768
    · subst e768; rw [ha, v769]; norm_num [Lq457] <;> linarith [W768]
    by_cases e772 : k = 772
    · subst e772; rw [ha, v773]; norm_num [Lq457] <;> linarith [W772]
    by_cases e784 : k = 784
    · subst e784; rw [ha, v785]; norm_num [Lq457] <;> linarith [W784]
    by_cases e792 : k = 792
    · subst e792; rw [ha, v793]; norm_num [Lq457] <;> linarith [W792]
    by_cases e796 : k = 796
    · subst e796; rw [ha, v797]; norm_num [Lq457] <;> linarith [W796]
    by_cases e800 : k = 800
    · subst e800; rw [ha, v801]; norm_num [Lq457] <;> linarith [W800]
    by_cases e808 : k = 808
    · subst e808; rw [ha, v809]; norm_num [Lq457] <;> linarith [W808]
    by_cases e820 : k = 820
    · subst e820; rw [ha, v821]; norm_num [Lq457] <;> linarith [W820]
    by_cases e828 : k = 828
    · subst e828; rw [ha, v829]; norm_num [Lq457] <;> linarith [W828]
    by_cases e832 : k = 832
    · subst e832; rw [ha, v833]; norm_num [Lq457] <;> linarith [W832]
    by_cases e840 : k = 840
    · subst e840; rw [ha, v841]; norm_num [Lq457] <;> linarith [W840]
    by_cases e844 : k = 844
    · subst e844; rw [ha, v845]; norm_num [Lq457] <;> linarith [W844]
    by_cases e852 : k = 852
    · subst e852; rw [ha, v853]; norm_num [Lq457] <;> linarith [W852]
    by_cases e856 : k = 856
    · subst e856; rw [ha, v857]; norm_num [Lq457] <;> linarith [W856]
    by_cases e864 : k = 864
    · subst e864; rw [ha, v865]; norm_num [Lq457] <;> linarith [W864]
    by_cases e872 : k = 872
    · subst e872; rw [ha, v873]; norm_num [Lq457] <;> linarith [W872]
    by_cases e876 : k = 876
    · subst e876; rw [ha, v877]; norm_num [Lq457] <;> linarith [W876]
    by_cases e880 : k = 880
    · subst e880; rw [ha, v881]; norm_num [Lq457] <;> linarith [W880]
    by_cases e900 : k = 900
    · subst e900; rw [ha, v901]; norm_num [Lq457] <;> linarith [W900]
    by_cases e904 : k = 904
    · subst e904; rw [ha, v905]; norm_num [Lq457] <;> linarith [W904]
    by_cases e908 : k = 908
    · subst e908; rw [ha, v909]; norm_num [Lq457] <;> linarith [W908]
    by_cases e924 : k = 924
    · subst e924; rw [ha, v925]; norm_num [Lq457] <;> linarith [W924]
    by_cases e928 : k = 928
    · subst e928; rw [ha, v929]; norm_num [Lq457] <;> linarith [W928]
    by_cases e936 : k = 936
    · subst e936; rw [ha, v937]; norm_num [Lq457] <;> linarith [W936]
    by_cases e940 : k = 940
    · subst e940; rw [ha, v941]; norm_num [Lq457] <;> linarith [W940]
    by_cases e948 : k = 948
    · subst e948; rw [ha, v949]; norm_num [Lq457] <;> linarith [W948]
    by_cases e952 : k = 952
    · subst e952; rw [ha, v953]; norm_num [Lq457] <;> linarith [W952]
    by_cases e960 : k = 960
    · subst e960; rw [ha, v961]; norm_num [Lq457] <;> linarith [W960]
    by_cases e964 : k = 964
    · subst e964; rw [ha, v965]; norm_num [Lq457] <;> linarith [W964]
    by_cases e976 : k = 976
    · subst e976; rw [ha, v977]; norm_num [Lq457] <;> linarith [W976]
    by_cases e980 : k = 980
    · subst e980; rw [ha, v981]; norm_num [Lq457] <;> linarith [W980]
    by_cases e984 : k = 984
    · subst e984; rw [ha, v985]; norm_num [Lq457] <;> linarith [W984]
    by_cases e996 : k = 996
    · subst e996; rw [ha, v997]; norm_num [Lq457] <;> linarith [W996]
    by_cases e1008 : k = 1008
    · subst e1008; rw [ha, v1009]; norm_num [Lq457] <;> linarith [W1008]
    by_cases e1012 : k = 1012
    · subst e1012; rw [ha, v1013]; norm_num [Lq457] <;> linarith [W1012]
    by_cases e1016 : k = 1016
    · subst e1016; rw [ha, v1017]; norm_num [Lq457] <;> linarith [W1016]
    by_cases e1020 : k = 1020
    · subst e1020; rw [ha, v1021]; norm_num [Lq457] <;> linarith [W1020]
    by_cases e1024 : k = 1024
    · subst e1024; rw [ha, v1025]; norm_num [Lq457] <;> linarith [W1024]
    by_cases e1032 : k = 1032
    · subst e1032; rw [ha, v1033]; norm_num [Lq457] <;> linarith [W1032]
    by_cases e1036 : k = 1036
    · subst e1036; rw [ha, v1037]; norm_num [Lq457] <;> linarith [W1036]
    by_cases e1048 : k = 1048
    · subst e1048; rw [ha, v1049]; norm_num [Lq457] <;> linarith [W1048]
    by_cases e1052 : k = 1052
    · subst e1052; rw [ha, v1053]; norm_num [Lq457] <;> linarith [W1052]
    by_cases e1060 : k = 1060
    · subst e1060; rw [ha, v1061]; norm_num [Lq457] <;> linarith [W1060]
    by_cases e1068 : k = 1068
    · subst e1068; rw [ha, v1069]; norm_num [Lq457] <;> linarith [W1068]
    by_cases e1072 : k = 1072
    · subst e1072; rw [ha, v1073]; norm_num [Lq457] <;> linarith [W1072]
    by_cases e1088 : k = 1088
    · subst e1088; rw [ha, v1089]; norm_num [Lq457] <;> linarith [W1088]
    by_cases e1092 : k = 1092
    · subst e1092; rw [ha, v1093]; norm_num [Lq457] <;> linarith [W1092]
    by_cases e1096 : k = 1096
    · subst e1096; rw [ha, v1097]; norm_num [Lq457] <;> linarith [W1096]
    by_cases e1104 : k = 1104
    · subst e1104; rw [ha, v1105]; norm_num [Lq457] <;> linarith [W1104]
    by_cases e1108 : k = 1108
    · subst e1108; rw [ha, v1109]; norm_num [Lq457] <;> linarith [W1108]
    by_cases e1116 : k = 1116
    · subst e1116; rw [ha, v1117]; norm_num [Lq457] <;> linarith [W1116]
    by_cases e1124 : k = 1124
    · subst e1124; rw [ha, v1125]; norm_num [Lq457] <;> linarith [W1124]
    by_cases e1128 : k = 1128
    · subst e1128; rw [ha, v1129]; norm_num [Lq457] <;> linarith [W1128]
    by_cases e1144 : k = 1144
    · subst e1144; rw [ha, v1145]; norm_num [Lq457] <;> linarith [W1144]
    by_cases e1152 : k = 1152
    · subst e1152; rw [ha, v1153]; norm_num [Lq457] <;> linarith [W1152]
    by_cases e1156 : k = 1156
    · subst e1156; rw [ha, v1157]; norm_num [Lq457] <;> linarith [W1156]
    by_cases e1164 : k = 1164
    · subst e1164; rw [ha, v1165]; norm_num [Lq457] <;> linarith [W1164]
    by_cases e1180 : k = 1180
    · subst e1180; rw [ha, v1181]; norm_num [Lq457] <;> linarith [W1180]
    by_cases e1188 : k = 1188
    · subst e1188; rw [ha, v1189]; norm_num [Lq457] <;> linarith [W1188]
    by_cases e1192 : k = 1192
    · subst e1192; rw [ha, v1193]; norm_num [Lq457] <;> linarith [W1192]
    by_cases e1200 : k = 1200
    · subst e1200; rw [ha, v1201]; norm_num [Lq457] <;> linarith [W1200]
    by_cases e1204 : k = 1204
    · subst e1204; rw [ha, v1205]; norm_num [Lq457] <;> linarith [W1204]
    by_cases e1212 : k = 1212
    · subst e1212; rw [ha, v1213]; norm_num [Lq457] <;> linarith [W1212]
    by_cases e1216 : k = 1216
    · subst e1216; rw [ha, v1217]; norm_num [Lq457] <;> linarith [W1216]
    by_cases e1224 : k = 1224
    · subst e1224; rw [ha, v1225]; norm_num [Lq457] <;> linarith [W1224]
    by_cases e1228 : k = 1228
    · subst e1228; rw [ha, v1229]; norm_num [Lq457] <;> linarith [W1228]
    by_cases e1232 : k = 1232
    · subst e1232; rw [ha, v1233]; norm_num [Lq457] <;> linarith [W1232]
    by_cases e1236 : k = 1236
    · subst e1236; rw [ha, v1237]; norm_num [Lq457] <;> linarith [W1236]
    by_cases e1240 : k = 1240
    · subst e1240; rw [ha, v1241]; norm_num [Lq457] <;> linarith [W1240]
    by_cases e1248 : k = 1248
    · subst e1248; rw [ha, v1249]; norm_num [Lq457] <;> linarith [W1248]
    by_cases e1260 : k = 1260
    · subst e1260; rw [ha, v1261]; norm_num [Lq457] <;> linarith [W1260]
    by_cases e1296 : k = 1296
    · subst e1296; rw [ha, v1297]; norm_num [Lq457] <;> linarith [W1296]
    by_cases e1312 : k = 1312
    · subst e1312; rw [ha, v1313]; norm_num [Lq457] <;> linarith [W1312]
    by_cases e1344 : k = 1344
    · subst e1344; rw [ha, v1345]; norm_num [Lq457] <;> linarith [W1344]
    by_cases e1368 : k = 1368
    · subst e1368; rw [ha, v1369]; norm_num [Lq457] <;> linarith [W1368]
    by_cases e1372 : k = 1372
    · subst e1372; rw [ha, v1373]; norm_num [Lq457] <;> linarith [W1372]
    by_cases e1380 : k = 1380
    · subst e1380; rw [ha, v1381]; norm_num [Lq457] <;> linarith [W1380]
    by_cases e1404 : k = 1404
    · subst e1404; rw [ha, v1405]; norm_num [Lq457] <;> linarith [W1404]
    by_cases e1412 : k = 1412
    · subst e1412; rw [ha, v1413]; norm_num [Lq457] <;> linarith [W1412]
    by_cases e1416 : k = 1416
    · subst e1416; rw [ha, v1417]; norm_num [Lq457] <;> linarith [W1416]
    by_cases e1432 : k = 1432
    · subst e1432; rw [ha, v1433]; norm_num [Lq457] <;> linarith [W1432]
    by_cases e1444 : k = 1444
    · subst e1444; rw [ha, v1445]; norm_num [Lq457] <;> linarith [W1444]
    by_cases e1452 : k = 1452
    · subst e1452; rw [ha, v1453]; norm_num [Lq457] <;> linarith [W1452]
    by_cases e1468 : k = 1468
    · subst e1468; rw [ha, v1469]; norm_num [Lq457] <;> linarith [W1468]
    by_cases e1480 : k = 1480
    · subst e1480; rw [ha, v1481]; norm_num [Lq457] <;> linarith [W1480]
    by_cases e1488 : k = 1488
    · subst e1488; rw [ha, v1489]; norm_num [Lq457] <;> linarith [W1488]
    by_cases e1492 : k = 1492
    · subst e1492; rw [ha, v1493]; norm_num [Lq457] <;> linarith [W1492]
    by_cases e1512 : k = 1512
    · subst e1512; rw [ha, v1513]; norm_num [Lq457] <;> linarith [W1512]
    by_cases e1516 : k = 1516
    · subst e1516; rw [ha, v1517]; norm_num [Lq457] <;> linarith [W1516]
    by_cases e1520 : k = 1520
    · subst e1520; rw [ha, v1521]; norm_num [Lq457] <;> linarith [W1520]
    by_cases e1524 : k = 1524
    · subst e1524; rw [ha, v1525]; norm_num [Lq457] <;> linarith [W1524]
    by_cases e1548 : k = 1548
    · subst e1548; rw [ha, v1549]; norm_num [Lq457] <;> linarith [W1548]
    by_cases e1556 : k = 1556
    · subst e1556; rw [ha, v1557]; norm_num [Lq457] <;> linarith [W1556]
    by_cases e1584 : k = 1584
    · subst e1584; rw [ha, v1585]; norm_num [Lq457] <;> linarith [W1584]
    by_cases e1608 : k = 1608
    · subst e1608; rw [ha, v1609]; norm_num [Lq457] <;> linarith [W1608]
    by_cases e1612 : k = 1612
    · subst e1612; rw [ha, v1613]; norm_num [Lq457] <;> linarith [W1612]
    by_cases e1620 : k = 1620
    · subst e1620; rw [ha, v1621]; norm_num [Lq457] <;> linarith [W1620]
    by_cases e1628 : k = 1628
    · subst e1628; rw [ha, v1629]; norm_num [Lq457] <;> linarith [W1628]
    by_cases e1648 : k = 1648
    · subst e1648; rw [ha, v1649]; norm_num [Lq457] <;> linarith [W1648]
    by_cases e1656 : k = 1656
    · subst e1656; rw [ha, v1657]; norm_num [Lq457] <;> linarith [W1656]
    by_cases e1664 : k = 1664
    · subst e1664; rw [ha, v1665]; norm_num [Lq457] <;> linarith [W1664]
    by_cases e1668 : k = 1668
    · subst e1668; rw [ha, v1669]; norm_num [Lq457] <;> linarith [W1668]
    by_cases e1684 : k = 1684
    · subst e1684; rw [ha, v1685]; norm_num [Lq457] <;> linarith [W1684]
    by_cases e1720 : k = 1720
    · subst e1720; rw [ha, v1721]; norm_num [Lq457] <;> linarith [W1720]
    by_cases e1736 : k = 1736
    · subst e1736; rw [ha, v1737]; norm_num [Lq457] <;> linarith [W1736]
    by_cases e1740 : k = 1740
    · subst e1740; rw [ha, v1741]; norm_num [Lq457] <;> linarith [W1740]
    by_cases e1744 : k = 1744
    · subst e1744; rw [ha, v1745]; norm_num [Lq457] <;> linarith [W1744]
    by_cases e1752 : k = 1752
    · subst e1752; rw [ha, v1753]; norm_num [Lq457] <;> linarith [W1752]
    by_cases e1764 : k = 1764
    · subst e1764; rw [ha, v1765]; norm_num [Lq457] <;> linarith [W1764]
    by_cases e1768 : k = 1768
    · subst e1768; rw [ha, v1769]; norm_num [Lq457] <;> linarith [W1768]
    by_cases e1776 : k = 1776
    · subst e1776; rw [ha, v1777]; norm_num [Lq457] <;> linarith [W1776]
    by_cases e1780 : k = 1780
    · subst e1780; rw [ha, v1781]; norm_num [Lq457] <;> linarith [W1780]
    by_cases e1800 : k = 1800
    · subst e1800; rw [ha, v1801]; norm_num [Lq457] <;> linarith [W1800]
    by_cases e1804 : k = 1804
    · subst e1804; rw [ha, v1805]; norm_num [Lq457] <;> linarith [W1804]
    by_cases e1812 : k = 1812
    · subst e1812; rw [ha, v1813]; norm_num [Lq457] <;> linarith [W1812]
    by_cases e1848 : k = 1848
    · subst e1848; rw [ha, v1849]; norm_num [Lq457] <;> linarith [W1848]
    by_cases e1860 : k = 1860
    · subst e1860; rw [ha, v1861]; norm_num [Lq457] <;> linarith [W1860]
    by_cases e1872 : k = 1872
    · subst e1872; rw [ha, v1873]; norm_num [Lq457] <;> linarith [W1872]
    by_cases e1876 : k = 1876
    · subst e1876; rw [ha, v1877]; norm_num [Lq457] <;> linarith [W1876]
    by_cases e1888 : k = 1888
    · subst e1888; rw [ha, v1889]; norm_num [Lq457] <;> linarith [W1888]
    by_cases e1944 : k = 1944
    · subst e1944; rw [ha, v1945]; norm_num [Lq457] <;> linarith [W1944]
    by_cases e1960 : k = 1960
    · subst e1960; rw [ha, v1961]; norm_num [Lq457] <;> linarith [W1960]
    by_cases e1972 : k = 1972
    · subst e1972; rw [ha, v1973]; norm_num [Lq457] <;> linarith [W1972]
    by_cases e1984 : k = 1984
    · subst e1984; rw [ha, v1985]; norm_num [Lq457] <;> linarith [W1984]
    by_cases e1992 : k = 1992
    · subst e1992; rw [ha, v1993]; norm_num [Lq457] <;> linarith [W1992]
    by_cases e1996 : k = 1996
    · subst e1996; rw [ha, v1997]; norm_num [Lq457] <;> linarith [W1996]
    by_cases e2024 : k = 2024
    · subst e2024; rw [ha, v2025]; norm_num [Lq457] <;> linarith [W2024]
    by_cases e2028 : k = 2028
    · subst e2028; rw [ha, v2029]; norm_num [Lq457] <;> linarith [W2028]
    by_cases e2040 : k = 2040
    · subst e2040; rw [ha, v2041]; norm_num [Lq457] <;> linarith [W2040]
    by_cases e2044 : k = 2044
    · subst e2044; rw [ha, v2045]; norm_num [Lq457] <;> linarith [W2044]
    by_cases e2052 : k = 2052
    · subst e2052; rw [ha, v2053]; norm_num [Lq457] <;> linarith [W2052]
    by_cases e2056 : k = 2056
    · subst e2056; rw [ha, v2057]; norm_num [Lq457] <;> linarith [W2056]
    by_cases e2060 : k = 2060
    · subst e2060; rw [ha, v2061]; norm_num [Lq457] <;> linarith [W2060]
    by_cases e2068 : k = 2068
    · subst e2068; rw [ha, v2069]; norm_num [Lq457] <;> linarith [W2068]
    by_cases e2096 : k = 2096
    · subst e2096; rw [ha, v2097]; norm_num [Lq457] <;> linarith [W2096]
    by_cases e2112 : k = 2112
    · subst e2112; rw [ha, v2113]; norm_num [Lq457] <;> linarith [W2112]
    by_cases e2124 : k = 2124
    · subst e2124; rw [ha, v2125]; norm_num [Lq457] <;> linarith [W2124]
    by_cases e2136 : k = 2136
    · subst e2136; rw [ha, v2137]; norm_num [Lq457] <;> linarith [W2136]
    by_cases e2140 : k = 2140
    · subst e2140; rw [ha, v2141]; norm_num [Lq457] <;> linarith [W2140]
    by_cases e2152 : k = 2152
    · subst e2152; rw [ha, v2153]; norm_num [Lq457] <;> linarith [W2152]
    by_cases e2196 : k = 2196
    · subst e2196; rw [ha, v2197]; norm_num [Lq457] <;> linarith [W2196]
    by_cases e2208 : k = 2208
    · subst e2208; rw [ha, v2209]; norm_num [Lq457] <;> linarith [W2208]
    by_cases e2220 : k = 2220
    · subst e2220; rw [ha, v2221]; norm_num [Lq457] <;> linarith [W2220]
    by_cases e2244 : k = 2244
    · subst e2244; rw [ha, v2245]; norm_num [Lq457] <;> linarith [W2244]
    by_cases e2248 : k = 2248
    · subst e2248; rw [ha, v2249]; norm_num [Lq457] <;> linarith [W2248]
    by_cases e2268 : k = 2268
    · subst e2268; rw [ha, v2269]; norm_num [Lq457] <;> linarith [W2268]
    by_cases e2272 : k = 2272
    · subst e2272; rw [ha, v2273]; norm_num [Lq457] <;> linarith [W2272]
    by_cases e2296 : k = 2296
    · subst e2296; rw [ha, v2297]; norm_num [Lq457] <;> linarith [W2296]
    by_cases e2312 : k = 2312
    · subst e2312; rw [ha, v2313]; norm_num [Lq457] <;> linarith [W2312]
    by_cases e2348 : k = 2348
    · subst e2348; rw [ha, v2349]; norm_num [Lq457] <;> linarith [W2348]
    by_cases e2352 : k = 2352
    · subst e2352; rw [ha, v2353]; norm_num [Lq457] <;> linarith [W2352]
    by_cases e2356 : k = 2356
    · subst e2356; rw [ha, v2357]; norm_num [Lq457] <;> linarith [W2356]
    by_cases e2376 : k = 2376
    · subst e2376; rw [ha, v2377]; norm_num [Lq457] <;> linarith [W2376]
    by_cases e2404 : k = 2404
    · subst e2404; rw [ha, v2405]; norm_num [Lq457] <;> linarith [W2404]
    by_cases e2416 : k = 2416
    · subst e2416; rw [ha, v2417]; norm_num [Lq457] <;> linarith [W2416]
    by_cases e2436 : k = 2436
    · subst e2436; rw [ha, v2437]; norm_num [Lq457] <;> linarith [W2436]
    by_cases e2440 : k = 2440
    · subst e2440; rw [ha, v2441]; norm_num [Lq457] <;> linarith [W2440]
    by_cases e2464 : k = 2464
    · subst e2464; rw [ha, v2465]; norm_num [Lq457] <;> linarith [W2464]
    by_cases e2492 : k = 2492
    · subst e2492; rw [ha, v2493]; norm_num [Lq457] <;> linarith [W2492]
    by_cases e2500 : k = 2500
    · subst e2500; rw [ha, v2501]; norm_num [Lq457] <;> linarith [W2500]
    by_cases e2508 : k = 2508
    · subst e2508; rw [ha, v2509]; norm_num [Lq457] <;> linarith [W2508]
    by_cases e2524 : k = 2524
    · subst e2524; rw [ha, v2525]; norm_num [Lq457] <;> linarith [W2524]
    by_cases e2532 : k = 2532
    · subst e2532; rw [ha, v2533]; norm_num [Lq457] <;> linarith [W2532]
    by_cases e2548 : k = 2548
    · subst e2548; rw [ha, v2549]; norm_num [Lq457] <;> linarith [W2548]
    by_cases e2556 : k = 2556
    · subst e2556; rw [ha, v2557]; norm_num [Lq457] <;> linarith [W2556]
    by_cases e2592 : k = 2592
    · subst e2592; rw [ha, v2593]; norm_num [Lq457] <;> linarith [W2592]
    by_cases e2604 : k = 2604
    · subst e2604; rw [ha, v2605]; norm_num [Lq457] <;> linarith [W2604]
    by_cases e2608 : k = 2608
    · subst e2608; rw [ha, v2609]; norm_num [Lq457] <;> linarith [W2608]
    by_cases e2632 : k = 2632
    · subst e2632; rw [ha, v2633]; norm_num [Lq457] <;> linarith [W2632]
    by_cases e2636 : k = 2636
    · subst e2636; rw [ha, v2637]; norm_num [Lq457] <;> linarith [W2636]
    by_cases e2644 : k = 2644
    · subst e2644; rw [ha, v2645]; norm_num [Lq457] <;> linarith [W2644]
    by_cases e2656 : k = 2656
    · subst e2656; rw [ha, v2657]; norm_num [Lq457] <;> linarith [W2656]
    by_cases e2688 : k = 2688
    · subst e2688; rw [ha, v2689]; norm_num [Lq457] <;> linarith [W2688]
    by_cases e2700 : k = 2700
    · subst e2700; rw [ha, v2701]; norm_num [Lq457] <;> linarith [W2700]
    by_cases e2704 : k = 2704
    · subst e2704; rw [ha, v2705]; norm_num [Lq457] <;> linarith [W2704]
    by_cases e2712 : k = 2712
    · subst e2712; rw [ha, v2713]; norm_num [Lq457] <;> linarith [W2712]
    by_cases e2724 : k = 2724
    · subst e2724; rw [ha, v2725]; norm_num [Lq457] <;> linarith [W2724]
    by_cases e2728 : k = 2728
    · subst e2728; rw [ha, v2729]; norm_num [Lq457] <;> linarith [W2728]
    by_cases e2740 : k = 2740
    · subst e2740; rw [ha, v2741]; norm_num [Lq457] <;> linarith [W2740]
    by_cases e2744 : k = 2744
    · subst e2744; rw [ha, v2745]; norm_num [Lq457] <;> linarith [W2744]
    by_cases e2776 : k = 2776
    · subst e2776; rw [ha, v2777]; norm_num [Lq457] <;> linarith [W2776]
    by_cases e2788 : k = 2788
    · subst e2788; rw [ha, v2789]; norm_num [Lq457] <;> linarith [W2788]
    by_cases e2800 : k = 2800
    · subst e2800; rw [ha, v2801]; norm_num [Lq457] <;> linarith [W2800]
    by_cases e2816 : k = 2816
    · subst e2816; rw [ha, v2817]; norm_num [Lq457] <;> linarith [W2816]
    by_cases e2824 : k = 2824
    · subst e2824; rw [ha, v2825]; norm_num [Lq457] <;> linarith [W2824]
    by_cases e2856 : k = 2856
    · subst e2856; rw [ha, v2857]; norm_num [Lq457] <;> linarith [W2856]
    by_cases e2884 : k = 2884
    · subst e2884; rw [ha, v2885]; norm_num [Lq457] <;> linarith [W2884]
    by_cases e2896 : k = 2896
    · subst e2896; rw [ha, v2897]; norm_num [Lq457] <;> linarith [W2896]
    by_cases e2916 : k = 2916
    · subst e2916; rw [ha, v2917]; norm_num [Lq457] <;> linarith [W2916]
    by_cases e2924 : k = 2924
    · subst e2924; rw [ha, v2925]; norm_num [Lq457] <;> linarith [W2924]
    by_cases e2928 : k = 2928
    · subst e2928; rw [ha, v2929]; norm_num [Lq457] <;> linarith [W2928]
    by_cases e2952 : k = 2952
    · subst e2952; rw [ha, v2953]; norm_num [Lq457] <;> linarith [W2952]
    by_cases e2956 : k = 2956
    · subst e2956; rw [ha, v2957]; norm_num [Lq457] <;> linarith [W2956]
    by_cases e2964 : k = 2964
    · subst e2964; rw [ha, v2965]; norm_num [Lq457] <;> linarith [W2964]
    by_cases e2976 : k = 2976
    · subst e2976; rw [ha, v2977]; norm_num [Lq457] <;> linarith [W2976]
    by_cases e2988 : k = 2988
    · subst e2988; rw [ha, v2989]; norm_num [Lq457] <;> linarith [W2988]
    by_cases e3028 : k = 3028
    · subst e3028; rw [ha, v3029]; norm_num [Lq457] <;> linarith [W3028]
    by_cases e3040 : k = 3040
    · subst e3040; rw [ha, v3041]; norm_num [Lq457] <;> linarith [W3040]
    by_cases e3060 : k = 3060
    · subst e3060; rw [ha, v3061]; norm_num [Lq457] <;> linarith [W3060]
    by_cases e3088 : k = 3088
    · subst e3088; rw [ha, v3089]; norm_num [Lq457] <;> linarith [W3088]
    by_cases e3108 : k = 3108
    · subst e3108; rw [ha, v3109]; norm_num [Lq457] <;> linarith [W3108]
    by_cases e3136 : k = 3136
    · subst e3136; rw [ha, v3137]; norm_num [Lq457] <;> linarith [W3136]
    by_cases e3160 : k = 3160
    · subst e3160; rw [ha, v3161]; norm_num [Lq457] <;> linarith [W3160]
    by_cases e3180 : k = 3180
    · subst e3180; rw [ha, v3181]; norm_num [Lq457] <;> linarith [W3180]
    by_cases e3204 : k = 3204
    · subst e3204; rw [ha, v3205]; norm_num [Lq457] <;> linarith [W3204]
    by_cases e3208 : k = 3208
    · subst e3208; rw [ha, v3209]; norm_num [Lq457] <;> linarith [W3208]
    by_cases e3220 : k = 3220
    · subst e3220; rw [ha, v3221]; norm_num [Lq457] <;> linarith [W3220]
    by_cases e3228 : k = 3228
    · subst e3228; rw [ha, v3229]; norm_num [Lq457] <;> linarith [W3228]
    by_cases e3232 : k = 3232
    · subst e3232; rw [ha, v3233]; norm_num [Lq457] <;> linarith [W3232]
    by_cases e3252 : k = 3252
    · subst e3252; rw [ha, v3253]; norm_num [Lq457] <;> linarith [W3252]
    by_cases e3256 : k = 3256
    · subst e3256; rw [ha, v3257]; norm_num [Lq457] <;> linarith [W3256]
    by_cases e3264 : k = 3264
    · subst e3264; rw [ha, v3265]; norm_num [Lq457] <;> linarith [W3264]
    by_cases e3276 : k = 3276
    · subst e3276; rw [ha, v3277]; norm_num [Lq457] <;> linarith [W3276]
    by_cases e3292 : k = 3292
    · subst e3292; rw [ha, v3293]; norm_num [Lq457] <;> linarith [W3292]
    by_cases e3300 : k = 3300
    · subst e3300; rw [ha, v3301]; norm_num [Lq457] <;> linarith [W3300]
    by_cases e3304 : k = 3304
    · subst e3304; rw [ha, v3305]; norm_num [Lq457] <;> linarith [W3304]
    by_cases e3320 : k = 3320
    · subst e3320; rw [ha, v3321]; norm_num [Lq457] <;> linarith [W3320]
    by_cases e3340 : k = 3340
    · subst e3340; rw [ha, v3341]; norm_num [Lq457] <;> linarith [W3340]
    by_cases e3348 : k = 3348
    · subst e3348; rw [ha, v3349]; norm_num [Lq457] <;> linarith [W3348]
    by_cases e3356 : k = 3356
    · subst e3356; rw [ha, v3357]; norm_num [Lq457] <;> linarith [W3356]
    by_cases e3360 : k = 3360
    · subst e3360; rw [ha, v3361]; norm_num [Lq457] <;> linarith [W3360]
    by_cases e3364 : k = 3364
    · subst e3364; rw [ha, v3365]; norm_num [Lq457] <;> linarith [W3364]
    by_cases e3384 : k = 3384
    · subst e3384; rw [ha, v3385]; norm_num [Lq457] <;> linarith [W3384]
    by_cases e3392 : k = 3392
    · subst e3392; rw [ha, v3393]; norm_num [Lq457] <;> linarith [W3392]
    by_cases e3424 : k = 3424
    · subst e3424; rw [ha, v3425]; norm_num [Lq457] <;> linarith [W3424]
    by_cases e3480 : k = 3480
    · subst e3480; rw [ha, v3481]; norm_num [Lq457] <;> linarith [W3480]
    by_cases e3484 : k = 3484
    · subst e3484; rw [ha, v3485]; norm_num [Lq457] <;> linarith [W3484]
    by_cases e3516 : k = 3516
    · subst e3516; rw [ha, v3517]; norm_num [Lq457] <;> linarith [W3516]
    by_cases e3528 : k = 3528
    · subst e3528; rw [ha, v3529]; norm_num [Lq457] <;> linarith [W3528]
    by_cases e3540 : k = 3540
    · subst e3540; rw [ha, v3541]; norm_num [Lq457] <;> linarith [W3540]
    by_cases e3588 : k = 3588
    · subst e3588; rw [ha, v3589]; norm_num [Lq457] <;> linarith [W3588]
    by_cases e3600 : k = 3600
    · subst e3600; rw [ha, v3601]; norm_num [Lq457] <;> linarith [W3600]
    by_cases e3608 : k = 3608
    · subst e3608; rw [ha, v3609]; norm_num [Lq457] <;> linarith [W3608]
    by_cases e3612 : k = 3612
    · subst e3612; rw [ha, v3613]; norm_num [Lq457] <;> linarith [W3612]
    by_cases e3616 : k = 3616
    · subst e3616; rw [ha, v3617]; norm_num [Lq457] <;> linarith [W3616]
    by_cases e3644 : k = 3644
    · subst e3644; rw [ha, v3645]; norm_num [Lq457] <;> linarith [W3644]
    by_cases e3664 : k = 3664
    · subst e3664; rw [ha, v3665]; norm_num [Lq457] <;> linarith [W3664]
    by_cases e3696 : k = 3696
    · subst e3696; rw [ha, v3697]; norm_num [Lq457] <;> linarith [W3696]
    by_cases e3700 : k = 3700
    · subst e3700; rw [ha, v3701]; norm_num [Lq457] <;> linarith [W3700]
    by_cases e3760 : k = 3760
    · subst e3760; rw [ha, v3761]; norm_num [Lq457] <;> linarith [W3760]
    by_cases e3768 : k = 3768
    · subst e3768; rw [ha, v3769]; norm_num [Lq457] <;> linarith [W3768]
    by_cases e3784 : k = 3784
    · subst e3784; rw [ha, v3785]; norm_num [Lq457] <;> linarith [W3784]
    by_cases e3788 : k = 3788
    · subst e3788; rw [ha, v3789]; norm_num [Lq457] <;> linarith [W3788]
    by_cases e3792 : k = 3792
    · subst e3792; rw [ha, v3793]; norm_num [Lq457] <;> linarith [W3792]
    by_cases e3796 : k = 3796
    · subst e3796; rw [ha, v3797]; norm_num [Lq457] <;> linarith [W3796]
    by_cases e3804 : k = 3804
    · subst e3804; rw [ha, v3805]; norm_num [Lq457] <;> linarith [W3804]
    by_cases e3808 : k = 3808
    · subst e3808; rw [ha, v3809]; norm_num [Lq457] <;> linarith [W3808]
    by_cases e3820 : k = 3820
    · subst e3820; rw [ha, v3821]; norm_num [Lq457] <;> linarith [W3820]
    by_cases e3832 : k = 3832
    · subst e3832; rw [ha, v3833]; norm_num [Lq457] <;> linarith [W3832]
    by_cases e3844 : k = 3844
    · subst e3844; rw [ha, v3845]; norm_num [Lq457] <;> linarith [W3844]
    by_cases e3864 : k = 3864
    · subst e3864; rw [ha, v3865]; norm_num [Lq457] <;> linarith [W3864]
    by_cases e3876 : k = 3876
    · subst e3876; rw [ha, v3877]; norm_num [Lq457] <;> linarith [W3876]
    by_cases e3880 : k = 3880
    · subst e3880; rw [ha, v3881]; norm_num [Lq457] <;> linarith [W3880]
    by_cases e3896 : k = 3896
    · subst e3896; rw [ha, v3897]; norm_num [Lq457] <;> linarith [W3896]
    by_cases e3916 : k = 3916
    · subst e3916; rw [ha, v3917]; norm_num [Lq457] <;> linarith [W3916]
    by_cases e3924 : k = 3924
    · subst e3924; rw [ha, v3925]; norm_num [Lq457] <;> linarith [W3924]
    by_cases e3964 : k = 3964
    · subst e3964; rw [ha, v3965]; norm_num [Lq457] <;> linarith [W3964]
    by_cases e3968 : k = 3968
    · subst e3968; rw [ha, v3969]; norm_num [Lq457] <;> linarith [W3968]
    by_cases e3972 : k = 3972
    · subst e3972; rw [ha, v3973]; norm_num [Lq457] <;> linarith [W3972]
    by_cases e3984 : k = 3984
    · subst e3984; rw [ha, v3985]; norm_num [Lq457] <;> linarith [W3984]
    by_cases e4012 : k = 4012
    · subst e4012; rw [ha, v4013]; norm_num [Lq457] <;> linarith [W4012]
    by_cases e4020 : k = 4020
    · subst e4020; rw [ha, v4021]; norm_num [Lq457] <;> linarith [W4020]
    by_cases e4044 : k = 4044
    · subst e4044; rw [ha, v4045]; norm_num [Lq457] <;> linarith [W4044]
    by_cases e4048 : k = 4048
    · subst e4048; rw [ha, v4049]; norm_num [Lq457] <;> linarith [W4048]
    by_cases e4056 : k = 4056
    · subst e4056; rw [ha, v4057]; norm_num [Lq457] <;> linarith [W4056]
    by_cases e4068 : k = 4068
    · subst e4068; rw [ha, v4069]; norm_num [Lq457] <;> linarith [W4068]
    by_cases e4072 : k = 4072
    · subst e4072; rw [ha, v4073]; norm_num [Lq457] <;> linarith [W4072]
    by_cases e4092 : k = 4092
    · subst e4092; rw [ha, v4093]; norm_num [Lq457] <;> linarith [W4092]
    by_cases e4096 : k = 4096
    · subst e4096; rw [ha, v4097]; norm_num [Lq457] <;> linarith [W4096]
    by_cases e4128 : k = 4128
    · subst e4128; rw [ha, v4129]; norm_num [Lq457] <;> linarith [W4128]
    by_cases e4140 : k = 4140
    · subst e4140; rw [ha, v4141]; norm_num [Lq457] <;> linarith [W4140]
    by_cases e4144 : k = 4144
    · subst e4144; rw [ha, v4145]; norm_num [Lq457] <;> linarith [W4144]
    by_cases e4148 : k = 4148
    · subst e4148; rw [ha, v4149]; norm_num [Lq457] <;> linarith [W4148]
    by_cases e4156 : k = 4156
    · subst e4156; rw [ha, v4157]; norm_num [Lq457] <;> linarith [W4156]
    by_cases e4164 : k = 4164
    · subst e4164; rw [ha, v4165]; norm_num [Lq457] <;> linarith [W4164]
    by_cases e4224 : k = 4224
    · subst e4224; rw [ha, v4225]; norm_num [Lq457] <;> linarith [W4224]
    by_cases e4228 : k = 4228
    · subst e4228; rw [ha, v4229]; norm_num [Lq457] <;> linarith [W4228]
    by_cases e4264 : k = 4264
    · subst e4264; rw [ha, v4265]; norm_num [Lq457] <;> linarith [W4264]
    by_cases e4272 : k = 4272
    · subst e4272; rw [ha, v4273]; norm_num [Lq457] <;> linarith [W4272]
    by_cases e4288 : k = 4288
    · subst e4288; rw [ha, v4289]; norm_num [Lq457] <;> linarith [W4288]
    by_cases e4292 : k = 4292
    · subst e4292; rw [ha, v4293]; norm_num [Lq457] <;> linarith [W4292]
    by_cases e4296 : k = 4296
    · subst e4296; rw [ha, v4297]; norm_num [Lq457] <;> linarith [W4296]
    by_cases e4324 : k = 4324
    · subst e4324; rw [ha, v4325]; norm_num [Lq457] <;> linarith [W4324]
    by_cases e4348 : k = 4348
    · subst e4348; rw [ha, v4349]; norm_num [Lq457] <;> linarith [W4348]
    have eL : Lq457 k = 0 := by simp [Lq457, e0, e4, e8, e12, e16, e24, e28, e36, e40, e44, e48, e52, e60, e64, e72, e80, e84, e88, e96, e100, e108, e112, e116, e120, e124, e136, e144, e148, e152, e156, e168, e172, e180, e184, e192, e196, e204, e220, e224, e228, e232, e240, e244, e256, e260, e264, e268, e276, e280, e288, e292, e304, e312, e316, e324, e332, e336, e348, e352, e360, e364, e368, e372, e376, e388, e396, e400, e404, e408, e420, e424, e432, e440, e444, e448, e460, e476, e480, e484, e492, e504, e508, e520, e528, e532, e540, e544, e548, e556, e564, e568, e576, e584, e592, e600, e604, e612, e616, e624, e628, e636, e640, e652, e656, e660, e672, e676, e684, e688, e696, e700, e708, e724, e728, e732, e744, e756, e760, e764, e768, e772, e784, e792, e796, e800, e808, e820, e828, e832, e840, e844, e852, e856, e864, e872, e876, e880, e900, e904, e908, e924, e928, e936, e940, e948, e952, e960, e964, e976, e980, e984, e996, e1008, e1012, e1016, e1020, e1024, e1032, e1036, e1048, e1052, e1060, e1068, e1072, e1088, e1092, e1096, e1104, e1108, e1116, e1124, e1128, e1144, e1152, e1156, e1164, e1180, e1188, e1192, e1200, e1204, e1212, e1216, e1224, e1228, e1232, e1236, e1240, e1248, e1260, e1296, e1312, e1344, e1368, e1372, e1380, e1404, e1412, e1416, e1432, e1444, e1452, e1468, e1480, e1488, e1492, e1512, e1516, e1520, e1524, e1548, e1556, e1584, e1608, e1612, e1620, e1628, e1648, e1656, e1664, e1668, e1684, e1720, e1736, e1740, e1744, e1752, e1764, e1768, e1776, e1780, e1800, e1804, e1812, e1848, e1860, e1872, e1876, e1888, e1944, e1960, e1972, e1984, e1992, e1996, e2024, e2028, e2040, e2044, e2052, e2056, e2060, e2068, e2096, e2112, e2124, e2136, e2140, e2152, e2196, e2208, e2220, e2244, e2248, e2268, e2272, e2296, e2312, e2348, e2352, e2356, e2376, e2404, e2416, e2436, e2440, e2464, e2492, e2500, e2508, e2524, e2532, e2548, e2556, e2592, e2604, e2608, e2632, e2636, e2644, e2656, e2688, e2700, e2704, e2712, e2724, e2728, e2740, e2744, e2776, e2788, e2800, e2816, e2824, e2856, e2884, e2896, e2916, e2924, e2928, e2952, e2956, e2964, e2976, e2988, e3028, e3040, e3060, e3088, e3108, e3136, e3160, e3180, e3204, e3208, e3220, e3228, e3232, e3252, e3256, e3264, e3276, e3292, e3300, e3304, e3320, e3340, e3348, e3356, e3360, e3364, e3384, e3392, e3424, e3480, e3484, e3516, e3528, e3540, e3588, e3600, e3608, e3612, e3616, e3644, e3664, e3696, e3700, e3760, e3768, e3784, e3788, e3792, e3796, e3804, e3808, e3820, e3832, e3844, e3864, e3876, e3880, e3896, e3916, e3924, e3964, e3968, e3972, e3984, e4012, e4020, e4044, e4048, e4056, e4068, e4072, e4092, e4096, e4128, e4140, e4144, e4148, e4156, e4164, e4224, e4228, e4264, e4272, e4288, e4292, e4296, e4324, e4348]
    rw [eL]; push_cast
    refine mul_nonneg ?_ (hw0 k)
    rw [ha]
    exact_mod_cast cn457 (k + 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hs : ∑ k ∈ Finset.range 4399, ((Lq457 k : ℚ) : ℝ) = ((((3015397469 / 1000000 : ℚ) : ℚ) : ℚ) : ℝ) := by
    rw [← Rat.cast_sum, Lsum457]
  have hS : (((((3015397469 / 1000000 : ℚ) : ℚ) : ℚ) : ℝ)) = (3015397469 / 1000000 : ℝ) := by norm_num
  have := Finset.sum_le_sum hterm
  rw [hs, hS] at this
  show (1000 : ℝ) ≤ ∑ k ∈ Finset.range 4399, a k * w k
  linarith

theorem tail457 (c : ℝ) (h : (243 / 100000 : ℝ) ≤ c) :
    (4 / (c ^ 3 * ((((4399 : ℕ) : ℝ)) + 1))) * Real.exp (-c) ^ (4399 + 1) * (1 - Real.exp (-c))⁻¹ < 1000 := by
  have hc0 : (0 : ℝ) < (243 / 100000 : ℝ) := by norm_num
  have hc : 0 < c := lt_of_lt_of_le hc0 h
  have hr : Real.exp (-c) ≤ 1 / (1 + (243 / 100000 : ℝ) + (243 / 100000 : ℝ) ^ 2 / 2) :=
    le_trans (Real.exp_le_exp.2 (by linarith)) (expneg_le_quad _ hc0.le)
  have hpos : (0 : ℝ) < 1 - 1 / (1 + (243 / 100000 : ℝ) + (243 / 100000 : ℝ) ^ 2 / 2) := by norm_num
  have h1 : 1 - 1 / (1 + (243 / 100000 : ℝ) + (243 / 100000 : ℝ) ^ 2 / 2) ≤ 1 - Real.exp (-c) := by linarith
  have hC : 4 / (c ^ 3 * ((((4399 : ℕ) : ℝ)) + 1)) ≤ 4 / ((243 / 100000 : ℝ) ^ 3 * ((((4399 : ℕ) : ℝ)) + 1)) := by
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    gcongr
  have hE : 0 ≤ Real.exp (-c) := (Real.exp_pos _).le
  have hP : Real.exp (-c) ^ (4399 + 1) ≤ (1 / (1 + (243 / 100000 : ℝ) + (243 / 100000 : ℝ) ^ 2 / 2)) ^ (4399 + 1) :=
    pow_le_pow_left₀ hE hr _
  have hI : (1 - Real.exp (-c))⁻¹ ≤ (1 - 1 / (1 + (243 / 100000 : ℝ) + (243 / 100000 : ℝ) ^ 2 / 2))⁻¹ := inv_anti₀ hpos h1
  have hI0 : 0 ≤ (1 - Real.exp (-c))⁻¹ := inv_nonneg.2 (by linarith)
  refine lt_of_le_of_lt (mul_le_mul (mul_le_mul hC hP (by positivity) (by positivity)) hI hI0 (by positivity)) ?_
  rw [show (4399 + 1 : ℕ) = 55 * 80 from rfl, pow_mul]
  norm_num

theorem cb457 : (121523 / 50000000 : ℝ) ≤ (2 * Real.pi / Real.sqrt 6683168) ∧ (2 * Real.pi / Real.sqrt 6683168) ≤ (1215231 / 500000000 : ℝ) := by
  have hs1 : (1292591 / 500 : ℝ) ≤ Real.sqrt 6683168 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hs2 : Real.sqrt 6683168 ≤ (2585183 / 1000 : ℝ) := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hp1 := Real.pi_gt_d6
  have hp2 := Real.pi_lt_d6
  have hs0 : 0 < Real.sqrt 6683168 := by positivity
  constructor
  · rw [le_div_iff₀ hs0]; nlinarith
  · rw [div_le_iff₀ hs0]; nlinarith

/-- **E457 BRIDGE** (y² = x³ − 457²x, root number +1): a meromorphic continuation L of the Hasse-Weil L-series,
    an entire completed Λ = G · L with G analytic and nonzero at 1, the functional equation Λ(2 − s) = Λ(s),
    and Λ''(1) ≠ 0 (Λ''(1) = 2 ∫_(1,∞) log² t · F t ≥ 2000, kernel-checked head + tail certificate). -/
theorem E457_bridge : ∃ L Λ G : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation (EnT41.EnQ 457).toAffine L ∧
    AnalyticAt ℂ L 1 ∧ AnalyticAt ℂ G 1 ∧ G 1 ≠ 0 ∧ (∀ s, Λ s = G s * L s) ∧ AnalyticAt ℂ Λ 1 ∧
    (∀ s, Λ (2 - s) = Λ s) ∧ iteratedDeriv 2 Λ 1 ≠ 0 := by
  obtain ⟨Fr, M, κ, c, d, Gr, hMv, hcv, hM, hκ, hc, hd, hcont, hFE, hdec, hser, hGr, hGr0, hmatch⟩ :=
    E457_package_c
  obtain ⟨P, Gp, F, hfg, h0, hg, hk, he, hGp, hGp0, hm, hF, hcF, hFEF, hserF⟩ :=
    plus_pair_of_scaled_kernel Fr M κ c hM hκ (fun k => (((EnT41.EnQ 457).LFunction (k + 1) : ℤ) : ℝ))
      (EnT41.EnQ 457).toAffine.LSeries Gr hcont hFE hd hdec hser hGr hGr0 hmatch
  have hΛ : Differentiable ℂ P.Λ := fun s => P.differentiableAt_Λ (Or.inr h0) (Or.inr hg)
  obtain ⟨L, G, hL, hL1, hGa, hG1, hΛGL⟩ := split_LG (EnT41.EnQ 457) P.Λ Gp hΛ hGp (hGp0 1 (by norm_num))
    (fun s hs => hGp0 s (by linarith)) hm
  refine ⟨L, P.Λ, G, hL, hL1, hGa, hG1, hΛGL, hΛ.analyticAt 1, plus_FE P hfg h0 hg hk he, ?_⟩
  obtain ⟨hint, hd2⟩ := iteratedDeriv_two_Λ P h0 hg F hF hcF
  rw [hd2, logsq_half F hFEF hint]
  have hM0 : M = 6683168 := by rw [hMv]; norm_num
  have hcc : c = 2 * Real.pi / Real.sqrt 6683168 := by rw [hcv, hM0]
  obtain ⟨hc1, hc2⟩ := cb457
  rw [← hcc] at hc1 hc2
  have ha : ∀ k : ℕ, |(((EnT41.EnQ 457).LFunction (k + 1) : ℤ) : ℝ)| ≤ ((k : ℝ) + 1) ^ 2 := by
    intro k
    have h := E457_abs_le_sq (k + 1)
    have h' : |(((EnT41.EnQ 457).LFunction (k + 1) : ℤ) : ℝ)| ≤ (((k + 1 : ℕ) : ℤ) : ℝ) ^ 2 := by exact_mod_cast h
    simpa using h'
  have hpos := logsq_pos_of_cert F (fun k => (((EnT41.EnQ 457).LFunction (k + 1) : ℤ) : ℝ)) c hc ha
    (fun t ht => hserF t (by linarith)) 4399 1000 (head457 c hc1 hc2) (tail457 c (by linarith))
  have h2 : (0 : ℝ) < 2 * ∫ t in Ioi (1 : ℝ), Real.log t ^ 2 * F t := by linarith
  exact_mod_cast h2.ne'

end B457

#print axioms B457.head457
#print axioms B457.tail457
#print axioms B457.E457_bridge
