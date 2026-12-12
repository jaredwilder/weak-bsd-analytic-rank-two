import E41Analytic
/-! E41 BRIDGE, analytic core (sign +1): the E41 analytic package with its constants exposed and its normalizer
nonvanishing on Re s > 0; the sign-PLUS self-dual weight-2 pair; Λ entire with Λ(2 - s) = Λ(s);
Λ''(1) = 2 ∫_(1,∞) log² t · F t; and the meromorphic L / analytic G split Λ = G · L. -/
set_option maxHeartbeats 4000000
open HurwitzZeta Filter Asymptotics MeasureTheory Set
open scoped Topology

namespace B257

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

/-- |a_m(E_257)| ≤ m² (twist of 32a by the Jacobi symbol mod 257); copy of E41_abs_le_sq. -/
theorem E257_abs_le_sq (m : ℕ) : |(EnT41.EnQ 257).LFunction m| ≤ (m : ℤ) ^ 2 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  haveI : Fact (Nat.Prime 257) := ⟨by norm_num⟩
  have h := EnT41.En_coeff_match_chi 257 (by norm_num) m hm.ne'
  rw [EnT41.χn_eq_jacobiSym 257 m] at h
  change |(EnT41.EnQ 257).LFunction m| ≤ (m : ℤ) ^ 2
  rw [h, abs_mul]
  have hχ : |jacobiSym (m : ℤ) 257| ≤ 1 := by
    rcases jacobiSym.trichotomy (m : ℤ) 257 with h | h | h <;> simp [h]
  have := E32_abs_le_sq m
  calc |jacobiSym (m : ℤ) 257| * |E32Q.LFunction m| ≤ 1 * |E32Q.LFunction m| :=
        mul_le_mul_of_nonneg_right hχ (abs_nonneg _)
    _ ≤ (m : ℤ) ^ 2 := by linarith

/-- The E257 package, constants exposed: M = 2·1028², c = 2π/√M. -/
theorem E257_package_c : ∃ (Fr : ℝ → ℝ) (M κ c d : ℝ) (Gr : ℂ → ℂ),
      M = 2 * ((4 * 257 : ℕ) : ℝ) ^ 2 ∧ c = 2 * Real.pi / Real.sqrt M ∧
      0 < M ∧ κ ≠ 0 ∧ 0 < c ∧ 0 < d ∧ ContinuousOn Fr (Set.Ioi 0) ∧
      (∀ x : ℝ, 0 < x → Fr (1 / x) = (M * x ^ 2) * Fr (M * x)) ∧
      ((fun x => Fr x) =O[atTop] (fun x => Real.exp (-d * x))) ∧
      (∀ x : ℝ, 0 < x → Fr x = κ * ∑' k : ℕ, (((EnT41.EnQ 257).LFunction (k + 1) : ℤ) : ℝ) *
        Real.exp (-(c / Real.sqrt M * (k + 1) * x))) ∧
      Differentiable ℂ Gr ∧ (∀ s : ℂ, 0 < s.re → Gr s ≠ 0) ∧
      (∀ s : ℂ, 3 / 2 < s.re → mellin (fun x => (Fr x : ℂ)) s * Gr s = (EnT41.EnQ 257).toAffine.LSeries s) := by
  haveI : Fact (Nat.Prime 257) := ⟨by norm_num⟩
  have hW : ∀ m : ℕ, m ≠ 0 → (EnT41.EnQ 257).LFunction m = jacobiSym (m : ℤ) 257 * E32Q.LFunction m := by
    intro m hm
    rw [← EnT41.χn_eq_jacobiSym 257 m]
    exact EnT41.En_coeff_match_chi 257 (by norm_num) m hm
  have hE : ∀ m : ℕ, E32Q.LFunction m = hcE m := fun m => E32_LFunction_eq_hc m
  exact package_c 257 ⟨by norm_num, by norm_num⟩ (EnT41.EnQ 257) E32Q hW hE E257_abs_le_sq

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

end B257

#print axioms B257.E257_package_c
#print axioms B257.plus_pair_of_scaled_kernel
#print axioms B257.iteratedDeriv_two_Λ
#print axioms B257.logsq_half
#print axioms B257.split_LG

/-! ### The second-moment weights w2(b) = ∫_(1,∞) log² t · e^{-bt}: integrability, upper and lower bounds. -/
namespace B257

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

end B257

#print axioms B257.w2_U
#print axioms B257.w2_L
#print axioms B257.logsq_pos_of_cert

/-! ### E257 numeric certificate: Λ''(1)/2 = ∫_(1,∞) log² t · F t ≥ 900 > 0 (head K = 2099, staircase w(0) ≥ 4960,
closed-form tail < 900). Coefficients a_m = (m/257)·a_m(32a) checked by `decide +kernel`. -/
set_option maxRecDepth 400000
set_option synthInstance.maxSize 1000000
set_option synthInstance.maxHeartbeats 0
namespace B257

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

def chiT257 : List ℤ := [0, 1, 1, -1, 1, -1, -1, -1, 1, 1, -1, 1, -1, 1, -1, 1, 1, 1, 1, -1, -1, 1, 1, 1, -1, 1, 1, -1, -1, 1, 1, 1, 1, -1, 1, 1, 1, -1, -1, -1, -1, -1, 1, -1, 1, -1, 1, -1, -1, 1, 1, -1, 1, -1, -1, -1, -1, 1, 1, 1, 1, 1, 1, -1, 1, -1, -1, 1, 1, -1, 1, -1, 1, 1, -1, -1, -1, -1, -1, 1, -1, 1, -1, -1, 1, -1, -1, -1, 1, 1, -1, -1, 1, -1, -1, 1, -1, -1, 1, 1, 1, -1, -1, -1, 1, -1, -1, -1, -1, -1, -1, 1, -1, 1, 1, -1, 1, 1, 1, -1, 1, 1, 1, 1, 1, -1, -1, -1, 1, 1, -1, -1, -1, 1, 1, 1, 1, 1, -1, 1, 1, 1, -1, 1, 1, -1, 1, -1, -1, -1, -1, -1, -1, 1, -1, -1, -1, 1, 1, 1, -1, -1, 1, -1, -1, 1, -1, -1, 1, 1, -1, -1, -1, 1, -1, -1, 1, -1, 1, -1, -1, -1, -1, -1, 1, 1, -1, 1, -1, 1, 1, -1, -1, 1, -1, 1, 1, 1, 1, 1, 1, -1, -1, -1, -1, 1, -1, 1, 1, -1, -1, 1, -1, 1, -1, 1, -1, -1, -1, -1, -1, 1, 1, 1, -1, 1, 1, 1, 1, -1, -1, 1, 1, -1, 1, 1, 1, -1, -1, 1, 1, 1, 1, -1, 1, -1, 1, -1, 1, 1, -1, -1, -1, 1, -1, 1, 1]
def chi257 (m : ℕ) : ℤ := chiT257.getD (m % 257) 0
def cF257 (m : ℕ) : ℤ := chi257 m * hcS m (Nat.sqrt m)

theorem jac257 (m : ℕ) : jacobiSym (m : ℤ) 257 = chi257 m := by
  rw [jacobiSym.mod_left]
  have e : ((m : ℤ) % ((257 : ℕ) : ℤ)) = ((m % 257 : ℕ) : ℤ) := by omega
  have e2 : chi257 m = chi257 (m % 257) := by simp only [chi257, Nat.mod_mod]
  rw [e, e2]
  have hr := Nat.mod_lt m (by norm_num : 257 > 0)
  generalize m % 257 = r at hr ⊢
  interval_cases r <;> norm_num [chi257, chiT257]

theorem aval257 (m : ℕ) (hm : m ≠ 0) : (EnT41.EnQ 257).LFunction m = cF257 m := by
  haveI : Fact (Nat.Prime 257) := ⟨by norm_num⟩
  have h : (EnT41.EnQ 257).LFunction m = jacobiSym (m : ℤ) 257 * E32Q.LFunction m := by
    rw [← EnT41.χn_eq_jacobiSym 257 m]
    exact EnT41.En_coeff_match_chi 257 (by norm_num) m hm
  rw [h, E32_LFunction_eq_hc, jac257, hc_fast, hcF_eq_hcS]
  rfl

theorem cv257_1 : cF257 1 = 1 := by decide +kernel
theorem cv257_9 : cF257 9 = -3 := by decide +kernel
theorem cv257_25 : cF257 25 = -1 := by decide +kernel
theorem cv257_29 : cF257 29 = -10 := by decide +kernel
theorem cv257_41 : cF257 41 = -10 := by decide +kernel
theorem cv257_45 : cF257 45 = -6 := by decide +kernel
theorem cv257_49 : cF257 49 = -7 := by decide +kernel
theorem cv257_53 : cF257 53 = -14 := by decide +kernel
theorem cv257_61 : cF257 61 = -10 := by decide +kernel
theorem cv257_73 : cF257 73 = -6 := by decide +kernel
theorem cv257_97 : cF257 97 = -18 := by decide +kernel
theorem cv257_109 : cF257 109 = -6 := by decide +kernel
theorem cv257_113 : cF257 113 = -14 := by decide +kernel
theorem cv257_117 : cF257 117 = -18 := by decide +kernel
theorem cv257_121 : cF257 121 = -11 := by decide +kernel
theorem cv257_125 : cF257 125 = -12 := by decide +kernel
theorem cv257_137 : cF257 137 = -22 := by decide +kernel
theorem cv257_145 : cF257 145 = -20 := by decide +kernel
theorem cv257_149 : cF257 149 = -14 := by decide +kernel
theorem cv257_153 : cF257 153 = -6 := by decide +kernel
theorem cv257_173 : cF257 173 = -26 := by decide +kernel
theorem cv257_193 : cF257 193 = -14 := by decide +kernel
theorem cv257_197 : cF257 197 = -2 := by decide +kernel
theorem cv257_205 : cF257 205 = -20 := by decide +kernel
theorem cv257_229 : cF257 229 = -30 := by decide +kernel
theorem cv257_233 : cF257 233 = -26 := by decide +kernel
theorem cv257_241 : cF257 241 = -30 := by decide +kernel
theorem cv257_245 : cF257 245 = -14 := by decide +kernel
theorem cv257_265 : cF257 265 = -28 := by decide +kernel
theorem cv257_281 : cF257 281 = -10 := by decide +kernel
theorem cv257_289 : cF257 289 = -13 := by decide +kernel
theorem cv257_293 : cF257 293 = -34 := by decide +kernel
theorem cv257_305 : cF257 305 = -20 := by decide +kernel
theorem cv257_313 : cF257 313 = -26 := by decide +kernel
theorem cv257_325 : cF257 325 = -6 := by decide +kernel
theorem cv257_333 : cF257 333 = -6 := by decide +kernel
theorem cv257_337 : cF257 337 = -18 := by decide +kernel
theorem cv257_349 : cF257 349 = -10 := by decide +kernel
theorem cv257_353 : cF257 353 = -34 := by decide +kernel
theorem cv257_361 : cF257 361 = -19 := by decide +kernel
theorem cv257_365 : cF257 365 = -12 := by decide +kernel
theorem cv257_377 : cF257 377 = -60 := by decide +kernel
theorem cv257_421 : cF257 421 = -30 := by decide +kernel
theorem cv257_425 : cF257 425 = -2 := by decide +kernel
theorem cv257_461 : cF257 461 = -38 := by decide +kernel
theorem cv257_485 : cF257 485 = -36 := by decide +kernel
theorem cv257_493 : cF257 493 = -20 := by decide +kernel
theorem cv257_529 : cF257 529 = -23 := by decide +kernel
theorem cv257_533 : cF257 533 = -60 := by decide +kernel
theorem cv257_545 : cF257 545 = -12 := by decide +kernel
theorem cv257_557 : cF257 557 = -38 := by decide +kernel
theorem cv257_565 : cF257 565 = -28 := by decide +kernel
theorem cv257_569 : cF257 569 = -26 := by decide +kernel
theorem cv257_577 : cF257 577 = -2 := by decide +kernel
theorem cv257_585 : cF257 585 = -36 := by decide +kernel
theorem cv257_593 : cF257 593 = -46 := by decide +kernel
theorem cv257_601 : cF257 601 = -10 := by decide +kernel
theorem cv257_605 : cF257 605 = -22 := by decide +kernel
theorem cv257_613 : cF257 613 = -34 := by decide +kernel
theorem cv257_625 : cF257 625 = -19 := by decide +kernel
theorem cv257_637 : cF257 637 = -42 := by decide +kernel
theorem cv257_641 : cF257 641 = -50 := by decide +kernel
theorem cv257_653 : cF257 653 = -26 := by decide +kernel
theorem cv257_673 : cF257 673 = -46 := by decide +kernel
theorem cv257_685 : cF257 685 = -44 := by decide +kernel
theorem cv257_689 : cF257 689 = -84 := by decide +kernel
theorem cv257_697 : cF257 697 = -20 := by decide +kernel
theorem cv257_701 : cF257 701 = -10 := by decide +kernel
theorem cv257_729 : cF257 729 = -27 := by decide +kernel
theorem cv257_733 : cF257 733 = -54 := by decide +kernel
theorem cv257_745 : cF257 745 = -28 := by decide +kernel
theorem cv257_765 : cF257 765 = -12 := by decide +kernel
theorem cv257_773 : cF257 773 = -34 := by decide +kernel
theorem cv257_793 : cF257 793 = -60 := by decide +kernel
theorem cv257_801 : cF257 801 = -30 := by decide +kernel
theorem cv257_809 : cF257 809 = -10 := by decide +kernel
theorem cv257_821 : cF257 821 = -50 := by decide +kernel
theorem cv257_833 : cF257 833 = -14 := by decide +kernel
theorem cv257_853 : cF257 853 = -46 := by decide +kernel
theorem cv257_857 : cF257 857 = -58 := by decide +kernel
theorem cv257_865 : cF257 865 = -52 := by decide +kernel
theorem cv257_881 : cF257 881 = -50 := by decide +kernel
theorem cv257_901 : cF257 901 = -28 := by decide +kernel
theorem cv257_909 : cF257 909 = -6 := by decide +kernel
theorem cv257_925 : cF257 925 = -2 := by decide +kernel
theorem cv257_929 : cF257 929 = -46 := by decide +kernel
theorem cv257_949 : cF257 949 = -36 := by decide +kernel
theorem cv257_953 : cF257 953 = -26 := by decide +kernel
theorem cv257_961 : cF257 961 = -31 := by decide +kernel
theorem cv257_965 : cF257 965 = -28 := by decide +kernel
theorem cv257_985 : cF257 985 = -4 := by decide +kernel
theorem cv257_1021 : cF257 1021 = -22 := by decide +kernel
theorem cv257_1037 : cF257 1037 = -20 := by decide +kernel
theorem cv257_1061 : cF257 1061 = -62 := by decide +kernel
theorem cv257_1073 : cF257 1073 = -20 := by decide +kernel
theorem cv257_1097 : cF257 1097 = -58 := by decide +kernel
theorem cv257_1109 : cF257 1109 = -50 := by decide +kernel
theorem cv257_1117 : cF257 1117 = -42 := by decide +kernel
theorem cv257_1145 : cF257 1145 = -60 := by decide +kernel
theorem cv257_1153 : cF257 1153 = -66 := by decide +kernel
theorem cv257_1165 : cF257 1165 = -52 := by decide +kernel
theorem cv257_1181 : cF257 1181 = -10 := by decide +kernel
theorem cv257_1205 : cF257 1205 = -60 := by decide +kernel
theorem cv257_1217 : cF257 1217 = -62 := by decide +kernel
theorem cv257_1229 : cF257 1229 = -70 := by decide +kernel
theorem cv257_1241 : cF257 1241 = -12 := by decide +kernel
theorem cv257_1249 : cF257 1249 = -30 := by decide +kernel
theorem cv257_1261 : cF257 1261 = -108 := by decide +kernel
theorem cv257_1289 : cF257 1289 = -70 := by decide +kernel
theorem cv257_1297 : cF257 1297 = -2 := by decide +kernel
theorem cv257_1301 : cF257 1301 = -50 := by decide +kernel
theorem cv257_1369 : cF257 1369 = -33 := by decide +kernel
theorem cv257_1373 : cF257 1373 = -74 := by decide +kernel
theorem cv257_1381 : cF257 1381 = -30 := by decide +kernel
theorem cv257_1405 : cF257 1405 = -20 := by decide +kernel
theorem cv257_1413 : cF257 1413 = -66 := by decide +kernel
theorem cv257_1417 : cF257 1417 = -36 := by decide +kernel
theorem cv257_1433 : cF257 1433 = -74 := by decide +kernel
theorem cv257_1445 : cF257 1445 = -26 := by decide +kernel
theorem cv257_1465 : cF257 1465 = -68 := by decide +kernel
theorem cv257_1469 : cF257 1469 = -84 := by decide +kernel
theorem cv257_1481 : cF257 1481 = -70 := by decide +kernel
theorem cv257_1489 : cF257 1489 = -66 := by decide +kernel
theorem cv257_1517 : cF257 1517 = -20 := by decide +kernel
theorem cv257_1521 : cF257 1521 = -69 := by decide +kernel
theorem cv257_1549 : cF257 1549 = -70 := by decide +kernel
theorem cv257_1553 : cF257 1553 = -46 := by decide +kernel
theorem cv257_1565 : cF257 1565 = -52 := by decide +kernel
theorem cv257_1573 : cF257 1573 = -66 := by decide +kernel
theorem cv257_1609 : cF257 1609 = -6 := by decide +kernel
theorem cv257_1625 : cF257 1625 = -72 := by decide +kernel
theorem cv257_1629 : cF257 1629 = -54 := by decide +kernel
theorem cv257_1649 : cF257 1649 = -36 := by decide +kernel
theorem cv257_1665 : cF257 1665 = -12 := by decide +kernel
theorem cv257_1669 : cF257 1669 = -30 := by decide +kernel
theorem cv257_1685 : cF257 1685 = -36 := by decide +kernel
theorem cv257_1697 : cF257 1697 = -82 := by decide +kernel
theorem cv257_1709 : cF257 1709 = -70 := by decide +kernel
theorem cv257_1741 : cF257 1741 = -58 := by decide +kernel
theorem cv257_1745 : cF257 1745 = -20 := by decide +kernel
theorem cv257_1753 : cF257 1753 = -54 := by decide +kernel
theorem cv257_1765 : cF257 1765 = -68 := by decide +kernel
theorem cv257_1777 : cF257 1777 = -78 := by decide +kernel
theorem cv257_1781 : cF257 1781 = -132 := by decide +kernel
theorem cv257_1801 : cF257 1801 = -70 := by decide +kernel
theorem cv257_1805 : cF257 1805 = -38 := by decide +kernel
theorem cv257_1813 : cF257 1813 = -14 := by decide +kernel
theorem cv257_1849 : cF257 1849 = -43 := by decide +kernel
theorem cv257_1853 : cF257 1853 = -12 := by decide +kernel
theorem cv257_1873 : cF257 1873 = -66 := by decide +kernel
theorem cv257_1885 : cF257 1885 = -120 := by decide +kernel
theorem cv257_1889 : cF257 1889 = -34 := by decide +kernel
theorem cv257_1901 : cF257 1901 = -70 := by decide +kernel
theorem cv257_1913 : cF257 1913 = -86 := by decide +kernel
theorem cv257_1921 : cF257 1921 = -28 := by decide +kernel
theorem cv257_1933 : cF257 1933 = -26 := by decide +kernel
theorem cv257_1937 : cF257 1937 = -84 := by decide +kernel
theorem cv257_1949 : cF257 1949 = -86 := by decide +kernel
theorem cv257_1961 : cF257 1961 = -28 := by decide +kernel
theorem cv257_1973 : cF257 1973 = -46 := by decide +kernel
theorem cv257_1989 : cF257 1989 = -36 := by decide +kernel
theorem cv257_1997 : cF257 1997 = -58 := by decide +kernel
theorem cv257_2017 : cF257 2017 = -18 := by decide +kernel
theorem cv257_2025 : cF257 2025 = -9 := by decide +kernel
theorem cv257_2057 : cF257 2057 = -22 := by decide +kernel
theorem cv257_2069 : cF257 2069 = -50 := by decide +kernel
theorem cv257_2089 : cF257 2089 = -90 := by decide +kernel
theorem cv257 : cF257 1 = 1 ∧ cF257 9 = -3 ∧ cF257 25 = -1 ∧ cF257 29 = -10 ∧ cF257 41 = -10 ∧ cF257 45 = -6 ∧ cF257 49 = -7 ∧ cF257 53 = -14 ∧ cF257 61 = -10 ∧ cF257 73 = -6 ∧ cF257 97 = -18 ∧ cF257 109 = -6 ∧ cF257 113 = -14 ∧ cF257 117 = -18 ∧ cF257 121 = -11 ∧ cF257 125 = -12 ∧ cF257 137 = -22 ∧ cF257 145 = -20 ∧ cF257 149 = -14 ∧ cF257 153 = -6 ∧ cF257 173 = -26 ∧ cF257 193 = -14 ∧ cF257 197 = -2 ∧ cF257 205 = -20 ∧ cF257 229 = -30 ∧ cF257 233 = -26 ∧ cF257 241 = -30 ∧ cF257 245 = -14 ∧ cF257 265 = -28 ∧ cF257 281 = -10 ∧ cF257 289 = -13 ∧ cF257 293 = -34 ∧ cF257 305 = -20 ∧ cF257 313 = -26 ∧ cF257 325 = -6 ∧ cF257 333 = -6 ∧ cF257 337 = -18 ∧ cF257 349 = -10 ∧ cF257 353 = -34 ∧ cF257 361 = -19 ∧ cF257 365 = -12 ∧ cF257 377 = -60 ∧ cF257 421 = -30 ∧ cF257 425 = -2 ∧ cF257 461 = -38 ∧ cF257 485 = -36 ∧ cF257 493 = -20 ∧ cF257 529 = -23 ∧ cF257 533 = -60 ∧ cF257 545 = -12 ∧ cF257 557 = -38 ∧ cF257 565 = -28 ∧ cF257 569 = -26 ∧ cF257 577 = -2 ∧ cF257 585 = -36 ∧ cF257 593 = -46 ∧ cF257 601 = -10 ∧ cF257 605 = -22 ∧ cF257 613 = -34 ∧ cF257 625 = -19 ∧ cF257 637 = -42 ∧ cF257 641 = -50 ∧ cF257 653 = -26 ∧ cF257 673 = -46 ∧ cF257 685 = -44 ∧ cF257 689 = -84 ∧ cF257 697 = -20 ∧ cF257 701 = -10 ∧ cF257 729 = -27 ∧ cF257 733 = -54 ∧ cF257 745 = -28 ∧ cF257 765 = -12 ∧ cF257 773 = -34 ∧ cF257 793 = -60 ∧ cF257 801 = -30 ∧ cF257 809 = -10 ∧ cF257 821 = -50 ∧ cF257 833 = -14 ∧ cF257 853 = -46 ∧ cF257 857 = -58 ∧ cF257 865 = -52 ∧ cF257 881 = -50 ∧ cF257 901 = -28 ∧ cF257 909 = -6 ∧ cF257 925 = -2 ∧ cF257 929 = -46 ∧ cF257 949 = -36 ∧ cF257 953 = -26 ∧ cF257 961 = -31 ∧ cF257 965 = -28 ∧ cF257 985 = -4 ∧ cF257 1021 = -22 ∧ cF257 1037 = -20 ∧ cF257 1061 = -62 ∧ cF257 1073 = -20 ∧ cF257 1097 = -58 ∧ cF257 1109 = -50 ∧ cF257 1117 = -42 ∧ cF257 1145 = -60 ∧ cF257 1153 = -66 ∧ cF257 1165 = -52 ∧ cF257 1181 = -10 ∧ cF257 1205 = -60 ∧ cF257 1217 = -62 ∧ cF257 1229 = -70 ∧ cF257 1241 = -12 ∧ cF257 1249 = -30 ∧ cF257 1261 = -108 ∧ cF257 1289 = -70 ∧ cF257 1297 = -2 ∧ cF257 1301 = -50 ∧ cF257 1369 = -33 ∧ cF257 1373 = -74 ∧ cF257 1381 = -30 ∧ cF257 1405 = -20 ∧ cF257 1413 = -66 ∧ cF257 1417 = -36 ∧ cF257 1433 = -74 ∧ cF257 1445 = -26 ∧ cF257 1465 = -68 ∧ cF257 1469 = -84 ∧ cF257 1481 = -70 ∧ cF257 1489 = -66 ∧ cF257 1517 = -20 ∧ cF257 1521 = -69 ∧ cF257 1549 = -70 ∧ cF257 1553 = -46 ∧ cF257 1565 = -52 ∧ cF257 1573 = -66 ∧ cF257 1609 = -6 ∧ cF257 1625 = -72 ∧ cF257 1629 = -54 ∧ cF257 1649 = -36 ∧ cF257 1665 = -12 ∧ cF257 1669 = -30 ∧ cF257 1685 = -36 ∧ cF257 1697 = -82 ∧ cF257 1709 = -70 ∧ cF257 1741 = -58 ∧ cF257 1745 = -20 ∧ cF257 1753 = -54 ∧ cF257 1765 = -68 ∧ cF257 1777 = -78 ∧ cF257 1781 = -132 ∧ cF257 1801 = -70 ∧ cF257 1805 = -38 ∧ cF257 1813 = -14 ∧ cF257 1849 = -43 ∧ cF257 1853 = -12 ∧ cF257 1873 = -66 ∧ cF257 1885 = -120 ∧ cF257 1889 = -34 ∧ cF257 1901 = -70 ∧ cF257 1913 = -86 ∧ cF257 1921 = -28 ∧ cF257 1933 = -26 ∧ cF257 1937 = -84 ∧ cF257 1949 = -86 ∧ cF257 1961 = -28 ∧ cF257 1973 = -46 ∧ cF257 1989 = -36 ∧ cF257 1997 = -58 ∧ cF257 2017 = -18 ∧ cF257 2025 = -9 ∧ cF257 2057 = -22 ∧ cF257 2069 = -50 ∧ cF257 2089 = -90 :=
  ⟨cv257_1, cv257_9, cv257_25, cv257_29, cv257_41, cv257_45, cv257_49, cv257_53, cv257_61, cv257_73, cv257_97, cv257_109, cv257_113, cv257_117, cv257_121, cv257_125, cv257_137, cv257_145, cv257_149, cv257_153, cv257_173, cv257_193, cv257_197, cv257_205, cv257_229, cv257_233, cv257_241, cv257_245, cv257_265, cv257_281, cv257_289, cv257_293, cv257_305, cv257_313, cv257_325, cv257_333, cv257_337, cv257_349, cv257_353, cv257_361, cv257_365, cv257_377, cv257_421, cv257_425, cv257_461, cv257_485, cv257_493, cv257_529, cv257_533, cv257_545, cv257_557, cv257_565, cv257_569, cv257_577, cv257_585, cv257_593, cv257_601, cv257_605, cv257_613, cv257_625, cv257_637, cv257_641, cv257_653, cv257_673, cv257_685, cv257_689, cv257_697, cv257_701, cv257_729, cv257_733, cv257_745, cv257_765, cv257_773, cv257_793, cv257_801, cv257_809, cv257_821, cv257_833, cv257_853, cv257_857, cv257_865, cv257_881, cv257_901, cv257_909, cv257_925, cv257_929, cv257_949, cv257_953, cv257_961, cv257_965, cv257_985, cv257_1021, cv257_1037, cv257_1061, cv257_1073, cv257_1097, cv257_1109, cv257_1117, cv257_1145, cv257_1153, cv257_1165, cv257_1181, cv257_1205, cv257_1217, cv257_1229, cv257_1241, cv257_1249, cv257_1261, cv257_1289, cv257_1297, cv257_1301, cv257_1369, cv257_1373, cv257_1381, cv257_1405, cv257_1413, cv257_1417, cv257_1433, cv257_1445, cv257_1465, cv257_1469, cv257_1481, cv257_1489, cv257_1517, cv257_1521, cv257_1549, cv257_1553, cv257_1565, cv257_1573, cv257_1609, cv257_1625, cv257_1629, cv257_1649, cv257_1665, cv257_1669, cv257_1685, cv257_1697, cv257_1709, cv257_1741, cv257_1745, cv257_1753, cv257_1765, cv257_1777, cv257_1781, cv257_1801, cv257_1805, cv257_1813, cv257_1849, cv257_1853, cv257_1873, cv257_1885, cv257_1889, cv257_1901, cv257_1913, cv257_1921, cv257_1933, cv257_1937, cv257_1949, cv257_1961, cv257_1973, cv257_1989, cv257_1997, cv257_2017, cv257_2025, cv257_2057, cv257_2069, cv257_2089⟩
def spec257 : List ℕ := [9, 25, 29, 41, 45, 49, 53, 61, 73, 97, 109, 113, 117, 121, 125, 137, 145, 149, 153, 173, 193, 197, 205, 229, 233, 241, 245, 265, 281, 289, 293, 305, 313, 325, 333, 337, 349, 353, 361, 365, 377, 421, 425, 461, 485, 493, 529, 533, 545, 557, 565, 569, 577, 585, 593, 601, 605, 613, 625, 637, 641, 653, 673, 685, 689, 697, 701, 729, 733, 745, 765, 773, 793, 801, 809, 821, 833, 853, 857, 865, 881, 901, 909, 925, 929, 949, 953, 961, 965, 985, 1021, 1037, 1061, 1073, 1097, 1109, 1117, 1145, 1153, 1165, 1181, 1205, 1217, 1229, 1241, 1249, 1261, 1289, 1297, 1301, 1369, 1373, 1381, 1405, 1413, 1417, 1433, 1445, 1465, 1469, 1481, 1489, 1517, 1521, 1549, 1553, 1565, 1573, 1609, 1625, 1629, 1649, 1665, 1669, 1685, 1697, 1709, 1741, 1745, 1753, 1765, 1777, 1781, 1801, 1805, 1813, 1849, 1853, 1873, 1885, 1889, 1901, 1913, 1921, 1933, 1937, 1949, 1961, 1973, 1989, 1997, 2017, 2025, 2057, 2069, 2089]
theorem cnC257_0 : (List.range' 0 25).all (fun m => spec257.contains m || decide (0 ≤ cF257 m)) = true := by
  decide +kernel
theorem cnC257_1 : (List.range' 25 25).all (fun m => spec257.contains m || decide (0 ≤ cF257 m)) = true := by
  decide +kernel
theorem cnC257_2 : (List.range' 50 25).all (fun m => spec257.contains m || decide (0 ≤ cF257 m)) = true := by
  decide +kernel
theorem cnC257_3 : (List.range' 75 25).all (fun m => spec257.contains m || decide (0 ≤ cF257 m)) = true := by
  decide +kernel
theorem cnC257_4 : (List.range' 100 25).all (fun m => spec257.contains m || decide (0 ≤ cF257 m)) = true := by
  decide +kernel
theorem cnC257_5 : (List.range' 125 25).all (fun m => spec257.contains m || decide (0 ≤ cF257 m)) = true := by
  decide +kernel
theorem cnC257_6 : (List.range' 150 25).all (fun m => spec257.contains m || decide (0 ≤ cF257 m)) = true := by
  decide +kernel
theorem cnC257_7 : (List.range' 175 25).all (fun m => spec257.contains m || decide (0 ≤ cF257 m)) = true := by
  decide +kernel
theorem cnC257_8 : (List.range' 200 25).all (fun m => spec257.contains m || decide (0 ≤ cF257 m)) = true := by
  decide +kernel
theorem cnC257_9 : (List.range' 225 25).all (fun m => spec257.contains m || decide (0 ≤ cF257 m)) = true := by
  decide +kernel
theorem cnC257_10 : (List.range' 250 25).all (fun m => spec257.contains m || decide (0 ≤ cF257 m)) = true := by
  decide +kernel
theorem cnC257_11 : (List.range' 275 25).all (fun m => spec257.contains m || decide (0 ≤ cF257 m)) = true := by
  decide +kernel
theorem cnC257_12 : (List.range' 300 25).all (fun m => spec257.contains m || decide (0 ≤ cF257 m)) = true := by
  decide +kernel
theorem cnC257_13 : (List.range' 325 25).all (fun m => spec257.contains m || decide (0 ≤ cF257 m)) = true := by
  decide +kernel
theorem cnC257_14 : (List.range' 350 25).all (fun m => spec257.contains m || decide (0 ≤ cF257 m)) = true := by
  decide +kernel
theorem cnC257_15 : (List.range' 375 25).all (fun m => spec257.contains m || decide (0 ≤ cF257 m)) = true := by
  decide +kernel
theorem cnC257_16 : (List.range' 400 25).all (fun m => spec257.contains m || decide (0 ≤ cF257 m)) = true := by
  decide +kernel
theorem cnC257_17 : (List.range' 425 25).all (fun m => spec257.contains m || decide (0 ≤ cF257 m)) = true := by
  decide +kernel
theorem cnC257_18 : (List.range' 450 25).all (fun m => spec257.contains m || decide (0 ≤ cF257 m)) = true := by
  decide +kernel
theorem cnC257_19 : (List.range' 475 25).all (fun m => spec257.contains m || decide (0 ≤ cF257 m)) = true := by
  decide +kernel
theorem cnC257_20 : (List.range' 500 25).all (fun m => spec257.contains m || decide (0 ≤ cF257 m)) = true := by
  decide +kernel
theorem cnC257_21 : (List.range' 525 25).all (fun m => spec257.contains m || decide (0 ≤ cF257 m)) = true := by
  decide +kernel
theorem cnC257_22 : (List.range' 550 25).all (fun m => spec257.contains m || decide (0 ≤ cF257 m)) = true := by
  decide +kernel
theorem cnC257_23 : (List.range' 575 25).all (fun m => spec257.contains m || decide (0 ≤ cF257 m)) = true := by
  decide +kernel
theorem cnC257_24 : (List.range' 600 25).all (fun m => spec257.contains m || decide (0 ≤ cF257 m)) = true := by
  decide +kernel
theorem cnC257_25 : (List.range' 625 25).all (fun m => spec257.contains m || decide (0 ≤ cF257 m)) = true := by
  decide +kernel
theorem cnC257_26 : (List.range' 650 25).all (fun m => spec257.contains m || decide (0 ≤ cF257 m)) = true := by
  decide +kernel
theorem cnC257_27 : (List.range' 675 25).all (fun m => spec257.contains m || decide (0 ≤ cF257 m)) = true := by
  decide +kernel
theorem cnC257_28 : (List.range' 700 25).all (fun m => spec257.contains m || decide (0 ≤ cF257 m)) = true := by
  decide +kernel
theorem cnC257_29 : (List.range' 725 25).all (fun m => spec257.contains m || decide (0 ≤ cF257 m)) = true := by
  decide +kernel
theorem cnC257_30 : (List.range' 750 25).all (fun m => spec257.contains m || decide (0 ≤ cF257 m)) = true := by
  decide +kernel
theorem cnC257_31 : (List.range' 775 25).all (fun m => spec257.contains m || decide (0 ≤ cF257 m)) = true := by
  decide +kernel
theorem cnC257_32 : (List.range' 800 25).all (fun m => spec257.contains m || decide (0 ≤ cF257 m)) = true := by
  decide +kernel
theorem cnC257_33 : (List.range' 825 25).all (fun m => spec257.contains m || decide (0 ≤ cF257 m)) = true := by
  decide +kernel
theorem cnC257_34 : (List.range' 850 25).all (fun m => spec257.contains m || decide (0 ≤ cF257 m)) = true := by
  decide +kernel
theorem cnC257_35 : (List.range' 875 25).all (fun m => spec257.contains m || decide (0 ≤ cF257 m)) = true := by
  decide +kernel
theorem cnC257_36 : (List.range' 900 25).all (fun m => spec257.contains m || decide (0 ≤ cF257 m)) = true := by
  decide +kernel
theorem cnC257_37 : (List.range' 925 25).all (fun m => spec257.contains m || decide (0 ≤ cF257 m)) = true := by
  decide +kernel
theorem cnC257_38 : (List.range' 950 25).all (fun m => spec257.contains m || decide (0 ≤ cF257 m)) = true := by
  decide +kernel
theorem cnC257_39 : (List.range' 975 25).all (fun m => spec257.contains m || decide (0 ≤ cF257 m)) = true := by
  decide +kernel
theorem cnC257_40 : (List.range' 1000 25).all (fun m => spec257.contains m || decide (0 ≤ cF257 m)) = true := by
  decide +kernel
theorem cnC257_41 : (List.range' 1025 25).all (fun m => spec257.contains m || decide (0 ≤ cF257 m)) = true := by
  decide +kernel
theorem cnC257_42 : (List.range' 1050 25).all (fun m => spec257.contains m || decide (0 ≤ cF257 m)) = true := by
  decide +kernel
theorem cnC257_43 : (List.range' 1075 25).all (fun m => spec257.contains m || decide (0 ≤ cF257 m)) = true := by
  decide +kernel
theorem cnC257_44 : (List.range' 1100 25).all (fun m => spec257.contains m || decide (0 ≤ cF257 m)) = true := by
  decide +kernel
theorem cnC257_45 : (List.range' 1125 25).all (fun m => spec257.contains m || decide (0 ≤ cF257 m)) = true := by
  decide +kernel
theorem cnC257_46 : (List.range' 1150 25).all (fun m => spec257.contains m || decide (0 ≤ cF257 m)) = true := by
  decide +kernel
theorem cnC257_47 : (List.range' 1175 25).all (fun m => spec257.contains m || decide (0 ≤ cF257 m)) = true := by
  decide +kernel
theorem cnC257_48 : (List.range' 1200 25).all (fun m => spec257.contains m || decide (0 ≤ cF257 m)) = true := by
  decide +kernel
theorem cnC257_49 : (List.range' 1225 25).all (fun m => spec257.contains m || decide (0 ≤ cF257 m)) = true := by
  decide +kernel
theorem cnC257_50 : (List.range' 1250 25).all (fun m => spec257.contains m || decide (0 ≤ cF257 m)) = true := by
  decide +kernel
theorem cnC257_51 : (List.range' 1275 25).all (fun m => spec257.contains m || decide (0 ≤ cF257 m)) = true := by
  decide +kernel
theorem cnC257_52 : (List.range' 1300 25).all (fun m => spec257.contains m || decide (0 ≤ cF257 m)) = true := by
  decide +kernel
theorem cnC257_53 : (List.range' 1325 25).all (fun m => spec257.contains m || decide (0 ≤ cF257 m)) = true := by
  decide +kernel
theorem cnC257_54 : (List.range' 1350 25).all (fun m => spec257.contains m || decide (0 ≤ cF257 m)) = true := by
  decide +kernel
theorem cnC257_55 : (List.range' 1375 25).all (fun m => spec257.contains m || decide (0 ≤ cF257 m)) = true := by
  decide +kernel
theorem cnC257_56 : (List.range' 1400 25).all (fun m => spec257.contains m || decide (0 ≤ cF257 m)) = true := by
  decide +kernel
theorem cnC257_57 : (List.range' 1425 25).all (fun m => spec257.contains m || decide (0 ≤ cF257 m)) = true := by
  decide +kernel
theorem cnC257_58 : (List.range' 1450 25).all (fun m => spec257.contains m || decide (0 ≤ cF257 m)) = true := by
  decide +kernel
theorem cnC257_59 : (List.range' 1475 25).all (fun m => spec257.contains m || decide (0 ≤ cF257 m)) = true := by
  decide +kernel
theorem cnC257_60 : (List.range' 1500 25).all (fun m => spec257.contains m || decide (0 ≤ cF257 m)) = true := by
  decide +kernel
theorem cnC257_61 : (List.range' 1525 25).all (fun m => spec257.contains m || decide (0 ≤ cF257 m)) = true := by
  decide +kernel
theorem cnC257_62 : (List.range' 1550 25).all (fun m => spec257.contains m || decide (0 ≤ cF257 m)) = true := by
  decide +kernel
theorem cnC257_63 : (List.range' 1575 25).all (fun m => spec257.contains m || decide (0 ≤ cF257 m)) = true := by
  decide +kernel
theorem cnC257_64 : (List.range' 1600 25).all (fun m => spec257.contains m || decide (0 ≤ cF257 m)) = true := by
  decide +kernel
theorem cnC257_65 : (List.range' 1625 25).all (fun m => spec257.contains m || decide (0 ≤ cF257 m)) = true := by
  decide +kernel
theorem cnC257_66 : (List.range' 1650 25).all (fun m => spec257.contains m || decide (0 ≤ cF257 m)) = true := by
  decide +kernel
theorem cnC257_67 : (List.range' 1675 25).all (fun m => spec257.contains m || decide (0 ≤ cF257 m)) = true := by
  decide +kernel
theorem cnC257_68 : (List.range' 1700 25).all (fun m => spec257.contains m || decide (0 ≤ cF257 m)) = true := by
  decide +kernel
theorem cnC257_69 : (List.range' 1725 25).all (fun m => spec257.contains m || decide (0 ≤ cF257 m)) = true := by
  decide +kernel
theorem cnC257_70 : (List.range' 1750 25).all (fun m => spec257.contains m || decide (0 ≤ cF257 m)) = true := by
  decide +kernel
theorem cnC257_71 : (List.range' 1775 25).all (fun m => spec257.contains m || decide (0 ≤ cF257 m)) = true := by
  decide +kernel
theorem cnC257_72 : (List.range' 1800 25).all (fun m => spec257.contains m || decide (0 ≤ cF257 m)) = true := by
  decide +kernel
theorem cnC257_73 : (List.range' 1825 25).all (fun m => spec257.contains m || decide (0 ≤ cF257 m)) = true := by
  decide +kernel
theorem cnC257_74 : (List.range' 1850 25).all (fun m => spec257.contains m || decide (0 ≤ cF257 m)) = true := by
  decide +kernel
theorem cnC257_75 : (List.range' 1875 25).all (fun m => spec257.contains m || decide (0 ≤ cF257 m)) = true := by
  decide +kernel
theorem cnC257_76 : (List.range' 1900 25).all (fun m => spec257.contains m || decide (0 ≤ cF257 m)) = true := by
  decide +kernel
theorem cnC257_77 : (List.range' 1925 25).all (fun m => spec257.contains m || decide (0 ≤ cF257 m)) = true := by
  decide +kernel
theorem cnC257_78 : (List.range' 1950 25).all (fun m => spec257.contains m || decide (0 ≤ cF257 m)) = true := by
  decide +kernel
theorem cnC257_79 : (List.range' 1975 25).all (fun m => spec257.contains m || decide (0 ≤ cF257 m)) = true := by
  decide +kernel
theorem cnC257_80 : (List.range' 2000 25).all (fun m => spec257.contains m || decide (0 ≤ cF257 m)) = true := by
  decide +kernel
theorem cnC257_81 : (List.range' 2025 25).all (fun m => spec257.contains m || decide (0 ≤ cF257 m)) = true := by
  decide +kernel
theorem cnC257_82 : (List.range' 2050 25).all (fun m => spec257.contains m || decide (0 ≤ cF257 m)) = true := by
  decide +kernel
theorem cnC257_83 : (List.range' 2075 25).all (fun m => spec257.contains m || decide (0 ≤ cF257 m)) = true := by
  decide +kernel
theorem cn2570 : ∀ m < 2100, m ∈ spec257 ∨ 0 ≤ cF257 m := by
  intro m hm
  have h1 : m / 25 * 25 ≤ m := by omega
  have h2 : m < m / 25 * 25 + 25 := by omega
  have hi : m / 25 < 84 := by omega
  generalize m / 25 = i at h1 h2 hi
  interval_cases i
  · exact of_chunk spec257 cF257 0 25 m cnC257_0 (by omega) (by omega)
  · exact of_chunk spec257 cF257 25 25 m cnC257_1 (by omega) (by omega)
  · exact of_chunk spec257 cF257 50 25 m cnC257_2 (by omega) (by omega)
  · exact of_chunk spec257 cF257 75 25 m cnC257_3 (by omega) (by omega)
  · exact of_chunk spec257 cF257 100 25 m cnC257_4 (by omega) (by omega)
  · exact of_chunk spec257 cF257 125 25 m cnC257_5 (by omega) (by omega)
  · exact of_chunk spec257 cF257 150 25 m cnC257_6 (by omega) (by omega)
  · exact of_chunk spec257 cF257 175 25 m cnC257_7 (by omega) (by omega)
  · exact of_chunk spec257 cF257 200 25 m cnC257_8 (by omega) (by omega)
  · exact of_chunk spec257 cF257 225 25 m cnC257_9 (by omega) (by omega)
  · exact of_chunk spec257 cF257 250 25 m cnC257_10 (by omega) (by omega)
  · exact of_chunk spec257 cF257 275 25 m cnC257_11 (by omega) (by omega)
  · exact of_chunk spec257 cF257 300 25 m cnC257_12 (by omega) (by omega)
  · exact of_chunk spec257 cF257 325 25 m cnC257_13 (by omega) (by omega)
  · exact of_chunk spec257 cF257 350 25 m cnC257_14 (by omega) (by omega)
  · exact of_chunk spec257 cF257 375 25 m cnC257_15 (by omega) (by omega)
  · exact of_chunk spec257 cF257 400 25 m cnC257_16 (by omega) (by omega)
  · exact of_chunk spec257 cF257 425 25 m cnC257_17 (by omega) (by omega)
  · exact of_chunk spec257 cF257 450 25 m cnC257_18 (by omega) (by omega)
  · exact of_chunk spec257 cF257 475 25 m cnC257_19 (by omega) (by omega)
  · exact of_chunk spec257 cF257 500 25 m cnC257_20 (by omega) (by omega)
  · exact of_chunk spec257 cF257 525 25 m cnC257_21 (by omega) (by omega)
  · exact of_chunk spec257 cF257 550 25 m cnC257_22 (by omega) (by omega)
  · exact of_chunk spec257 cF257 575 25 m cnC257_23 (by omega) (by omega)
  · exact of_chunk spec257 cF257 600 25 m cnC257_24 (by omega) (by omega)
  · exact of_chunk spec257 cF257 625 25 m cnC257_25 (by omega) (by omega)
  · exact of_chunk spec257 cF257 650 25 m cnC257_26 (by omega) (by omega)
  · exact of_chunk spec257 cF257 675 25 m cnC257_27 (by omega) (by omega)
  · exact of_chunk spec257 cF257 700 25 m cnC257_28 (by omega) (by omega)
  · exact of_chunk spec257 cF257 725 25 m cnC257_29 (by omega) (by omega)
  · exact of_chunk spec257 cF257 750 25 m cnC257_30 (by omega) (by omega)
  · exact of_chunk spec257 cF257 775 25 m cnC257_31 (by omega) (by omega)
  · exact of_chunk spec257 cF257 800 25 m cnC257_32 (by omega) (by omega)
  · exact of_chunk spec257 cF257 825 25 m cnC257_33 (by omega) (by omega)
  · exact of_chunk spec257 cF257 850 25 m cnC257_34 (by omega) (by omega)
  · exact of_chunk spec257 cF257 875 25 m cnC257_35 (by omega) (by omega)
  · exact of_chunk spec257 cF257 900 25 m cnC257_36 (by omega) (by omega)
  · exact of_chunk spec257 cF257 925 25 m cnC257_37 (by omega) (by omega)
  · exact of_chunk spec257 cF257 950 25 m cnC257_38 (by omega) (by omega)
  · exact of_chunk spec257 cF257 975 25 m cnC257_39 (by omega) (by omega)
  · exact of_chunk spec257 cF257 1000 25 m cnC257_40 (by omega) (by omega)
  · exact of_chunk spec257 cF257 1025 25 m cnC257_41 (by omega) (by omega)
  · exact of_chunk spec257 cF257 1050 25 m cnC257_42 (by omega) (by omega)
  · exact of_chunk spec257 cF257 1075 25 m cnC257_43 (by omega) (by omega)
  · exact of_chunk spec257 cF257 1100 25 m cnC257_44 (by omega) (by omega)
  · exact of_chunk spec257 cF257 1125 25 m cnC257_45 (by omega) (by omega)
  · exact of_chunk spec257 cF257 1150 25 m cnC257_46 (by omega) (by omega)
  · exact of_chunk spec257 cF257 1175 25 m cnC257_47 (by omega) (by omega)
  · exact of_chunk spec257 cF257 1200 25 m cnC257_48 (by omega) (by omega)
  · exact of_chunk spec257 cF257 1225 25 m cnC257_49 (by omega) (by omega)
  · exact of_chunk spec257 cF257 1250 25 m cnC257_50 (by omega) (by omega)
  · exact of_chunk spec257 cF257 1275 25 m cnC257_51 (by omega) (by omega)
  · exact of_chunk spec257 cF257 1300 25 m cnC257_52 (by omega) (by omega)
  · exact of_chunk spec257 cF257 1325 25 m cnC257_53 (by omega) (by omega)
  · exact of_chunk spec257 cF257 1350 25 m cnC257_54 (by omega) (by omega)
  · exact of_chunk spec257 cF257 1375 25 m cnC257_55 (by omega) (by omega)
  · exact of_chunk spec257 cF257 1400 25 m cnC257_56 (by omega) (by omega)
  · exact of_chunk spec257 cF257 1425 25 m cnC257_57 (by omega) (by omega)
  · exact of_chunk spec257 cF257 1450 25 m cnC257_58 (by omega) (by omega)
  · exact of_chunk spec257 cF257 1475 25 m cnC257_59 (by omega) (by omega)
  · exact of_chunk spec257 cF257 1500 25 m cnC257_60 (by omega) (by omega)
  · exact of_chunk spec257 cF257 1525 25 m cnC257_61 (by omega) (by omega)
  · exact of_chunk spec257 cF257 1550 25 m cnC257_62 (by omega) (by omega)
  · exact of_chunk spec257 cF257 1575 25 m cnC257_63 (by omega) (by omega)
  · exact of_chunk spec257 cF257 1600 25 m cnC257_64 (by omega) (by omega)
  · exact of_chunk spec257 cF257 1625 25 m cnC257_65 (by omega) (by omega)
  · exact of_chunk spec257 cF257 1650 25 m cnC257_66 (by omega) (by omega)
  · exact of_chunk spec257 cF257 1675 25 m cnC257_67 (by omega) (by omega)
  · exact of_chunk spec257 cF257 1700 25 m cnC257_68 (by omega) (by omega)
  · exact of_chunk spec257 cF257 1725 25 m cnC257_69 (by omega) (by omega)
  · exact of_chunk spec257 cF257 1750 25 m cnC257_70 (by omega) (by omega)
  · exact of_chunk spec257 cF257 1775 25 m cnC257_71 (by omega) (by omega)
  · exact of_chunk spec257 cF257 1800 25 m cnC257_72 (by omega) (by omega)
  · exact of_chunk spec257 cF257 1825 25 m cnC257_73 (by omega) (by omega)
  · exact of_chunk spec257 cF257 1850 25 m cnC257_74 (by omega) (by omega)
  · exact of_chunk spec257 cF257 1875 25 m cnC257_75 (by omega) (by omega)
  · exact of_chunk spec257 cF257 1900 25 m cnC257_76 (by omega) (by omega)
  · exact of_chunk spec257 cF257 1925 25 m cnC257_77 (by omega) (by omega)
  · exact of_chunk spec257 cF257 1950 25 m cnC257_78 (by omega) (by omega)
  · exact of_chunk spec257 cF257 1975 25 m cnC257_79 (by omega) (by omega)
  · exact of_chunk spec257 cF257 2000 25 m cnC257_80 (by omega) (by omega)
  · exact of_chunk spec257 cF257 2025 25 m cnC257_81 (by omega) (by omega)
  · exact of_chunk spec257 cF257 2050 25 m cnC257_82 (by omega) (by omega)
  · exact of_chunk spec257 cF257 2075 25 m cnC257_83 (by omega) (by omega)
theorem cn257 : ∀ m < 2100, m ≠ 9 → m ≠ 25 → m ≠ 29 → m ≠ 41 → m ≠ 45 → m ≠ 49 → m ≠ 53 → m ≠ 61 → m ≠ 73 → m ≠ 97 → m ≠ 109 → m ≠ 113 → m ≠ 117 → m ≠ 121 → m ≠ 125 → m ≠ 137 → m ≠ 145 → m ≠ 149 → m ≠ 153 → m ≠ 173 → m ≠ 193 → m ≠ 197 → m ≠ 205 → m ≠ 229 → m ≠ 233 → m ≠ 241 → m ≠ 245 → m ≠ 265 → m ≠ 281 → m ≠ 289 → m ≠ 293 → m ≠ 305 → m ≠ 313 → m ≠ 325 → m ≠ 333 → m ≠ 337 → m ≠ 349 → m ≠ 353 → m ≠ 361 → m ≠ 365 → m ≠ 377 → m ≠ 421 → m ≠ 425 → m ≠ 461 → m ≠ 485 → m ≠ 493 → m ≠ 529 → m ≠ 533 → m ≠ 545 → m ≠ 557 → m ≠ 565 → m ≠ 569 → m ≠ 577 → m ≠ 585 → m ≠ 593 → m ≠ 601 → m ≠ 605 → m ≠ 613 → m ≠ 625 → m ≠ 637 → m ≠ 641 → m ≠ 653 → m ≠ 673 → m ≠ 685 → m ≠ 689 → m ≠ 697 → m ≠ 701 → m ≠ 729 → m ≠ 733 → m ≠ 745 → m ≠ 765 → m ≠ 773 → m ≠ 793 → m ≠ 801 → m ≠ 809 → m ≠ 821 → m ≠ 833 → m ≠ 853 → m ≠ 857 → m ≠ 865 → m ≠ 881 → m ≠ 901 → m ≠ 909 → m ≠ 925 → m ≠ 929 → m ≠ 949 → m ≠ 953 → m ≠ 961 → m ≠ 965 → m ≠ 985 → m ≠ 1021 → m ≠ 1037 → m ≠ 1061 → m ≠ 1073 → m ≠ 1097 → m ≠ 1109 → m ≠ 1117 → m ≠ 1145 → m ≠ 1153 → m ≠ 1165 → m ≠ 1181 → m ≠ 1205 → m ≠ 1217 → m ≠ 1229 → m ≠ 1241 → m ≠ 1249 → m ≠ 1261 → m ≠ 1289 → m ≠ 1297 → m ≠ 1301 → m ≠ 1369 → m ≠ 1373 → m ≠ 1381 → m ≠ 1405 → m ≠ 1413 → m ≠ 1417 → m ≠ 1433 → m ≠ 1445 → m ≠ 1465 → m ≠ 1469 → m ≠ 1481 → m ≠ 1489 → m ≠ 1517 → m ≠ 1521 → m ≠ 1549 → m ≠ 1553 → m ≠ 1565 → m ≠ 1573 → m ≠ 1609 → m ≠ 1625 → m ≠ 1629 → m ≠ 1649 → m ≠ 1665 → m ≠ 1669 → m ≠ 1685 → m ≠ 1697 → m ≠ 1709 → m ≠ 1741 → m ≠ 1745 → m ≠ 1753 → m ≠ 1765 → m ≠ 1777 → m ≠ 1781 → m ≠ 1801 → m ≠ 1805 → m ≠ 1813 → m ≠ 1849 → m ≠ 1853 → m ≠ 1873 → m ≠ 1885 → m ≠ 1889 → m ≠ 1901 → m ≠ 1913 → m ≠ 1921 → m ≠ 1933 → m ≠ 1937 → m ≠ 1949 → m ≠ 1961 → m ≠ 1973 → m ≠ 1989 → m ≠ 1997 → m ≠ 2017 → m ≠ 2025 → m ≠ 2057 → m ≠ 2069 → m ≠ 2089 → 0 ≤ cF257 m := by
  intro m hm h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35 h36 h37 h38 h39 h40 h41 h42 h43 h44 h45 h46 h47 h48 h49 h50 h51 h52 h53 h54 h55 h56 h57 h58 h59 h60 h61 h62 h63 h64 h65 h66 h67 h68 h69 h70 h71 h72 h73 h74 h75 h76 h77 h78 h79 h80 h81 h82 h83 h84 h85 h86 h87 h88 h89 h90 h91 h92 h93 h94 h95 h96 h97 h98 h99 h100 h101 h102 h103 h104 h105 h106 h107 h108 h109 h110 h111 h112 h113 h114 h115 h116 h117 h118 h119 h120 h121 h122 h123 h124 h125 h126 h127 h128 h129 h130 h131 h132 h133 h134 h135 h136 h137 h138 h139 h140 h141 h142 h143 h144 h145 h146 h147 h148 h149 h150 h151 h152 h153 h154 h155 h156 h157 h158 h159 h160 h161 h162 h163 h164 h165
  rcases cn2570 m hm with h | h
  · simp only [spec257, List.mem_cons, List.not_mem_nil, or_false] at h
    omega
  · exact h
def Lq257 (k : ℕ) : ℚ := if k = 0 then (4960 : ℚ) else if k = 8 then (-67455909 / 62500 : ℚ) else if k = 24 then (-32781179 / 500000 : ℚ) else if k = 28 then (-50043351 / 100000 : ℚ) else if k = 40 then (-13736061 / 50000 : ℚ) else if k = 44 then (-34485783 / 250000 : ℚ) else if k = 48 then (-26659549 / 200000 : ℚ) else if k = 52 then (-4492789 / 20000 : ℚ) else if k = 60 then (-5935103 / 50000 : ℚ) else if k = 72 then (-4889559 / 100000 : ℚ) else if k = 96 then (-8215587 / 100000 : ℚ) else if k = 108 then (-5121129 / 250000 : ℚ) else if k = 112 then (-5416901 / 125000 : ℚ) else if k = 116 then (-6337017 / 125000 : ℚ) else if k = 120 then (-14141567 / 500000 : ℚ) else if k = 124 then (-282549 / 10000 : ℚ) else if k = 136 then (-1263999 / 31250 : ℚ) else if k = 144 then (-315637 / 10000 : ℚ) else if k = 148 then (-10268517 / 500000 : ℚ) else if k = 152 then (-819753 / 100000 : ℚ) else if k = 172 then (-12782471 / 500000 : ℚ) else if k = 192 then (-256977 / 25000 : ℚ) else if k = 196 then (-139027 / 100000 : ℚ) else if k = 204 then (-156289 / 12500 : ℚ) else if k = 228 then (-1396461 / 100000 : ℚ) else if k = 232 then (-1444651 / 125000 : ℚ) else if k = 240 then (-1218861 / 100000 : ℚ) else if k = 244 then (-1361003 / 250000 : ℚ) else if k = 264 then (-2208451 / 250000 : ℚ) else if k = 280 then (-133043 / 50000 : ℚ) else if k = 288 then (-15639 / 5000 : ℚ) else if k = 292 then (-3893119 / 500000 : ℚ) else if k = 304 then (-198197 / 50000 : ℚ) else if k = 312 then (-2346721 / 500000 : ℚ) else if k = 324 then (-472653 / 500000 : ℚ) else if k = 332 then (-432777 / 500000 : ℚ) else if k = 336 then (-1243269 / 500000 : ℚ) else if k = 348 then (-121643 / 100000 : ℚ) else if k = 352 then (-19839 / 5000 : ℚ) else if k = 360 then (-510853 / 250000 : ℚ) else if k = 364 then (-309933 / 250000 : ℚ) else if k = 376 then (-275391 / 50000 : ℚ) else if k = 420 then (-91857 / 50000 : ℚ) else if k = 424 then (-11829 / 100000 : ℚ) else if k = 460 then (-83277 / 50000 : ℚ) else if k = 484 then (-20439 / 15625 : ℚ) else if k = 492 then (-17101 / 25000 : ℚ) else if k = 528 then (-121187 / 200000 : ℚ) else if k = 532 then (-76857 / 50000 : ℚ) else if k = 544 then (-70767 / 250000 : ℚ) else if k = 556 then (-206701 / 250000 : ℚ) else if k = 564 then (-36113 / 62500 : ℚ) else if k = 568 then (-261339 / 500000 : ℚ) else if k = 576 then (-1193 / 31250 : ℚ) else if k = 584 then (-163233 / 250000 : ℚ) else if k = 592 then (-79327 / 100000 : ℚ) else if k = 600 then (-16407 / 100000 : ℚ) else if k = 604 then (-22011 / 62500 : ℚ) else if k = 612 then (-129591 / 250000 : ℚ) else if k = 624 then (-269553 / 1000000 : ℚ) else if k = 636 then (-277599 / 500000 : ℚ) else if k = 640 then (-2583 / 4000 : ℚ) else if k = 652 then (-31343 / 100000 : ℚ) else if k = 672 then (-123947 / 250000 : ℚ) else if k = 684 then (-111023 / 250000 : ℚ) else if k = 688 then (-207417 / 250000 : ℚ) else if k = 696 then (-9463 / 50000 : ℚ) else if k = 700 then (-579 / 6250 : ℚ) else if k = 728 then (-21627 / 100000 : ℚ) else if k = 732 then (-211923 / 500000 : ℚ) else if k = 744 then (-51737 / 250000 : ℚ) else if k = 764 then (-20097 / 250000 : ℚ) else if k = 772 then (-54791 / 250000 : ℚ) else if k = 792 then (-2199 / 6250 : ℚ) else if k = 800 then (-339 / 2000 : ℚ) else if k = 808 then (-2723 / 50000 : ℚ) else if k = 820 then (-5157 / 20000 : ℚ) else if k = 832 then (-34209 / 500000 : ℚ) else if k = 852 then (-102971 / 500000 : ℚ) else if k = 856 then (-319 / 1250 : ℚ) else if k = 864 then (-13819 / 62500 : ℚ) else if k = 880 then (-3973 / 20000 : ℚ) else if k = 900 then (-25599 / 250000 : ℚ) else if k = 908 then (-531 / 25000 : ℚ) else if k = 924 then (-83 / 12500 : ℚ) else if k = 928 then (-75141 / 500000 : ℚ) else if k = 948 then (-27189 / 250000 : ℚ) else if k = 952 then (-19331 / 250000 : ℚ) else if k = 960 then (-22351 / 250000 : ℚ) else if k = 964 then (-19887 / 250000 : ℚ) else if k = 984 then (-1317 / 125000 : ℚ) else if k = 1020 then (-25399 / 500000 : ℚ) else if k = 1036 then (-2181 / 50000 : ℚ) else if k = 1060 then (-31093 / 250000 : ℚ) else if k = 1072 then (-77 / 2000 : ℚ) else if k = 1096 then (-3219 / 31250 : ℚ) else if k = 1108 then (-853 / 10000 : ℚ) else if k = 1116 then (-17451 / 250000 : ℚ) else if k = 1144 then (-4557 / 50000 : ℚ) else if k = 1152 then (-48873 / 500000 : ℚ) else if k = 1164 then (-9269 / 125000 : ℚ) else if k = 1180 then (-1357 / 100000 : ℚ) else if k = 1204 then (-3783 / 50000 : ℚ) else if k = 1216 then (-37727 / 500000 : ℚ) else if k = 1228 then (-4109 / 50000 : ℚ) else if k = 1240 then (-1701 / 125000 : ℚ) else if k = 1248 then (-831 / 25000 : ℚ) else if k = 1260 then (-2889 / 25000 : ℚ) else if k = 1288 then (-1729 / 25000 : ℚ) else if k = 1296 then (-483 / 250000 : ℚ) else if k = 1300 then (-239 / 5000 : ℚ) else if k = 1368 then (-26103 / 1000000 : ℚ) else if k = 1372 then (-28897 / 500000 : ℚ) else if k = 1380 then (-57 / 2500 : ℚ) else if k = 1404 then (-701 / 50000 : ℚ) else if k = 1412 then (-22539 / 500000 : ℚ) else if k = 1416 then (-3033 / 125000 : ℚ) else if k = 1432 then (-23643 / 500000 : ℚ) else if k = 1444 then (-1599 / 100000 : ℚ) else if k = 1464 then (-612 / 15625 : ℚ) else if k = 1468 then (-11949 / 250000 : ℚ) else if k = 1480 then (-959 / 25000 : ℚ) else if k = 1488 then (-8811 / 250000 : ℚ) else if k = 1516 then (-489 / 50000 : ℚ) else if k = 1520 then (-33327 / 1000000 : ℚ) else if k = 1548 then (-3101 / 100000 : ℚ) else if k = 1552 then (-5037 / 250000 : ℚ) else if k = 1564 then (-2743 / 125000 : ℚ) else if k = 1572 then (-3399 / 125000 : ℚ) else if k = 1608 then (-1113 / 500000 : ℚ) else if k = 1624 then (-1593 / 62500 : ℚ) else if k = 1628 then (-189 / 10000 : ℚ) else if k = 1648 then (-297 / 25000 : ℚ) else if k = 1664 then (-189 / 50000 : ℚ) else if k = 1668 then (-117 / 12500 : ℚ) else if k = 1684 then (-1341 / 125000 : ℚ) else if k = 1696 then (-369 / 15625 : ℚ) else if k = 1708 then (-1953 / 100000 : ℚ) else if k = 1740 then (-1479 / 100000 : ℚ) else if k = 1744 then (-253 / 50000 : ℚ) else if k = 1752 then (-6669 / 500000 : ℚ) else if k = 1764 then (-4063 / 250000 : ℚ) else if k = 1776 then (-1131 / 62500 : ℚ) else if k = 1780 then (-7557 / 250000 : ℚ) else if k = 1800 then (-763 / 50000 : ℚ) else if k = 1804 then (-817 / 100000 : ℚ) else if k = 1812 then (-1477 / 500000 : ℚ) else if k = 1848 then (-129 / 15625 : ℚ) else if k = 1852 then (-57 / 25000 : ℚ) else if k = 1872 then (-5973 / 500000 : ℚ) else if k = 1884 then (-21 / 1000 : ℚ) else if k = 1888 then (-1479 / 250000 : ℚ) else if k = 1900 then (-147 / 12500 : ℚ) else if k = 1912 then (-7009 / 500000 : ℚ) else if k = 1920 then (-14 / 3125 : ℚ) else if k = 1932 then (-507 / 125000 : ℚ) else if k = 1936 then (-1617 / 125000 : ℚ) else if k = 1948 then (-129 / 10000 : ℚ) else if k = 1960 then (-203 / 50000 : ℚ) else if k = 1972 then (-3243 / 500000 : ℚ) else if k = 1988 then (-153 / 31250 : ℚ) else if k = 1996 then (-3857 / 500000 : ℚ) else if k = 2016 then (-1143 / 500000 : ℚ) else if k = 2024 then (-9 / 8000 : ℚ) else if k = 2056 then (-319 / 125000 : ℚ) else if k = 2068 then (-113 / 20000 : ℚ) else if k = 2088 then (-243 / 25000 : ℚ) else 0
theorem Lsum257 : ∑ k ∈ Finset.range 2099, Lq257 k = (929079827 / 500000 : ℚ) := by
  decide +kernel
set_option maxHeartbeats 0 in
theorem head257 (c : ℝ) (hc1 : (1080467 / 250000000 : ℝ) ≤ c) (hc2 : c ≤ (4321873 / 1000000000 : ℝ)) :
    (900 : ℝ) ≤ ∑ k ∈ Finset.range 2099, (((EnT41.EnQ 257).LFunction (k + 1) : ℤ) : ℝ) *
      ∫ t in Ioi (1 : ℝ), Real.log t ^ 2 * Real.exp (-(c * (k + 1) * t)) := by
  have hc : 0 < c := by linarith
  set w : ℕ → ℝ := fun k => ∫ t in Ioi (1 : ℝ), Real.log t ^ 2 * Real.exp (-(c * (k + 1) * t)) with hwdef
  set a : ℕ → ℝ := fun k => (((EnT41.EnQ 257).LFunction (k + 1) : ℤ) : ℝ) with hadef
  have hw0 : ∀ k, 0 ≤ w k := fun k =>
    setIntegral_nonneg measurableSet_Ioi fun t _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have ha : ∀ k, a k = (cF257 (k + 1) : ℝ) := fun k => by
    simp only [hadef]; rw [aval257 (k + 1) (Nat.succ_ne_zero k)]
  obtain ⟨v1, v9, v25, v29, v41, v45, v49, v53, v61, v73, v97, v109, v113, v117, v121, v125, v137, v145, v149, v153, v173, v193, v197, v205, v229, v233, v241, v245, v265, v281, v289, v293, v305, v313, v325, v333, v337, v349, v353, v361, v365, v377, v421, v425, v461, v485, v493, v529, v533, v545, v557, v565, v569, v577, v585, v593, v601, v605, v613, v625, v637, v641, v653, v673, v685, v689, v697, v701, v729, v733, v745, v765, v773, v793, v801, v809, v821, v833, v853, v857, v865, v881, v901, v909, v925, v929, v949, v953, v961, v965, v985, v1021, v1037, v1061, v1073, v1097, v1109, v1117, v1145, v1153, v1165, v1181, v1205, v1217, v1229, v1241, v1249, v1261, v1289, v1297, v1301, v1369, v1373, v1381, v1405, v1413, v1417, v1433, v1445, v1465, v1469, v1481, v1489, v1517, v1521, v1549, v1553, v1565, v1573, v1609, v1625, v1629, v1649, v1665, v1669, v1685, v1697, v1709, v1741, v1745, v1753, v1765, v1777, v1781, v1801, v1805, v1813, v1849, v1853, v1873, v1885, v1889, v1901, v1913, v1921, v1933, v1937, v1949, v1961, v1973, v1989, v1997, v2017, v2025, v2057, v2069, v2089⟩ := cv257
  have Wb : ∀ k j : ℕ, w k ≤ (1 / (1 + ((k : ℝ) + 1) * (1080467 / 250000000 : ℝ) + (((k : ℝ) + 1) * (1080467 / 250000000 : ℝ)) ^ 2 / 2)) *
      ((((j : ℝ) * (6931471808 / 10 ^ 10) - 1 + 1 / 2 ^ j)) ^ 2 / (((k : ℝ) + 1) * (1080467 / 250000000 : ℝ)) +
        3 * ((j : ℝ) * (6931471808 / 10 ^ 10) - 1 + 1 / 2 ^ j) / (2 ^ j * (((k : ℝ) + 1) * (1080467 / 250000000 : ℝ)) ^ 2) +
        4 / ((2 ^ j) ^ 2 * (((k : ℝ) + 1) * (1080467 / 250000000 : ℝ)) ^ 3)) := by
    intro k j
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    exact w2_U (c * (k + 1)) (((k : ℝ) + 1) * (1080467 / 250000000 : ℝ)) j (by positivity) (by nlinarith)
  have Lw : ∀ k J : ℕ, ((k : ℝ) + 1) * (4321873 / 1000000000 : ℝ) * 2 ^ J ≤ 8 →
      (∑ j ∈ Finset.range J, (6931471803 / 10 ^ 10 : ℝ) ^ 2 * (2 * (j : ℝ) + 1) *
        (1 - ((k : ℝ) + 1) * (4321873 / 1000000000 : ℝ) * 2 ^ (j + 1) / 8) ^ 8) / (((k : ℝ) + 1) * (4321873 / 1000000000 : ℝ)) ≤ w k := by
    intro k J hJ
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    exact w2_L (c * (k + 1)) (((k : ℝ) + 1) * (4321873 / 1000000000 : ℝ)) J (by positivity) (by nlinarith) hJ
  have W0 : (4960 : ℝ) ≤ w 0 :=
    le_trans (by norm_num [Finset.sum_range_succ]) (Lw 0 10 (by norm_num))
  have W8 : w 8 ≤ (22485303 / 62500 : ℝ) := le_trans (Wb 8 6) (by norm_num)
  have W24 : w 24 ≤ (32781179 / 500000 : ℝ) := le_trans (Wb 24 4) (by norm_num)
  have W28 : w 28 ≤ (50043351 / 1000000 : ℝ) := le_trans (Wb 28 4) (by norm_num)
  have W40 : w 40 ≤ (13736061 / 500000 : ℝ) := le_trans (Wb 40 4) (by norm_num)
  have W44 : w 44 ≤ (11495261 / 500000 : ℝ) := le_trans (Wb 44 3) (by norm_num)
  have W48 : w 48 ≤ (3808507 / 200000 : ℝ) := le_trans (Wb 48 3) (by norm_num)
  have W52 : w 52 ≤ (641827 / 40000 : ℝ) := le_trans (Wb 52 3) (by norm_num)
  have W60 : w 60 ≤ (5935103 / 500000 : ℝ) := le_trans (Wb 60 3) (by norm_num)
  have W72 : w 72 ≤ (1629853 / 200000 : ℝ) := le_trans (Wb 72 3) (by norm_num)
  have W96 : w 96 ≤ (912843 / 200000 : ℝ) := le_trans (Wb 96 3) (by norm_num)
  have W108 : w 108 ≤ (1707043 / 500000 : ℝ) := le_trans (Wb 108 2) (by norm_num)
  have W112 : w 112 ≤ (773843 / 250000 : ℝ) := le_trans (Wb 112 2) (by norm_num)
  have W116 : w 116 ≤ (704113 / 250000 : ℝ) := le_trans (Wb 116 2) (by norm_num)
  have W120 : w 120 ≤ (1285597 / 500000 : ℝ) := le_trans (Wb 120 2) (by norm_num)
  have W124 : w 124 ≤ (94183 / 40000 : ℝ) := le_trans (Wb 124 2) (by norm_num)
  have W136 : w 136 ≤ (114909 / 62500 : ℝ) := le_trans (Wb 136 2) (by norm_num)
  have W144 : w 144 ≤ (315637 / 200000 : ℝ) := le_trans (Wb 144 2) (by norm_num)
  have W148 : w 148 ≤ (1466931 / 1000000 : ℝ) := le_trans (Wb 148 2) (by norm_num)
  have W152 : w 152 ≤ (273251 / 200000 : ℝ) := le_trans (Wb 152 2) (by norm_num)
  have W172 : w 172 ≤ (983267 / 1000000 : ℝ) := le_trans (Wb 172 2) (by norm_num)
  have W192 : w 192 ≤ (36711 / 50000 : ℝ) := le_trans (Wb 192 2) (by norm_num)
  have W196 : w 196 ≤ (139027 / 200000 : ℝ) := le_trans (Wb 196 2) (by norm_num)
  have W204 : w 204 ≤ (156289 / 250000 : ℝ) := le_trans (Wb 204 2) (by norm_num)
  have W228 : w 228 ≤ (465487 / 1000000 : ℝ) := le_trans (Wb 228 2) (by norm_num)
  have W232 : w 232 ≤ (111127 / 250000 : ℝ) := le_trans (Wb 232 2) (by norm_num)
  have W240 : w 240 ≤ (406287 / 1000000 : ℝ) := le_trans (Wb 240 2) (by norm_num)
  have W244 : w 244 ≤ (194429 / 500000 : ℝ) := le_trans (Wb 244 2) (by norm_num)
  have W264 : w 264 ≤ (315493 / 1000000 : ℝ) := le_trans (Wb 264 2) (by norm_num)
  have W280 : w 280 ≤ (133043 / 500000 : ℝ) := le_trans (Wb 280 1) (by norm_num)
  have W288 : w 288 ≤ (1203 / 5000 : ℝ) := le_trans (Wb 288 1) (by norm_num)
  have W292 : w 292 ≤ (229007 / 1000000 : ℝ) := le_trans (Wb 292 1) (by norm_num)
  have W304 : w 304 ≤ (198197 / 1000000 : ℝ) := le_trans (Wb 304 1) (by norm_num)
  have W312 : w 312 ≤ (180517 / 1000000 : ℝ) := le_trans (Wb 312 1) (by norm_num)
  have W324 : w 324 ≤ (157551 / 1000000 : ℝ) := le_trans (Wb 324 1) (by norm_num)
  have W332 : w 332 ≤ (144259 / 1000000 : ℝ) := le_trans (Wb 332 1) (by norm_num)
  have W336 : w 336 ≤ (138141 / 1000000 : ℝ) := le_trans (Wb 336 1) (by norm_num)
  have W348 : w 348 ≤ (121643 / 1000000 : ℝ) := le_trans (Wb 348 1) (by norm_num)
  have W352 : w 352 ≤ (1167 / 10000 : ℝ) := le_trans (Wb 352 1) (by norm_num)
  have W360 : w 360 ≤ (26887 / 250000 : ℝ) := le_trans (Wb 360 1) (by norm_num)
  have W364 : w 364 ≤ (103311 / 1000000 : ℝ) := le_trans (Wb 364 1) (by norm_num)
  have W376 : w 376 ≤ (91797 / 1000000 : ℝ) := le_trans (Wb 376 1) (by norm_num)
  have W420 : w 420 ≤ (30619 / 500000 : ℝ) := le_trans (Wb 420 1) (by norm_num)
  have W424 : w 424 ≤ (11829 / 200000 : ℝ) := le_trans (Wb 424 1) (by norm_num)
  have W460 : w 460 ≤ (4383 / 100000 : ℝ) := le_trans (Wb 460 1) (by norm_num)
  have W484 : w 484 ≤ (2271 / 62500 : ℝ) := le_trans (Wb 484 1) (by norm_num)
  have W492 : w 492 ≤ (17101 / 500000 : ℝ) := le_trans (Wb 492 1) (by norm_num)
  have W528 : w 528 ≤ (5269 / 200000 : ℝ) := le_trans (Wb 528 1) (by norm_num)
  have W532 : w 532 ≤ (25619 / 1000000 : ℝ) := le_trans (Wb 532 1) (by norm_num)
  have W544 : w 544 ≤ (23589 / 1000000 : ℝ) := le_trans (Wb 544 1) (by norm_num)
  have W556 : w 556 ≤ (10879 / 500000 : ℝ) := le_trans (Wb 556 1) (by norm_num)
  have W564 : w 564 ≤ (5159 / 250000 : ℝ) := le_trans (Wb 564 1) (by norm_num)
  have W568 : w 568 ≤ (20103 / 1000000 : ℝ) := le_trans (Wb 568 1) (by norm_num)
  have W576 : w 576 ≤ (1193 / 62500 : ℝ) := le_trans (Wb 576 1) (by norm_num)
  have W584 : w 584 ≤ (18137 / 1000000 : ℝ) := le_trans (Wb 584 1) (by norm_num)
  have W592 : w 592 ≤ (3449 / 200000 : ℝ) := le_trans (Wb 592 1) (by norm_num)
  have W600 : w 600 ≤ (16407 / 1000000 : ℝ) := le_trans (Wb 600 1) (by norm_num)
  have W604 : w 604 ≤ (2001 / 125000 : ℝ) := le_trans (Wb 604 1) (by norm_num)
  have W612 : w 612 ≤ (7623 / 500000 : ℝ) := le_trans (Wb 612 1) (by norm_num)
  have W624 : w 624 ≤ (14187 / 1000000 : ℝ) := le_trans (Wb 624 1) (by norm_num)
  have W636 : w 636 ≤ (13219 / 1000000 : ℝ) := le_trans (Wb 636 1) (by norm_num)
  have W640 : w 640 ≤ (2583 / 200000 : ℝ) := le_trans (Wb 640 1) (by norm_num)
  have W652 : w 652 ≤ (2411 / 200000 : ℝ) := le_trans (Wb 652 1) (by norm_num)
  have W672 : w 672 ≤ (5389 / 500000 : ℝ) := le_trans (Wb 672 1) (by norm_num)
  have W684 : w 684 ≤ (10093 / 1000000 : ℝ) := le_trans (Wb 684 1) (by norm_num)
  have W688 : w 688 ≤ (9877 / 1000000 : ℝ) := le_trans (Wb 688 1) (by norm_num)
  have W696 : w 696 ≤ (9463 / 1000000 : ℝ) := le_trans (Wb 696 1) (by norm_num)
  have W700 : w 700 ≤ (579 / 62500 : ℝ) := le_trans (Wb 700 1) (by norm_num)
  have W728 : w 728 ≤ (801 / 100000 : ℝ) := le_trans (Wb 728 1) (by norm_num)
  have W732 : w 732 ≤ (7849 / 1000000 : ℝ) := le_trans (Wb 732 1) (by norm_num)
  have W744 : w 744 ≤ (7391 / 1000000 : ℝ) := le_trans (Wb 744 1) (by norm_num)
  have W764 : w 764 ≤ (6699 / 1000000 : ℝ) := le_trans (Wb 764 1) (by norm_num)
  have W772 : w 772 ≤ (3223 / 500000 : ℝ) := le_trans (Wb 772 1) (by norm_num)
  have W792 : w 792 ≤ (733 / 125000 : ℝ) := le_trans (Wb 792 1) (by norm_num)
  have W800 : w 800 ≤ (113 / 20000 : ℝ) := le_trans (Wb 800 1) (by norm_num)
  have W808 : w 808 ≤ (2723 / 500000 : ℝ) := le_trans (Wb 808 1) (by norm_num)
  have W820 : w 820 ≤ (5157 / 1000000 : ℝ) := le_trans (Wb 820 1) (by norm_num)
  have W832 : w 832 ≤ (4887 / 1000000 : ℝ) := le_trans (Wb 832 1) (by norm_num)
  have W852 : w 852 ≤ (4477 / 1000000 : ℝ) := le_trans (Wb 852 1) (by norm_num)
  have W856 : w 856 ≤ (11 / 2500 : ℝ) := le_trans (Wb 856 1) (by norm_num)
  have W864 : w 864 ≤ (1063 / 250000 : ℝ) := le_trans (Wb 864 1) (by norm_num)
  have W880 : w 880 ≤ (3973 / 1000000 : ℝ) := le_trans (Wb 880 1) (by norm_num)
  have W900 : w 900 ≤ (3657 / 1000000 : ℝ) := le_trans (Wb 900 1) (by norm_num)
  have W908 : w 908 ≤ (177 / 50000 : ℝ) := le_trans (Wb 908 1) (by norm_num)
  have W924 : w 924 ≤ (83 / 25000 : ℝ) := le_trans (Wb 924 1) (by norm_num)
  have W928 : w 928 ≤ (3267 / 1000000 : ℝ) := le_trans (Wb 928 1) (by norm_num)
  have W948 : w 948 ≤ (3021 / 1000000 : ℝ) := le_trans (Wb 948 1) (by norm_num)
  have W952 : w 952 ≤ (1487 / 500000 : ℝ) := le_trans (Wb 952 1) (by norm_num)
  have W960 : w 960 ≤ (721 / 250000 : ℝ) := le_trans (Wb 960 1) (by norm_num)
  have W964 : w 964 ≤ (2841 / 1000000 : ℝ) := le_trans (Wb 964 1) (by norm_num)
  have W984 : w 984 ≤ (1317 / 500000 : ℝ) := le_trans (Wb 984 1) (by norm_num)
  have W1020 : w 1020 ≤ (2309 / 1000000 : ℝ) := le_trans (Wb 1020 1) (by norm_num)
  have W1036 : w 1036 ≤ (2181 / 1000000 : ℝ) := le_trans (Wb 1036 1) (by norm_num)
  have W1060 : w 1060 ≤ (1003 / 500000 : ℝ) := le_trans (Wb 1060 1) (by norm_num)
  have W1072 : w 1072 ≤ (77 / 40000 : ℝ) := le_trans (Wb 1072 1) (by norm_num)
  have W1096 : w 1096 ≤ (111 / 62500 : ℝ) := le_trans (Wb 1096 1) (by norm_num)
  have W1108 : w 1108 ≤ (853 / 500000 : ℝ) := le_trans (Wb 1108 1) (by norm_num)
  have W1116 : w 1116 ≤ (831 / 500000 : ℝ) := le_trans (Wb 1116 1) (by norm_num)
  have W1144 : w 1144 ≤ (1519 / 1000000 : ℝ) := le_trans (Wb 1144 1) (by norm_num)
  have W1152 : w 1152 ≤ (1481 / 1000000 : ℝ) := le_trans (Wb 1152 1) (by norm_num)
  have W1164 : w 1164 ≤ (713 / 500000 : ℝ) := le_trans (Wb 1164 1) (by norm_num)
  have W1180 : w 1180 ≤ (1357 / 1000000 : ℝ) := le_trans (Wb 1180 1) (by norm_num)
  have W1204 : w 1204 ≤ (1261 / 1000000 : ℝ) := le_trans (Wb 1204 1) (by norm_num)
  have W1216 : w 1216 ≤ (1217 / 1000000 : ℝ) := le_trans (Wb 1216 1) (by norm_num)
  have W1228 : w 1228 ≤ (587 / 500000 : ℝ) := le_trans (Wb 1228 1) (by norm_num)
  have W1240 : w 1240 ≤ (567 / 500000 : ℝ) := le_trans (Wb 1240 1) (by norm_num)
  have W1248 : w 1248 ≤ (277 / 250000 : ℝ) := le_trans (Wb 1248 1) (by norm_num)
  have W1260 : w 1260 ≤ (107 / 100000 : ℝ) := le_trans (Wb 1260 1) (by norm_num)
  have W1288 : w 1288 ≤ (247 / 250000 : ℝ) := le_trans (Wb 1288 1) (by norm_num)
  have W1296 : w 1296 ≤ (483 / 500000 : ℝ) := le_trans (Wb 1296 1) (by norm_num)
  have W1300 : w 1300 ≤ (239 / 250000 : ℝ) := le_trans (Wb 1300 1) (by norm_num)
  have W1368 : w 1368 ≤ (791 / 1000000 : ℝ) := le_trans (Wb 1368 0) (by norm_num)
  have W1372 : w 1372 ≤ (781 / 1000000 : ℝ) := le_trans (Wb 1372 0) (by norm_num)
  have W1380 : w 1380 ≤ (19 / 25000 : ℝ) := le_trans (Wb 1380 0) (by norm_num)
  have W1404 : w 1404 ≤ (701 / 1000000 : ℝ) := le_trans (Wb 1404 0) (by norm_num)
  have W1412 : w 1412 ≤ (683 / 1000000 : ℝ) := le_trans (Wb 1412 0) (by norm_num)
  have W1416 : w 1416 ≤ (337 / 500000 : ℝ) := le_trans (Wb 1416 0) (by norm_num)
  have W1432 : w 1432 ≤ (639 / 1000000 : ℝ) := le_trans (Wb 1432 0) (by norm_num)
  have W1444 : w 1444 ≤ (123 / 200000 : ℝ) := le_trans (Wb 1444 0) (by norm_num)
  have W1464 : w 1464 ≤ (9 / 15625 : ℝ) := le_trans (Wb 1464 0) (by norm_num)
  have W1468 : w 1468 ≤ (569 / 1000000 : ℝ) := le_trans (Wb 1468 0) (by norm_num)
  have W1480 : w 1480 ≤ (137 / 250000 : ℝ) := le_trans (Wb 1480 0) (by norm_num)
  have W1488 : w 1488 ≤ (267 / 500000 : ℝ) := le_trans (Wb 1488 0) (by norm_num)
  have W1516 : w 1516 ≤ (489 / 1000000 : ℝ) := le_trans (Wb 1516 0) (by norm_num)
  have W1520 : w 1520 ≤ (483 / 1000000 : ℝ) := le_trans (Wb 1520 0) (by norm_num)
  have W1548 : w 1548 ≤ (443 / 1000000 : ℝ) := le_trans (Wb 1548 0) (by norm_num)
  have W1552 : w 1552 ≤ (219 / 500000 : ℝ) := le_trans (Wb 1552 0) (by norm_num)
  have W1564 : w 1564 ≤ (211 / 500000 : ℝ) := le_trans (Wb 1564 0) (by norm_num)
  have W1572 : w 1572 ≤ (103 / 250000 : ℝ) := le_trans (Wb 1572 0) (by norm_num)
  have W1608 : w 1608 ≤ (371 / 1000000 : ℝ) := le_trans (Wb 1608 0) (by norm_num)
  have W1624 : w 1624 ≤ (177 / 500000 : ℝ) := le_trans (Wb 1624 0) (by norm_num)
  have W1628 : w 1628 ≤ (7 / 20000 : ℝ) := le_trans (Wb 1628 0) (by norm_num)
  have W1648 : w 1648 ≤ (33 / 100000 : ℝ) := le_trans (Wb 1648 0) (by norm_num)
  have W1664 : w 1664 ≤ (63 / 200000 : ℝ) := le_trans (Wb 1664 0) (by norm_num)
  have W1668 : w 1668 ≤ (39 / 125000 : ℝ) := le_trans (Wb 1668 0) (by norm_num)
  have W1684 : w 1684 ≤ (149 / 500000 : ℝ) := le_trans (Wb 1684 0) (by norm_num)
  have W1696 : w 1696 ≤ (9 / 31250 : ℝ) := le_trans (Wb 1696 0) (by norm_num)
  have W1708 : w 1708 ≤ (279 / 1000000 : ℝ) := le_trans (Wb 1708 0) (by norm_num)
  have W1740 : w 1740 ≤ (51 / 200000 : ℝ) := le_trans (Wb 1740 0) (by norm_num)
  have W1744 : w 1744 ≤ (253 / 1000000 : ℝ) := le_trans (Wb 1744 0) (by norm_num)
  have W1752 : w 1752 ≤ (247 / 1000000 : ℝ) := le_trans (Wb 1752 0) (by norm_num)
  have W1764 : w 1764 ≤ (239 / 1000000 : ℝ) := le_trans (Wb 1764 0) (by norm_num)
  have W1776 : w 1776 ≤ (29 / 125000 : ℝ) := le_trans (Wb 1776 0) (by norm_num)
  have W1780 : w 1780 ≤ (229 / 1000000 : ℝ) := le_trans (Wb 1780 0) (by norm_num)
  have W1800 : w 1800 ≤ (109 / 500000 : ℝ) := le_trans (Wb 1800 0) (by norm_num)
  have W1804 : w 1804 ≤ (43 / 200000 : ℝ) := le_trans (Wb 1804 0) (by norm_num)
  have W1812 : w 1812 ≤ (211 / 1000000 : ℝ) := le_trans (Wb 1812 0) (by norm_num)
  have W1848 : w 1848 ≤ (3 / 15625 : ℝ) := le_trans (Wb 1848 0) (by norm_num)
  have W1852 : w 1852 ≤ (19 / 100000 : ℝ) := le_trans (Wb 1852 0) (by norm_num)
  have W1872 : w 1872 ≤ (181 / 1000000 : ℝ) := le_trans (Wb 1872 0) (by norm_num)
  have W1884 : w 1884 ≤ (7 / 40000 : ℝ) := le_trans (Wb 1884 0) (by norm_num)
  have W1888 : w 1888 ≤ (87 / 500000 : ℝ) := le_trans (Wb 1888 0) (by norm_num)
  have W1900 : w 1900 ≤ (21 / 125000 : ℝ) := le_trans (Wb 1900 0) (by norm_num)
  have W1912 : w 1912 ≤ (163 / 1000000 : ℝ) := le_trans (Wb 1912 0) (by norm_num)
  have W1920 : w 1920 ≤ (1 / 6250 : ℝ) := le_trans (Wb 1920 0) (by norm_num)
  have W1932 : w 1932 ≤ (39 / 250000 : ℝ) := le_trans (Wb 1932 0) (by norm_num)
  have W1936 : w 1936 ≤ (77 / 500000 : ℝ) := le_trans (Wb 1936 0) (by norm_num)
  have W1948 : w 1948 ≤ (3 / 20000 : ℝ) := le_trans (Wb 1948 0) (by norm_num)
  have W1960 : w 1960 ≤ (29 / 200000 : ℝ) := le_trans (Wb 1960 0) (by norm_num)
  have W1972 : w 1972 ≤ (141 / 1000000 : ℝ) := le_trans (Wb 1972 0) (by norm_num)
  have W1988 : w 1988 ≤ (17 / 125000 : ℝ) := le_trans (Wb 1988 0) (by norm_num)
  have W1996 : w 1996 ≤ (133 / 1000000 : ℝ) := le_trans (Wb 1996 0) (by norm_num)
  have W2016 : w 2016 ≤ (127 / 1000000 : ℝ) := le_trans (Wb 2016 0) (by norm_num)
  have W2024 : w 2024 ≤ (1 / 8000 : ℝ) := le_trans (Wb 2024 0) (by norm_num)
  have W2056 : w 2056 ≤ (29 / 250000 : ℝ) := le_trans (Wb 2056 0) (by norm_num)
  have W2068 : w 2068 ≤ (113 / 1000000 : ℝ) := le_trans (Wb 2068 0) (by norm_num)
  have W2088 : w 2088 ≤ (27 / 250000 : ℝ) := le_trans (Wb 2088 0) (by norm_num)
  have hterm : ∀ k ∈ Finset.range 2099, ((Lq257 k : ℚ) : ℝ) ≤ a k * w k := by
    intro k hk
    have hkK : k < 2099 := Finset.mem_range.mp hk
    by_cases e0 : k = 0
    · subst e0; rw [ha, v1]; norm_num [Lq257] <;> linarith [W0]
    by_cases e8 : k = 8
    · subst e8; rw [ha, v9]; norm_num [Lq257] <;> linarith [W8]
    by_cases e24 : k = 24
    · subst e24; rw [ha, v25]; norm_num [Lq257] <;> linarith [W24]
    by_cases e28 : k = 28
    · subst e28; rw [ha, v29]; norm_num [Lq257] <;> linarith [W28]
    by_cases e40 : k = 40
    · subst e40; rw [ha, v41]; norm_num [Lq257] <;> linarith [W40]
    by_cases e44 : k = 44
    · subst e44; rw [ha, v45]; norm_num [Lq257] <;> linarith [W44]
    by_cases e48 : k = 48
    · subst e48; rw [ha, v49]; norm_num [Lq257] <;> linarith [W48]
    by_cases e52 : k = 52
    · subst e52; rw [ha, v53]; norm_num [Lq257] <;> linarith [W52]
    by_cases e60 : k = 60
    · subst e60; rw [ha, v61]; norm_num [Lq257] <;> linarith [W60]
    by_cases e72 : k = 72
    · subst e72; rw [ha, v73]; norm_num [Lq257] <;> linarith [W72]
    by_cases e96 : k = 96
    · subst e96; rw [ha, v97]; norm_num [Lq257] <;> linarith [W96]
    by_cases e108 : k = 108
    · subst e108; rw [ha, v109]; norm_num [Lq257] <;> linarith [W108]
    by_cases e112 : k = 112
    · subst e112; rw [ha, v113]; norm_num [Lq257] <;> linarith [W112]
    by_cases e116 : k = 116
    · subst e116; rw [ha, v117]; norm_num [Lq257] <;> linarith [W116]
    by_cases e120 : k = 120
    · subst e120; rw [ha, v121]; norm_num [Lq257] <;> linarith [W120]
    by_cases e124 : k = 124
    · subst e124; rw [ha, v125]; norm_num [Lq257] <;> linarith [W124]
    by_cases e136 : k = 136
    · subst e136; rw [ha, v137]; norm_num [Lq257] <;> linarith [W136]
    by_cases e144 : k = 144
    · subst e144; rw [ha, v145]; norm_num [Lq257] <;> linarith [W144]
    by_cases e148 : k = 148
    · subst e148; rw [ha, v149]; norm_num [Lq257] <;> linarith [W148]
    by_cases e152 : k = 152
    · subst e152; rw [ha, v153]; norm_num [Lq257] <;> linarith [W152]
    by_cases e172 : k = 172
    · subst e172; rw [ha, v173]; norm_num [Lq257] <;> linarith [W172]
    by_cases e192 : k = 192
    · subst e192; rw [ha, v193]; norm_num [Lq257] <;> linarith [W192]
    by_cases e196 : k = 196
    · subst e196; rw [ha, v197]; norm_num [Lq257] <;> linarith [W196]
    by_cases e204 : k = 204
    · subst e204; rw [ha, v205]; norm_num [Lq257] <;> linarith [W204]
    by_cases e228 : k = 228
    · subst e228; rw [ha, v229]; norm_num [Lq257] <;> linarith [W228]
    by_cases e232 : k = 232
    · subst e232; rw [ha, v233]; norm_num [Lq257] <;> linarith [W232]
    by_cases e240 : k = 240
    · subst e240; rw [ha, v241]; norm_num [Lq257] <;> linarith [W240]
    by_cases e244 : k = 244
    · subst e244; rw [ha, v245]; norm_num [Lq257] <;> linarith [W244]
    by_cases e264 : k = 264
    · subst e264; rw [ha, v265]; norm_num [Lq257] <;> linarith [W264]
    by_cases e280 : k = 280
    · subst e280; rw [ha, v281]; norm_num [Lq257] <;> linarith [W280]
    by_cases e288 : k = 288
    · subst e288; rw [ha, v289]; norm_num [Lq257] <;> linarith [W288]
    by_cases e292 : k = 292
    · subst e292; rw [ha, v293]; norm_num [Lq257] <;> linarith [W292]
    by_cases e304 : k = 304
    · subst e304; rw [ha, v305]; norm_num [Lq257] <;> linarith [W304]
    by_cases e312 : k = 312
    · subst e312; rw [ha, v313]; norm_num [Lq257] <;> linarith [W312]
    by_cases e324 : k = 324
    · subst e324; rw [ha, v325]; norm_num [Lq257] <;> linarith [W324]
    by_cases e332 : k = 332
    · subst e332; rw [ha, v333]; norm_num [Lq257] <;> linarith [W332]
    by_cases e336 : k = 336
    · subst e336; rw [ha, v337]; norm_num [Lq257] <;> linarith [W336]
    by_cases e348 : k = 348
    · subst e348; rw [ha, v349]; norm_num [Lq257] <;> linarith [W348]
    by_cases e352 : k = 352
    · subst e352; rw [ha, v353]; norm_num [Lq257] <;> linarith [W352]
    by_cases e360 : k = 360
    · subst e360; rw [ha, v361]; norm_num [Lq257] <;> linarith [W360]
    by_cases e364 : k = 364
    · subst e364; rw [ha, v365]; norm_num [Lq257] <;> linarith [W364]
    by_cases e376 : k = 376
    · subst e376; rw [ha, v377]; norm_num [Lq257] <;> linarith [W376]
    by_cases e420 : k = 420
    · subst e420; rw [ha, v421]; norm_num [Lq257] <;> linarith [W420]
    by_cases e424 : k = 424
    · subst e424; rw [ha, v425]; norm_num [Lq257] <;> linarith [W424]
    by_cases e460 : k = 460
    · subst e460; rw [ha, v461]; norm_num [Lq257] <;> linarith [W460]
    by_cases e484 : k = 484
    · subst e484; rw [ha, v485]; norm_num [Lq257] <;> linarith [W484]
    by_cases e492 : k = 492
    · subst e492; rw [ha, v493]; norm_num [Lq257] <;> linarith [W492]
    by_cases e528 : k = 528
    · subst e528; rw [ha, v529]; norm_num [Lq257] <;> linarith [W528]
    by_cases e532 : k = 532
    · subst e532; rw [ha, v533]; norm_num [Lq257] <;> linarith [W532]
    by_cases e544 : k = 544
    · subst e544; rw [ha, v545]; norm_num [Lq257] <;> linarith [W544]
    by_cases e556 : k = 556
    · subst e556; rw [ha, v557]; norm_num [Lq257] <;> linarith [W556]
    by_cases e564 : k = 564
    · subst e564; rw [ha, v565]; norm_num [Lq257] <;> linarith [W564]
    by_cases e568 : k = 568
    · subst e568; rw [ha, v569]; norm_num [Lq257] <;> linarith [W568]
    by_cases e576 : k = 576
    · subst e576; rw [ha, v577]; norm_num [Lq257] <;> linarith [W576]
    by_cases e584 : k = 584
    · subst e584; rw [ha, v585]; norm_num [Lq257] <;> linarith [W584]
    by_cases e592 : k = 592
    · subst e592; rw [ha, v593]; norm_num [Lq257] <;> linarith [W592]
    by_cases e600 : k = 600
    · subst e600; rw [ha, v601]; norm_num [Lq257] <;> linarith [W600]
    by_cases e604 : k = 604
    · subst e604; rw [ha, v605]; norm_num [Lq257] <;> linarith [W604]
    by_cases e612 : k = 612
    · subst e612; rw [ha, v613]; norm_num [Lq257] <;> linarith [W612]
    by_cases e624 : k = 624
    · subst e624; rw [ha, v625]; norm_num [Lq257] <;> linarith [W624]
    by_cases e636 : k = 636
    · subst e636; rw [ha, v637]; norm_num [Lq257] <;> linarith [W636]
    by_cases e640 : k = 640
    · subst e640; rw [ha, v641]; norm_num [Lq257] <;> linarith [W640]
    by_cases e652 : k = 652
    · subst e652; rw [ha, v653]; norm_num [Lq257] <;> linarith [W652]
    by_cases e672 : k = 672
    · subst e672; rw [ha, v673]; norm_num [Lq257] <;> linarith [W672]
    by_cases e684 : k = 684
    · subst e684; rw [ha, v685]; norm_num [Lq257] <;> linarith [W684]
    by_cases e688 : k = 688
    · subst e688; rw [ha, v689]; norm_num [Lq257] <;> linarith [W688]
    by_cases e696 : k = 696
    · subst e696; rw [ha, v697]; norm_num [Lq257] <;> linarith [W696]
    by_cases e700 : k = 700
    · subst e700; rw [ha, v701]; norm_num [Lq257] <;> linarith [W700]
    by_cases e728 : k = 728
    · subst e728; rw [ha, v729]; norm_num [Lq257] <;> linarith [W728]
    by_cases e732 : k = 732
    · subst e732; rw [ha, v733]; norm_num [Lq257] <;> linarith [W732]
    by_cases e744 : k = 744
    · subst e744; rw [ha, v745]; norm_num [Lq257] <;> linarith [W744]
    by_cases e764 : k = 764
    · subst e764; rw [ha, v765]; norm_num [Lq257] <;> linarith [W764]
    by_cases e772 : k = 772
    · subst e772; rw [ha, v773]; norm_num [Lq257] <;> linarith [W772]
    by_cases e792 : k = 792
    · subst e792; rw [ha, v793]; norm_num [Lq257] <;> linarith [W792]
    by_cases e800 : k = 800
    · subst e800; rw [ha, v801]; norm_num [Lq257] <;> linarith [W800]
    by_cases e808 : k = 808
    · subst e808; rw [ha, v809]; norm_num [Lq257] <;> linarith [W808]
    by_cases e820 : k = 820
    · subst e820; rw [ha, v821]; norm_num [Lq257] <;> linarith [W820]
    by_cases e832 : k = 832
    · subst e832; rw [ha, v833]; norm_num [Lq257] <;> linarith [W832]
    by_cases e852 : k = 852
    · subst e852; rw [ha, v853]; norm_num [Lq257] <;> linarith [W852]
    by_cases e856 : k = 856
    · subst e856; rw [ha, v857]; norm_num [Lq257] <;> linarith [W856]
    by_cases e864 : k = 864
    · subst e864; rw [ha, v865]; norm_num [Lq257] <;> linarith [W864]
    by_cases e880 : k = 880
    · subst e880; rw [ha, v881]; norm_num [Lq257] <;> linarith [W880]
    by_cases e900 : k = 900
    · subst e900; rw [ha, v901]; norm_num [Lq257] <;> linarith [W900]
    by_cases e908 : k = 908
    · subst e908; rw [ha, v909]; norm_num [Lq257] <;> linarith [W908]
    by_cases e924 : k = 924
    · subst e924; rw [ha, v925]; norm_num [Lq257] <;> linarith [W924]
    by_cases e928 : k = 928
    · subst e928; rw [ha, v929]; norm_num [Lq257] <;> linarith [W928]
    by_cases e948 : k = 948
    · subst e948; rw [ha, v949]; norm_num [Lq257] <;> linarith [W948]
    by_cases e952 : k = 952
    · subst e952; rw [ha, v953]; norm_num [Lq257] <;> linarith [W952]
    by_cases e960 : k = 960
    · subst e960; rw [ha, v961]; norm_num [Lq257] <;> linarith [W960]
    by_cases e964 : k = 964
    · subst e964; rw [ha, v965]; norm_num [Lq257] <;> linarith [W964]
    by_cases e984 : k = 984
    · subst e984; rw [ha, v985]; norm_num [Lq257] <;> linarith [W984]
    by_cases e1020 : k = 1020
    · subst e1020; rw [ha, v1021]; norm_num [Lq257] <;> linarith [W1020]
    by_cases e1036 : k = 1036
    · subst e1036; rw [ha, v1037]; norm_num [Lq257] <;> linarith [W1036]
    by_cases e1060 : k = 1060
    · subst e1060; rw [ha, v1061]; norm_num [Lq257] <;> linarith [W1060]
    by_cases e1072 : k = 1072
    · subst e1072; rw [ha, v1073]; norm_num [Lq257] <;> linarith [W1072]
    by_cases e1096 : k = 1096
    · subst e1096; rw [ha, v1097]; norm_num [Lq257] <;> linarith [W1096]
    by_cases e1108 : k = 1108
    · subst e1108; rw [ha, v1109]; norm_num [Lq257] <;> linarith [W1108]
    by_cases e1116 : k = 1116
    · subst e1116; rw [ha, v1117]; norm_num [Lq257] <;> linarith [W1116]
    by_cases e1144 : k = 1144
    · subst e1144; rw [ha, v1145]; norm_num [Lq257] <;> linarith [W1144]
    by_cases e1152 : k = 1152
    · subst e1152; rw [ha, v1153]; norm_num [Lq257] <;> linarith [W1152]
    by_cases e1164 : k = 1164
    · subst e1164; rw [ha, v1165]; norm_num [Lq257] <;> linarith [W1164]
    by_cases e1180 : k = 1180
    · subst e1180; rw [ha, v1181]; norm_num [Lq257] <;> linarith [W1180]
    by_cases e1204 : k = 1204
    · subst e1204; rw [ha, v1205]; norm_num [Lq257] <;> linarith [W1204]
    by_cases e1216 : k = 1216
    · subst e1216; rw [ha, v1217]; norm_num [Lq257] <;> linarith [W1216]
    by_cases e1228 : k = 1228
    · subst e1228; rw [ha, v1229]; norm_num [Lq257] <;> linarith [W1228]
    by_cases e1240 : k = 1240
    · subst e1240; rw [ha, v1241]; norm_num [Lq257] <;> linarith [W1240]
    by_cases e1248 : k = 1248
    · subst e1248; rw [ha, v1249]; norm_num [Lq257] <;> linarith [W1248]
    by_cases e1260 : k = 1260
    · subst e1260; rw [ha, v1261]; norm_num [Lq257] <;> linarith [W1260]
    by_cases e1288 : k = 1288
    · subst e1288; rw [ha, v1289]; norm_num [Lq257] <;> linarith [W1288]
    by_cases e1296 : k = 1296
    · subst e1296; rw [ha, v1297]; norm_num [Lq257] <;> linarith [W1296]
    by_cases e1300 : k = 1300
    · subst e1300; rw [ha, v1301]; norm_num [Lq257] <;> linarith [W1300]
    by_cases e1368 : k = 1368
    · subst e1368; rw [ha, v1369]; norm_num [Lq257] <;> linarith [W1368]
    by_cases e1372 : k = 1372
    · subst e1372; rw [ha, v1373]; norm_num [Lq257] <;> linarith [W1372]
    by_cases e1380 : k = 1380
    · subst e1380; rw [ha, v1381]; norm_num [Lq257] <;> linarith [W1380]
    by_cases e1404 : k = 1404
    · subst e1404; rw [ha, v1405]; norm_num [Lq257] <;> linarith [W1404]
    by_cases e1412 : k = 1412
    · subst e1412; rw [ha, v1413]; norm_num [Lq257] <;> linarith [W1412]
    by_cases e1416 : k = 1416
    · subst e1416; rw [ha, v1417]; norm_num [Lq257] <;> linarith [W1416]
    by_cases e1432 : k = 1432
    · subst e1432; rw [ha, v1433]; norm_num [Lq257] <;> linarith [W1432]
    by_cases e1444 : k = 1444
    · subst e1444; rw [ha, v1445]; norm_num [Lq257] <;> linarith [W1444]
    by_cases e1464 : k = 1464
    · subst e1464; rw [ha, v1465]; norm_num [Lq257] <;> linarith [W1464]
    by_cases e1468 : k = 1468
    · subst e1468; rw [ha, v1469]; norm_num [Lq257] <;> linarith [W1468]
    by_cases e1480 : k = 1480
    · subst e1480; rw [ha, v1481]; norm_num [Lq257] <;> linarith [W1480]
    by_cases e1488 : k = 1488
    · subst e1488; rw [ha, v1489]; norm_num [Lq257] <;> linarith [W1488]
    by_cases e1516 : k = 1516
    · subst e1516; rw [ha, v1517]; norm_num [Lq257] <;> linarith [W1516]
    by_cases e1520 : k = 1520
    · subst e1520; rw [ha, v1521]; norm_num [Lq257] <;> linarith [W1520]
    by_cases e1548 : k = 1548
    · subst e1548; rw [ha, v1549]; norm_num [Lq257] <;> linarith [W1548]
    by_cases e1552 : k = 1552
    · subst e1552; rw [ha, v1553]; norm_num [Lq257] <;> linarith [W1552]
    by_cases e1564 : k = 1564
    · subst e1564; rw [ha, v1565]; norm_num [Lq257] <;> linarith [W1564]
    by_cases e1572 : k = 1572
    · subst e1572; rw [ha, v1573]; norm_num [Lq257] <;> linarith [W1572]
    by_cases e1608 : k = 1608
    · subst e1608; rw [ha, v1609]; norm_num [Lq257] <;> linarith [W1608]
    by_cases e1624 : k = 1624
    · subst e1624; rw [ha, v1625]; norm_num [Lq257] <;> linarith [W1624]
    by_cases e1628 : k = 1628
    · subst e1628; rw [ha, v1629]; norm_num [Lq257] <;> linarith [W1628]
    by_cases e1648 : k = 1648
    · subst e1648; rw [ha, v1649]; norm_num [Lq257] <;> linarith [W1648]
    by_cases e1664 : k = 1664
    · subst e1664; rw [ha, v1665]; norm_num [Lq257] <;> linarith [W1664]
    by_cases e1668 : k = 1668
    · subst e1668; rw [ha, v1669]; norm_num [Lq257] <;> linarith [W1668]
    by_cases e1684 : k = 1684
    · subst e1684; rw [ha, v1685]; norm_num [Lq257] <;> linarith [W1684]
    by_cases e1696 : k = 1696
    · subst e1696; rw [ha, v1697]; norm_num [Lq257] <;> linarith [W1696]
    by_cases e1708 : k = 1708
    · subst e1708; rw [ha, v1709]; norm_num [Lq257] <;> linarith [W1708]
    by_cases e1740 : k = 1740
    · subst e1740; rw [ha, v1741]; norm_num [Lq257] <;> linarith [W1740]
    by_cases e1744 : k = 1744
    · subst e1744; rw [ha, v1745]; norm_num [Lq257] <;> linarith [W1744]
    by_cases e1752 : k = 1752
    · subst e1752; rw [ha, v1753]; norm_num [Lq257] <;> linarith [W1752]
    by_cases e1764 : k = 1764
    · subst e1764; rw [ha, v1765]; norm_num [Lq257] <;> linarith [W1764]
    by_cases e1776 : k = 1776
    · subst e1776; rw [ha, v1777]; norm_num [Lq257] <;> linarith [W1776]
    by_cases e1780 : k = 1780
    · subst e1780; rw [ha, v1781]; norm_num [Lq257] <;> linarith [W1780]
    by_cases e1800 : k = 1800
    · subst e1800; rw [ha, v1801]; norm_num [Lq257] <;> linarith [W1800]
    by_cases e1804 : k = 1804
    · subst e1804; rw [ha, v1805]; norm_num [Lq257] <;> linarith [W1804]
    by_cases e1812 : k = 1812
    · subst e1812; rw [ha, v1813]; norm_num [Lq257] <;> linarith [W1812]
    by_cases e1848 : k = 1848
    · subst e1848; rw [ha, v1849]; norm_num [Lq257] <;> linarith [W1848]
    by_cases e1852 : k = 1852
    · subst e1852; rw [ha, v1853]; norm_num [Lq257] <;> linarith [W1852]
    by_cases e1872 : k = 1872
    · subst e1872; rw [ha, v1873]; norm_num [Lq257] <;> linarith [W1872]
    by_cases e1884 : k = 1884
    · subst e1884; rw [ha, v1885]; norm_num [Lq257] <;> linarith [W1884]
    by_cases e1888 : k = 1888
    · subst e1888; rw [ha, v1889]; norm_num [Lq257] <;> linarith [W1888]
    by_cases e1900 : k = 1900
    · subst e1900; rw [ha, v1901]; norm_num [Lq257] <;> linarith [W1900]
    by_cases e1912 : k = 1912
    · subst e1912; rw [ha, v1913]; norm_num [Lq257] <;> linarith [W1912]
    by_cases e1920 : k = 1920
    · subst e1920; rw [ha, v1921]; norm_num [Lq257] <;> linarith [W1920]
    by_cases e1932 : k = 1932
    · subst e1932; rw [ha, v1933]; norm_num [Lq257] <;> linarith [W1932]
    by_cases e1936 : k = 1936
    · subst e1936; rw [ha, v1937]; norm_num [Lq257] <;> linarith [W1936]
    by_cases e1948 : k = 1948
    · subst e1948; rw [ha, v1949]; norm_num [Lq257] <;> linarith [W1948]
    by_cases e1960 : k = 1960
    · subst e1960; rw [ha, v1961]; norm_num [Lq257] <;> linarith [W1960]
    by_cases e1972 : k = 1972
    · subst e1972; rw [ha, v1973]; norm_num [Lq257] <;> linarith [W1972]
    by_cases e1988 : k = 1988
    · subst e1988; rw [ha, v1989]; norm_num [Lq257] <;> linarith [W1988]
    by_cases e1996 : k = 1996
    · subst e1996; rw [ha, v1997]; norm_num [Lq257] <;> linarith [W1996]
    by_cases e2016 : k = 2016
    · subst e2016; rw [ha, v2017]; norm_num [Lq257] <;> linarith [W2016]
    by_cases e2024 : k = 2024
    · subst e2024; rw [ha, v2025]; norm_num [Lq257] <;> linarith [W2024]
    by_cases e2056 : k = 2056
    · subst e2056; rw [ha, v2057]; norm_num [Lq257] <;> linarith [W2056]
    by_cases e2068 : k = 2068
    · subst e2068; rw [ha, v2069]; norm_num [Lq257] <;> linarith [W2068]
    by_cases e2088 : k = 2088
    · subst e2088; rw [ha, v2089]; norm_num [Lq257] <;> linarith [W2088]
    have eL : Lq257 k = 0 := by simp [Lq257, e0, e8, e24, e28, e40, e44, e48, e52, e60, e72, e96, e108, e112, e116, e120, e124, e136, e144, e148, e152, e172, e192, e196, e204, e228, e232, e240, e244, e264, e280, e288, e292, e304, e312, e324, e332, e336, e348, e352, e360, e364, e376, e420, e424, e460, e484, e492, e528, e532, e544, e556, e564, e568, e576, e584, e592, e600, e604, e612, e624, e636, e640, e652, e672, e684, e688, e696, e700, e728, e732, e744, e764, e772, e792, e800, e808, e820, e832, e852, e856, e864, e880, e900, e908, e924, e928, e948, e952, e960, e964, e984, e1020, e1036, e1060, e1072, e1096, e1108, e1116, e1144, e1152, e1164, e1180, e1204, e1216, e1228, e1240, e1248, e1260, e1288, e1296, e1300, e1368, e1372, e1380, e1404, e1412, e1416, e1432, e1444, e1464, e1468, e1480, e1488, e1516, e1520, e1548, e1552, e1564, e1572, e1608, e1624, e1628, e1648, e1664, e1668, e1684, e1696, e1708, e1740, e1744, e1752, e1764, e1776, e1780, e1800, e1804, e1812, e1848, e1852, e1872, e1884, e1888, e1900, e1912, e1920, e1932, e1936, e1948, e1960, e1972, e1988, e1996, e2016, e2024, e2056, e2068, e2088]
    rw [eL]; push_cast
    refine mul_nonneg ?_ (hw0 k)
    rw [ha]
    exact_mod_cast cn257 (k + 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hs : ∑ k ∈ Finset.range 2099, ((Lq257 k : ℚ) : ℝ) = ((((929079827 / 500000 : ℚ) : ℚ) : ℚ) : ℝ) := by
    rw [← Rat.cast_sum, Lsum257]
  have hS : (((((929079827 / 500000 : ℚ) : ℚ) : ℚ) : ℝ)) = (929079827 / 500000 : ℝ) := by norm_num
  have := Finset.sum_le_sum hterm
  rw [hs, hS] at this
  show (900 : ℝ) ≤ ∑ k ∈ Finset.range 2099, a k * w k
  linarith

theorem tail257 (c : ℝ) (h : (27 / 6250 : ℝ) ≤ c) :
    (4 / (c ^ 3 * ((((2099 : ℕ) : ℝ)) + 1))) * Real.exp (-c) ^ (2099 + 1) * (1 - Real.exp (-c))⁻¹ < 900 := by
  have hc0 : (0 : ℝ) < (27 / 6250 : ℝ) := by norm_num
  have hc : 0 < c := lt_of_lt_of_le hc0 h
  have hr : Real.exp (-c) ≤ 1 / (1 + (27 / 6250 : ℝ) + (27 / 6250 : ℝ) ^ 2 / 2) :=
    le_trans (Real.exp_le_exp.2 (by linarith)) (expneg_le_quad _ hc0.le)
  have hpos : (0 : ℝ) < 1 - 1 / (1 + (27 / 6250 : ℝ) + (27 / 6250 : ℝ) ^ 2 / 2) := by norm_num
  have h1 : 1 - 1 / (1 + (27 / 6250 : ℝ) + (27 / 6250 : ℝ) ^ 2 / 2) ≤ 1 - Real.exp (-c) := by linarith
  have hC : 4 / (c ^ 3 * ((((2099 : ℕ) : ℝ)) + 1)) ≤ 4 / ((27 / 6250 : ℝ) ^ 3 * ((((2099 : ℕ) : ℝ)) + 1)) := by
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    gcongr
  have hE : 0 ≤ Real.exp (-c) := (Real.exp_pos _).le
  have hP : Real.exp (-c) ^ (2099 + 1) ≤ (1 / (1 + (27 / 6250 : ℝ) + (27 / 6250 : ℝ) ^ 2 / 2)) ^ (2099 + 1) :=
    pow_le_pow_left₀ hE hr _
  have hI : (1 - Real.exp (-c))⁻¹ ≤ (1 - 1 / (1 + (27 / 6250 : ℝ) + (27 / 6250 : ℝ) ^ 2 / 2))⁻¹ := inv_anti₀ hpos h1
  have hI0 : 0 ≤ (1 - Real.exp (-c))⁻¹ := inv_nonneg.2 (by linarith)
  refine lt_of_le_of_lt (mul_le_mul (mul_le_mul hC hP (by positivity) (by positivity)) hI hI0 (by positivity)) ?_
  rw [show (2099 + 1 : ℕ) = 42 * 50 from rfl, pow_mul]
  norm_num

theorem cb257 : (1080467 / 250000000 : ℝ) ≤ (2 * Real.pi / Real.sqrt 2113568) ∧ (2 * Real.pi / Real.sqrt 2113568) ≤ (4321873 / 1000000000 : ℝ) := by
  have hs1 : (1453811 / 1000 : ℝ) ≤ Real.sqrt 2113568 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hs2 : Real.sqrt 2113568 ≤ (363453 / 250 : ℝ) := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hp1 := Real.pi_gt_d6
  have hp2 := Real.pi_lt_d6
  have hs0 : 0 < Real.sqrt 2113568 := by positivity
  constructor
  · rw [le_div_iff₀ hs0]; nlinarith
  · rw [div_le_iff₀ hs0]; nlinarith

/-- **E257 BRIDGE** (y² = x³ − 257²x, root number +1): a meromorphic continuation L of the Hasse-Weil L-series,
    an entire completed Λ = G · L with G analytic and nonzero at 1, the functional equation Λ(2 − s) = Λ(s),
    and Λ''(1) ≠ 0 (Λ''(1) = 2 ∫_(1,∞) log² t · F t ≥ 1800, kernel-checked head + tail certificate). -/
theorem E257_bridge : ∃ L Λ G : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation (EnT41.EnQ 257).toAffine L ∧
    AnalyticAt ℂ L 1 ∧ AnalyticAt ℂ G 1 ∧ G 1 ≠ 0 ∧ (∀ s, Λ s = G s * L s) ∧ AnalyticAt ℂ Λ 1 ∧
    (∀ s, Λ (2 - s) = Λ s) ∧ iteratedDeriv 2 Λ 1 ≠ 0 := by
  obtain ⟨Fr, M, κ, c, d, Gr, hMv, hcv, hM, hκ, hc, hd, hcont, hFE, hdec, hser, hGr, hGr0, hmatch⟩ :=
    E257_package_c
  obtain ⟨P, Gp, F, hfg, h0, hg, hk, he, hGp, hGp0, hm, hF, hcF, hFEF, hserF⟩ :=
    plus_pair_of_scaled_kernel Fr M κ c hM hκ (fun k => (((EnT41.EnQ 257).LFunction (k + 1) : ℤ) : ℝ))
      (EnT41.EnQ 257).toAffine.LSeries Gr hcont hFE hd hdec hser hGr hGr0 hmatch
  have hΛ : Differentiable ℂ P.Λ := fun s => P.differentiableAt_Λ (Or.inr h0) (Or.inr hg)
  obtain ⟨L, G, hL, hL1, hGa, hG1, hΛGL⟩ := split_LG (EnT41.EnQ 257) P.Λ Gp hΛ hGp (hGp0 1 (by norm_num))
    (fun s hs => hGp0 s (by linarith)) hm
  refine ⟨L, P.Λ, G, hL, hL1, hGa, hG1, hΛGL, hΛ.analyticAt 1, plus_FE P hfg h0 hg hk he, ?_⟩
  obtain ⟨hint, hd2⟩ := iteratedDeriv_two_Λ P h0 hg F hF hcF
  rw [hd2, logsq_half F hFEF hint]
  have hM0 : M = 2113568 := by rw [hMv]; norm_num
  have hcc : c = 2 * Real.pi / Real.sqrt 2113568 := by rw [hcv, hM0]
  obtain ⟨hc1, hc2⟩ := cb257
  rw [← hcc] at hc1 hc2
  have ha : ∀ k : ℕ, |(((EnT41.EnQ 257).LFunction (k + 1) : ℤ) : ℝ)| ≤ ((k : ℝ) + 1) ^ 2 := by
    intro k
    have h := E257_abs_le_sq (k + 1)
    have h' : |(((EnT41.EnQ 257).LFunction (k + 1) : ℤ) : ℝ)| ≤ (((k + 1 : ℕ) : ℤ) : ℝ) ^ 2 := by exact_mod_cast h
    simpa using h'
  have hpos := logsq_pos_of_cert F (fun k => (((EnT41.EnQ 257).LFunction (k + 1) : ℤ) : ℝ)) c hc ha
    (fun t ht => hserF t (by linarith)) 2099 900 (head257 c hc1 hc2) (tail257 c (by linarith))
  have h2 : (0 : ℝ) < 2 * ∫ t in Ioi (1 : ℝ), Real.log t ^ 2 * F t := by linarith
  exact_mod_cast h2.ne'

end B257

#print axioms B257.head257
#print axioms B257.tail257
#print axioms B257.E257_bridge
