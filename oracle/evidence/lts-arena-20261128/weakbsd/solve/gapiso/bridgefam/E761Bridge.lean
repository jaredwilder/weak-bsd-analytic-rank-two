import E41Analytic
/-! E41 BRIDGE, analytic core (sign +1): the E41 analytic package with its constants exposed and its normalizer
nonvanishing on Re s > 0; the sign-PLUS self-dual weight-2 pair; Λ entire with Λ(2 - s) = Λ(s);
Λ''(1) = 2 ∫_(1,∞) log² t · F t; and the meromorphic L / analytic G split Λ = G · L. -/
set_option maxHeartbeats 4000000
open HurwitzZeta Filter Asymptotics MeasureTheory Set
open scoped Topology

namespace B761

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

/-- |a_m(E_761)| ≤ m² (twist of 32a by the Jacobi symbol mod 761); copy of E41_abs_le_sq. -/
theorem E761_abs_le_sq (m : ℕ) : |(EnT41.EnQ 761).LFunction m| ≤ (m : ℤ) ^ 2 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  haveI : Fact (Nat.Prime 761) := ⟨by norm_num⟩
  have h := EnT41.En_coeff_match_chi 761 (by norm_num) m hm.ne'
  rw [EnT41.χn_eq_jacobiSym 761 m] at h
  change |(EnT41.EnQ 761).LFunction m| ≤ (m : ℤ) ^ 2
  rw [h, abs_mul]
  have hχ : |jacobiSym (m : ℤ) 761| ≤ 1 := by
    rcases jacobiSym.trichotomy (m : ℤ) 761 with h | h | h <;> simp [h]
  have := E32_abs_le_sq m
  calc |jacobiSym (m : ℤ) 761| * |E32Q.LFunction m| ≤ 1 * |E32Q.LFunction m| :=
        mul_le_mul_of_nonneg_right hχ (abs_nonneg _)
    _ ≤ (m : ℤ) ^ 2 := by linarith

/-- The E761 package, constants exposed: M = 2·3044², c = 2π/√M. -/
theorem E761_package_c : ∃ (Fr : ℝ → ℝ) (M κ c d : ℝ) (Gr : ℂ → ℂ),
      M = 2 * ((4 * 761 : ℕ) : ℝ) ^ 2 ∧ c = 2 * Real.pi / Real.sqrt M ∧
      0 < M ∧ κ ≠ 0 ∧ 0 < c ∧ 0 < d ∧ ContinuousOn Fr (Set.Ioi 0) ∧
      (∀ x : ℝ, 0 < x → Fr (1 / x) = (M * x ^ 2) * Fr (M * x)) ∧
      ((fun x => Fr x) =O[atTop] (fun x => Real.exp (-d * x))) ∧
      (∀ x : ℝ, 0 < x → Fr x = κ * ∑' k : ℕ, (((EnT41.EnQ 761).LFunction (k + 1) : ℤ) : ℝ) *
        Real.exp (-(c / Real.sqrt M * (k + 1) * x))) ∧
      Differentiable ℂ Gr ∧ (∀ s : ℂ, 0 < s.re → Gr s ≠ 0) ∧
      (∀ s : ℂ, 3 / 2 < s.re → mellin (fun x => (Fr x : ℂ)) s * Gr s = (EnT41.EnQ 761).toAffine.LSeries s) := by
  haveI : Fact (Nat.Prime 761) := ⟨by norm_num⟩
  have hW : ∀ m : ℕ, m ≠ 0 → (EnT41.EnQ 761).LFunction m = jacobiSym (m : ℤ) 761 * E32Q.LFunction m := by
    intro m hm
    rw [← EnT41.χn_eq_jacobiSym 761 m]
    exact EnT41.En_coeff_match_chi 761 (by norm_num) m hm
  have hE : ∀ m : ℕ, E32Q.LFunction m = hcE m := fun m => E32_LFunction_eq_hc m
  exact package_c 761 ⟨by norm_num, by norm_num⟩ (EnT41.EnQ 761) E32Q hW hE E761_abs_le_sq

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

end B761

#print axioms B761.E761_package_c
#print axioms B761.plus_pair_of_scaled_kernel
#print axioms B761.iteratedDeriv_two_Λ
#print axioms B761.logsq_half
#print axioms B761.split_LG

/-! ### The second-moment weights w2(b) = ∫_(1,∞) log² t · e^{-bt}: integrability, upper and lower bounds. -/
namespace B761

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

end B761

#print axioms B761.w2_U
#print axioms B761.w2_L
#print axioms B761.logsq_pos_of_cert

/-! bridgefam / FineW: base-r staircase bounds (both sides) for w(b) = ∫_(1,∞) log² t · e^{-bt},
sharp enough for the p = 761 head certificate (the base-2 envelopes w2_U / w2_L lose ~1.6x). -/
set_option maxHeartbeats 4000000
open MeasureTheory Set Filter

namespace FW

/-! ### upper staircase -/

noncomputable def stairU (ℓ r : ℝ) (I : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range I, (Ioi (r ^ j)).indicator (fun _ => ℓ ^ 2 * (2 * (j : ℝ) + 1)) t

theorem stairU_nonneg (ℓ r : ℝ) (I : ℕ) (t : ℝ) : 0 ≤ stairU ℓ r I t := by
  unfold stairU
  refine Finset.sum_nonneg fun j _ => ?_
  by_cases h : t ∈ Ioi (r ^ j)
  · rw [indicator_of_mem h]; positivity
  · rw [indicator_of_notMem h]

theorem stairU_ge (ℓ r : ℝ) (hr : 1 < r) (hℓ : Real.log r ≤ ℓ) (t : ℝ) (ht : 1 < t) :
    ∀ I : ℕ, (t ≤ r ^ I → Real.log t ^ 2 ≤ stairU ℓ r I t) ∧
      (r ^ I < t → stairU ℓ r I t = ((I : ℝ) * ℓ) ^ 2) := by
  have hlt : 0 ≤ Real.log t := Real.log_nonneg ht.le
  intro I
  induction I with
  | zero =>
    refine ⟨fun h => absurd h (by simp; linarith), fun _ => by simp [stairU]⟩
  | succ I ih =>
    have hs : stairU ℓ r (I + 1) t = stairU ℓ r I t +
        (Ioi (r ^ I)).indicator (fun _ => ℓ ^ 2 * (2 * (I : ℝ) + 1)) t := by
      simp only [stairU, Finset.sum_range_succ]
    have hmono : r ^ I ≤ r ^ (I + 1) := pow_le_pow_right₀ hr.le (Nat.le_succ I)
    by_cases h : r ^ I < t
    · have heq : stairU ℓ r (I + 1) t = (((I + 1 : ℕ) : ℝ) * ℓ) ^ 2 := by
        rw [hs, ih.2 h, indicator_of_mem (show t ∈ Ioi (r ^ I) from h)]
        push_cast; ring
      refine ⟨fun h' => ?_, fun _ => heq⟩
      rw [heq]
      have h1 : Real.log t ≤ ((I + 1 : ℕ) : ℝ) * ℓ := by
        have h2 := Real.log_le_log (by linarith) h'
        rw [Real.log_pow] at h2
        have h3 : ((I + 1 : ℕ) : ℝ) * Real.log r ≤ ((I + 1 : ℕ) : ℝ) * ℓ :=
          mul_le_mul_of_nonneg_left hℓ (Nat.cast_nonneg _)
        linarith
      exact pow_le_pow_left₀ hlt h1 2
    · have hz : (Ioi (r ^ I)).indicator (fun _ => ℓ ^ 2 * (2 * (I : ℝ) + 1)) t = 0 :=
        indicator_of_notMem (show t ∉ Ioi (r ^ I) from h) _
      push_neg at h
      refine ⟨fun _ => ?_, fun h' => absurd h' (not_lt.mpr (le_trans h hmono))⟩
      rw [hs, hz, add_zero]
      exact ih.1 h

theorem w2_FU (b ℓ r : ℝ) (I : ℕ) (hb : 0 < b) (hr : 1 < r) (hℓ : Real.log r ≤ ℓ) :
    ∫ t in Ioi (1 : ℝ), Real.log t ^ 2 * Real.exp (-(b * t)) ≤
      (∑ j ∈ Finset.range I, ℓ ^ 2 * (2 * (j : ℝ) + 1) * Real.exp (-b * r ^ j)) / b +
        Real.exp (-(b * r ^ I / 2)) * (4 * Real.exp (-(b / 2)) / (b / 2) ^ 3) := by
  have hb2 : 0 < b / 2 := by positivity
  have hR1 : (1 : ℝ) ≤ r ^ I := one_le_pow₀ hr.le
  set R := r ^ I with hR
  set c := Real.exp (-(b * R / 2)) with hc
  have hI : ∀ j ∈ Finset.range I, IntegrableOn
      ((Ioi (r ^ j)).indicator (fun t => ℓ ^ 2 * (2 * (j : ℝ) + 1) * Real.exp (-b * t))) (Ioi 1) :=
    fun j _ => ((integrableOn_exp_mul_Ioi (a := -b) (by linarith) 1).const_mul _).indicator measurableSet_Ioi
  have hfun : ∀ t, stairU ℓ r I t * Real.exp (-(b * t)) = ∑ j ∈ Finset.range I,
      (Ioi (r ^ j)).indicator (fun t => ℓ ^ 2 * (2 * (j : ℝ) + 1) * Real.exp (-b * t)) t := by
    intro t
    rw [stairU, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hm : t ∈ Ioi (r ^ j)
    · rw [indicator_of_mem hm, indicator_of_mem hm, neg_mul]
    · rw [indicator_of_notMem hm, indicator_of_notMem hm, zero_mul]
  have hsum : IntegrableOn (fun t => ∑ j ∈ Finset.range I,
      (Ioi (r ^ j)).indicator (fun t => ℓ ^ 2 * (2 * (j : ℝ) + 1) * Real.exp (-b * t)) t) (Ioi 1) :=
    integrable_finset_sum _ hI
  have hsI : IntegrableOn (fun t => stairU ℓ r I t * Real.exp (-(b * t))) (Ioi 1) :=
    hsum.congr_fun (fun t _ => (hfun t).symm) measurableSet_Ioi
  have hval : ∫ t in Ioi (1 : ℝ), stairU ℓ r I t * Real.exp (-(b * t)) =
      (∑ j ∈ Finset.range I, ℓ ^ 2 * (2 * (j : ℝ) + 1) * Real.exp (-b * r ^ j)) / b := by
    rw [setIntegral_congr_fun measurableSet_Ioi (fun t _ => hfun t), integral_finset_sum _ hI, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi,
      max_eq_right (one_le_pow₀ hr.le : (1 : ℝ) ≤ r ^ j), integral_const_mul,
      integral_exp_mul_Ioi (by linarith : -b < 0)]
    field_simp
  set T : ℝ → ℝ := fun t => c * (Real.log t ^ 2 * Real.exp (-((b / 2) * t))) with hT
  have hTi : IntegrableOn T (Ioi 1) := (B761.logsq_integrable (b / 2) hb2).const_mul c
  have hTI : IntegrableOn ((Ioi R).indicator T) (Ioi 1) := hTi.indicator measurableSet_Ioi
  have hT0 : ∀ t, 0 ≤ T t := fun t => by simp only [hT]; positivity
  have hTval : ∫ t in Ioi (1 : ℝ), (Ioi R).indicator T t ≤ c * (4 * Real.exp (-(b / 2)) / (b / 2) ^ 3) := by
    rw [setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi, max_eq_right hR1]
    have h1 : ∫ t in Ioi R, T t ≤ ∫ t in Ioi (1 : ℝ), T t :=
      setIntegral_mono_set hTi (Filter.Eventually.of_forall fun t => hT0 t)
        (Filter.Eventually.of_forall (Ioi_subset_Ioi hR1))
    refine le_trans h1 ?_
    simp only [hT]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (B761.w2_env (b / 2) hb2) (Real.exp_pos _).le
  have hmono : ∫ t in Ioi (1 : ℝ), Real.log t ^ 2 * Real.exp (-(b * t)) ≤
      ∫ t in Ioi (1 : ℝ), (stairU ℓ r I t * Real.exp (-(b * t)) + (Ioi R).indicator T t) := by
    refine setIntegral_mono_on (B761.logsq_integrable b hb) (hsI.add hTI) measurableSet_Ioi fun t ht => ?_
    have ht1 : (1 : ℝ) < t := ht
    have hE : 0 ≤ Real.exp (-(b * t)) := (Real.exp_pos _).le
    by_cases htR : t ≤ R
    · have hz : (Ioi R).indicator T t = 0 := indicator_of_notMem (show t ∉ Ioi R from not_lt.mpr htR) _
      rw [hz, add_zero]
      exact mul_le_mul_of_nonneg_right ((stairU_ge ℓ r hr hℓ t ht1 I).1 htR) hE
    · push_neg at htR
      rw [indicator_of_mem (show t ∈ Ioi R from htR)]
      have hS := mul_nonneg (stairU_nonneg ℓ r I t) hE
      have hsplit : Real.exp (-(b * t)) = Real.exp (-((b / 2) * t)) * Real.exp (-((b / 2) * t)) := by
        rw [← Real.exp_add]; ring_nf
      have hle : Real.exp (-((b / 2) * t)) ≤ c := by
        rw [hc]; apply Real.exp_le_exp.2; nlinarith
      have hL := sq_nonneg (Real.log t)
      have hp := (Real.exp_pos (-((b / 2) * t))).le
      have : Real.log t ^ 2 * Real.exp (-(b * t)) ≤ T t := by
        simp only [hT]; rw [hsplit]
        calc Real.log t ^ 2 * (Real.exp (-((b / 2) * t)) * Real.exp (-((b / 2) * t)))
            = Real.exp (-((b / 2) * t)) * (Real.log t ^ 2 * Real.exp (-((b / 2) * t))) := by ring
          _ ≤ c * (Real.log t ^ 2 * Real.exp (-((b / 2) * t))) :=
            mul_le_mul_of_nonneg_right hle (mul_nonneg hL hp)
      linarith
  rw [integral_add hsI hTI, hval] at hmono
  linarith

/-- e^{-x} ≤ 1 / (1 + y/N)^N for 0 ≤ y ≤ x. -/
theorem expneg_le_pow (x y : ℝ) (N : ℕ) (hN : 0 < N) (hy : 0 ≤ y) (h : y ≤ x) :
    Real.exp (-x) ≤ 1 / (1 + y / N) ^ N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : 1 + y / N ≤ Real.exp (y / N) := by
    have := Real.add_one_le_exp (y / N); linarith
  have h2 : (1 + y / N) ^ N ≤ Real.exp y := by
    calc (1 + y / N) ^ N ≤ Real.exp (y / N) ^ N := pow_le_pow_left₀ (by positivity) h1 N
      _ = Real.exp y := by rw [← Real.exp_nat_mul]; congr 1; field_simp
  have h3 : Real.exp y ≤ Real.exp x := Real.exp_le_exp.2 h
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (by positivity) (le_trans h2 h3)

/-- numeric upper bound: b ≥ u > 0. -/
theorem w2_FUn (b u ℓ r : ℝ) (I N : ℕ) (hu : 0 < u) (h : u ≤ b) (hr : 1 < r) (hℓ : Real.log r ≤ ℓ)
    (hN : 0 < N) :
    ∫ t in Ioi (1 : ℝ), Real.log t ^ 2 * Real.exp (-(b * t)) ≤
      (∑ j ∈ Finset.range I, ℓ ^ 2 * (2 * (j : ℝ) + 1) * (1 / (1 + u * r ^ j / N) ^ N)) / u +
        (1 / (1 + u * r ^ I / 2 / N) ^ N) * (32 / u ^ 3) := by
  have hb : 0 < b := lt_of_lt_of_le hu h
  have hW := w2_FU b ℓ r I hb hr hℓ
  have hr0 : (0 : ℝ) ≤ r := by linarith
  have hS : ∀ j ∈ Finset.range I, ℓ ^ 2 * (2 * (j : ℝ) + 1) * Real.exp (-b * r ^ j) ≤
      ℓ ^ 2 * (2 * (j : ℝ) + 1) * (1 / (1 + u * r ^ j / N) ^ N) := by
    intro j _
    have hrj : (0 : ℝ) ≤ r ^ j := pow_nonneg hr0 j
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [neg_mul]
    exact expneg_le_pow _ _ N hN (by positivity) (mul_le_mul_of_nonneg_right h hrj)
  have hS0 : 0 ≤ ∑ j ∈ Finset.range I, ℓ ^ 2 * (2 * (j : ℝ) + 1) * Real.exp (-b * r ^ j) :=
    Finset.sum_nonneg fun j _ => by positivity
  have hsum := Finset.sum_le_sum hS
  have t1 : (∑ j ∈ Finset.range I, ℓ ^ 2 * (2 * (j : ℝ) + 1) * Real.exp (-b * r ^ j)) / b ≤
      (∑ j ∈ Finset.range I, ℓ ^ 2 * (2 * (j : ℝ) + 1) * (1 / (1 + u * r ^ j / N) ^ N)) / u :=
    div_le_div₀ (le_trans hS0 hsum) hsum hu h
  have hRI : (0 : ℝ) ≤ r ^ I := pow_nonneg hr0 I
  have t2 : Real.exp (-(b * r ^ I / 2)) ≤ 1 / (1 + u * r ^ I / 2 / N) ^ N :=
    expneg_le_pow _ _ N hN (by positivity) (by
      have := mul_le_mul_of_nonneg_right h hRI; linarith)
  have t3 : 4 * Real.exp (-(b / 2)) / (b / 2) ^ 3 ≤ 32 / u ^ 3 := by
    have he : Real.exp (-(b / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have e1 : 4 * Real.exp (-(b / 2)) / (b / 2) ^ 3 = 32 * Real.exp (-(b / 2)) / b ^ 3 := by
      field_simp; ring
    rw [e1]
    apply div_le_div₀ (by norm_num) (by nlinarith [Real.exp_pos (-(b / 2))]) (by positivity)
    exact pow_le_pow_left₀ hu.le h 3
  have t20 : 0 ≤ Real.exp (-(b * r ^ I / 2)) := (Real.exp_pos _).le
  have t30 : 0 ≤ 4 * Real.exp (-(b / 2)) / (b / 2) ^ 3 := by positivity
  have := mul_le_mul t2 t3 t30 (by positivity)
  linarith

/-! ### lower staircase, base r -/

noncomputable def stairL (ℓ r : ℝ) (J : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range J, (Ioi (r ^ (j + 1))).indicator (fun _ => ℓ ^ 2 * (2 * (j : ℝ) + 1)) t

theorem stairL_le (ℓ r : ℝ) (hr : 1 < r) (hℓ0 : 0 ≤ ℓ) (hℓ : ℓ ≤ Real.log r) (t : ℝ) (ht : 0 < t) :
    ∀ J : ℕ, stairL ℓ r J t ≤ Real.log t ^ 2 ∧ (r ^ J < t → stairL ℓ r J t = ((J : ℝ) * ℓ) ^ 2) := by
  intro J
  induction J with
  | zero => exact ⟨by simp [stairL]; positivity, fun _ => by simp [stairL]⟩
  | succ J ih =>
    have hs : stairL ℓ r (J + 1) t = stairL ℓ r J t +
        (Ioi (r ^ (J + 1))).indicator (fun _ => ℓ ^ 2 * (2 * (J : ℝ) + 1)) t := by
      simp only [stairL, Finset.sum_range_succ]
    by_cases h : r ^ (J + 1) < t
    · have hJ : r ^ J < t := lt_of_le_of_lt (pow_le_pow_right₀ hr.le (Nat.le_succ J)) h
      have heq : stairL ℓ r (J + 1) t = (((J + 1 : ℕ) : ℝ) * ℓ) ^ 2 := by
        rw [hs, ih.2 hJ, indicator_of_mem (show t ∈ Ioi (r ^ (J + 1)) from h)]
        push_cast; ring
      refine ⟨?_, fun _ => heq⟩
      rw [heq]
      have h1 : ((J + 1 : ℕ) : ℝ) * ℓ ≤ Real.log (r ^ (J + 1)) := by
        rw [Real.log_pow]; exact mul_le_mul_of_nonneg_left hℓ (Nat.cast_nonneg _)
      have h2 : Real.log (r ^ (J + 1)) < Real.log t := Real.log_lt_log (by positivity) h
      exact pow_le_pow_left₀ (by positivity) (by linarith) 2
    · rw [hs, indicator_of_notMem (show t ∉ Ioi (r ^ (J + 1)) from h), add_zero]
      exact ⟨ih.1, fun h' => absurd h' h⟩

theorem w2_FL (b v ℓ r : ℝ) (J : ℕ) (hb : 0 < b) (h : b ≤ v) (hr : 1 < r) (hℓ0 : 0 ≤ ℓ)
    (hℓ : ℓ ≤ Real.log r) (hv8 : v * r ^ J ≤ 8) :
    (∑ j ∈ Finset.range J, ℓ ^ 2 * (2 * (j : ℝ) + 1) * (1 - v * r ^ (j + 1) / 8) ^ 8) / v ≤
      ∫ t in Ioi (1 : ℝ), Real.log t ^ 2 * Real.exp (-(b * t)) := by
  have hv : 0 < v := lt_of_lt_of_le hb h
  have hI : ∀ j ∈ Finset.range J, IntegrableOn
      ((Ioi (r ^ (j + 1))).indicator (fun t => ℓ ^ 2 * (2 * (j : ℝ) + 1) * Real.exp (-b * t))) (Ioi 1) :=
    fun j _ => ((integrableOn_exp_mul_Ioi (a := -b) (by linarith) 1).const_mul _).indicator measurableSet_Ioi
  have hfun : ∀ t, stairL ℓ r J t * Real.exp (-(b * t)) = ∑ j ∈ Finset.range J,
      (Ioi (r ^ (j + 1))).indicator (fun t => ℓ ^ 2 * (2 * (j : ℝ) + 1) * Real.exp (-b * t)) t := by
    intro t
    rw [stairL, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hm : t ∈ Ioi (r ^ (j + 1))
    · rw [indicator_of_mem hm, indicator_of_mem hm, neg_mul]
    · rw [indicator_of_notMem hm, indicator_of_notMem hm, zero_mul]
  have hsI : IntegrableOn (fun t => ∑ j ∈ Finset.range J,
      (Ioi (r ^ (j + 1))).indicator (fun t => ℓ ^ 2 * (2 * (j : ℝ) + 1) * Real.exp (-b * t)) t) (Ioi 1) :=
    integrable_finset_sum _ hI
  have hval : ∫ t in Ioi (1 : ℝ), stairL ℓ r J t * Real.exp (-(b * t)) =
      (∑ j ∈ Finset.range J, ℓ ^ 2 * (2 * (j : ℝ) + 1) * Real.exp (-b * r ^ (j + 1))) / b := by
    rw [setIntegral_congr_fun measurableSet_Ioi (fun t _ => hfun t), integral_finset_sum _ hI, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi,
      max_eq_right (one_le_pow₀ hr.le : (1 : ℝ) ≤ r ^ (j + 1)), integral_const_mul,
      integral_exp_mul_Ioi (by linarith : -b < 0)]
    field_simp
  have hst : (∑ j ∈ Finset.range J, ℓ ^ 2 * (2 * (j : ℝ) + 1) * Real.exp (-b * r ^ (j + 1))) / b ≤
      ∫ t in Ioi (1 : ℝ), Real.log t ^ 2 * Real.exp (-(b * t)) := by
    rw [← hval]
    refine setIntegral_mono_on ?_ (B761.logsq_integrable b hb) measurableSet_Ioi fun t ht => ?_
    · exact hsI.congr_fun (fun t _ => (hfun t).symm) measurableSet_Ioi
    · have ht0 : (0 : ℝ) < t := lt_trans one_pos ht
      exact mul_le_mul_of_nonneg_right (stairL_le ℓ r hr hℓ0 hℓ t ht0 J).1 (Real.exp_pos _).le
  refine le_trans ?_ hst
  have hr0 : (0 : ℝ) < r := by linarith
  have hterm : ∀ j ∈ Finset.range J, ℓ ^ 2 * (2 * (j : ℝ) + 1) * (1 - v * r ^ (j + 1) / 8) ^ 8
      ≤ ℓ ^ 2 * (2 * (j : ℝ) + 1) * Real.exp (-b * r ^ (j + 1)) := by
    intro j hj
    have hjJ : j + 1 ≤ J := Finset.mem_range.mp hj
    have hX0 : (0 : ℝ) < r ^ (j + 1) := by positivity
    have hXJ : v * r ^ (j + 1) ≤ 8 :=
      le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr.le hjJ) hv.le) hv8
    have hP0 : 0 ≤ 1 - v * r ^ (j + 1) / 8 := by linarith
    have e : Real.exp (-b * r ^ (j + 1)) = Real.exp (-(b * r ^ (j + 1)) / 8) ^ 8 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have h1 : 1 - v * r ^ (j + 1) / 8 ≤ Real.exp (-(b * r ^ (j + 1)) / 8) := by
      have := Real.add_one_le_exp (-(b * r ^ (j + 1)) / 8)
      have : b * r ^ (j + 1) ≤ v * r ^ (j + 1) := mul_le_mul_of_nonneg_right h hX0.le
      linarith
    rw [e]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hP0 h1 8) (by positivity)
  have hS := Finset.sum_le_sum hterm
  have hS0 : 0 ≤ ∑ j ∈ Finset.range J, ℓ ^ 2 * (2 * (j : ℝ) + 1) * Real.exp (-b * r ^ (j + 1)) :=
    Finset.sum_nonneg fun j _ => by positivity
  calc (∑ j ∈ Finset.range J, ℓ ^ 2 * (2 * (j : ℝ) + 1) * (1 - v * r ^ (j + 1) / 8) ^ 8) / v
      ≤ (∑ j ∈ Finset.range J, ℓ ^ 2 * (2 * (j : ℝ) + 1) * Real.exp (-b * r ^ (j + 1))) / v :=
        div_le_div_of_nonneg_right hS hv.le
    _ ≤ _ := div_le_div_of_nonneg_left hS0 hb h

/-! ### log (6/5) bounds -/

theorem log65_lo : (1822 / 10000 : ℝ) ≤ Real.log (6 / 5) := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have e : Real.exp (1822 / 10000) = Real.exp (1822 / 10000 / 256) ^ 256 := by
    rw [← Real.exp_nat_mul]; norm_num
  have h1 : Real.exp (1822 / 10000 / 256) ≤ 1 / (1 - 1822 / 10000 / 256) := by
    have := Real.add_one_le_exp (-(1822 / 10000 / 256))
    rw [Real.exp_neg] at this
    have hp := Real.exp_pos (1822 / 10000 / 256)
    rw [le_div_iff₀ (by norm_num)]
    have : (1 - 1822 / 10000 / 256) ≤ (Real.exp (1822 / 10000 / 256))⁻¹ := by linarith
    calc Real.exp (1822 / 10000 / 256) * (1 - 1822 / 10000 / 256)
        ≤ Real.exp (1822 / 10000 / 256) * (Real.exp (1822 / 10000 / 256))⁻¹ :=
          mul_le_mul_of_nonneg_left this hp.le
      _ = 1 := by field_simp
  rw [e]
  calc Real.exp (1822 / 10000 / 256) ^ 256 ≤ (1 / (1 - 1822 / 10000 / 256)) ^ 256 :=
        pow_le_pow_left₀ (Real.exp_pos _).le h1 256
    _ ≤ 6 / 5 := by norm_num

theorem log65_hi : Real.log (6 / 5) ≤ (1825 / 10000 : ℝ) := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have h1 : 1 + 1825 / 10000 / 256 ≤ Real.exp (1825 / 10000 / 256) := by
    have := Real.add_one_le_exp (1825 / 10000 / 256); linarith
  have e : Real.exp (1825 / 10000) = Real.exp (1825 / 10000 / 256) ^ 256 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [e]
  calc (6 / 5 : ℝ) ≤ (1 + 1825 / 10000 / 256) ^ 256 := by norm_num
    _ ≤ Real.exp (1825 / 10000 / 256) ^ 256 := pow_le_pow_left₀ (by norm_num) h1 256

end FW



/-! ### E761 numeric certificate: Λ''(1)/2 = ∫_(1,∞) log² t · F t ≥ 3000 > 0 (head K = 7799, staircase w(0) ≥ 24062,
closed-form tail < 3000). Coefficients a_m = (m/761)·a_m(32a) checked by `decide +kernel`. -/
set_option maxRecDepth 400000
set_option synthInstance.maxSize 1000000
set_option synthInstance.maxHeartbeats 0
namespace B761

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

def chiT761 : List ℤ := [0, 1, 1, -1, 1, 1, -1, -1, 1, 1, 1, -1, -1, -1, -1, -1, 1, 1, 1, 1, 1, 1, -1, 1, -1, 1, -1, -1, -1, 1, -1, -1, 1, 1, 1, -1, 1, 1, 1, 1, 1, 1, 1, -1, -1, 1, 1, 1, -1, 1, 1, -1, -1, -1, -1, -1, -1, -1, 1, 1, -1, -1, -1, -1, 1, -1, 1, 1, 1, -1, -1, -1, 1, -1, 1, -1, 1, 1, 1, 1, 1, 1, 1, -1, 1, 1, -1, -1, -1, 1, 1, 1, 1, 1, 1, 1, -1, -1, 1, -1, 1, 1, -1, -1, -1, 1, -1, 1, -1, -1, -1, -1, -1, 1, -1, 1, 1, -1, 1, -1, -1, 1, -1, -1, -1, 1, -1, -1, 1, 1, -1, -1, 1, -1, 1, -1, 1, 1, -1, 1, -1, -1, -1, 1, 1, 1, -1, -1, 1, 1, -1, -1, 1, 1, 1, -1, 1, -1, 1, 1, 1, -1, 1, -1, 1, 1, -1, 1, 1, 1, 1, 1, -1, -1, -1, -1, -1, -1, 1, 1, 1, 1, 1, 1, 1, 1, 1, -1, 1, 1, 1, -1, -1, -1, -1, 1, 1, -1, -1, -1, 1, -1, 1, -1, -1, 1, -1, 1, -1, -1, 1, -1, -1, 1, 1, -1, -1, 1, -1, 1, -1, -1, -1, -1, -1, 1, 1, -1, -1, -1, 1, -1, 1, 1, -1, 1, 1, -1, -1, 1, -1, -1, 1, -1, -1, 1, -1, -1, -1, 1, 1, -1, -1, -1, -1, -1, 1, -1, 1, -1, -1, 1, -1, 1, 1, -1, -1, -1, 1, -1, -1, 1, 1, -1, 1, -1, -1, 1, 1, -1, -1, -1, -1, 1, -1, -1, 1, -1, 1, 1, 1, 1, -1, -1, -1, 1, 1, 1, 1, -1, -1, 1, -1, -1, 1, -1, 1, -1, 1, 1, -1, 1, 1, -1, -1, -1, 1, -1, 1, -1, 1, -1, -1, 1, 1, -1, -1, 1, 1, -1, 1, -1, -1, 1, 1, 1, 1, -1, 1, -1, 1, 1, 1, -1, -1, -1, -1, 1, -1, -1, -1, 1, -1, -1, -1, -1, 1, 1, 1, -1, 1, 1, 1, -1, 1, -1, 1, -1, 1, 1, 1, 1, 1, -1, -1, -1, 1, -1, 1, -1, 1, 1, -1, 1, -1, 1, -1, -1, -1, 1, 1, 1, 1, 1, -1, 1, -1, 1, -1, 1, 1, 1, -1, 1, 1, 1, -1, -1, -1, -1, 1, -1, -1, -1, 1, -1, -1, -1, -1, 1, 1, 1, -1, 1, -1, 1, 1, 1, 1, -1, -1, 1, -1, 1, 1, -1, -1, 1, 1, -1, -1, 1, -1, 1, -1, 1, -1, -1, -1, 1, 1, -1, 1, 1, -1, 1, -1, 1, -1, -1, 1, -1, -1, 1, 1, 1, 1, -1, -1, -1, 1, 1, 1, 1, -1, 1, -1, -1, 1, -1, -1, -1, -1, 1, 1, -1, -1, 1, -1, 1, 1, -1, -1, 1, -1, -1, -1, 1, 1, -1, 1, -1, -1, 1, -1, 1, -1, -1, -1, -1, -1, 1, 1, -1, -1, -1, 1, -1, -1, 1, -1, -1, 1, -1, -1, 1, 1, -1, 1, 1, -1, 1, -1, -1, -1, 1, 1, -1, -1, -1, -1, -1, 1, -1, 1, -1, -1, 1, 1, -1, -1, 1, -1, -1, 1, -1, 1, -1, -1, 1, -1, 1, -1, -1, -1, 1, 1, -1, -1, -1, -1, 1, 1, 1, -1, 1, 1, 1, 1, 1, 1, 1, 1, 1, -1, -1, -1, -1, -1, -1, 1, 1, 1, 1, 1, -1, 1, 1, -1, 1, -1, 1, 1, 1, -1, 1, -1, 1, 1, 1, -1, -1, 1, 1, -1, -1, 1, 1, 1, -1, -1, -1, 1, -1, 1, 1, -1, 1, -1, 1, -1, -1, 1, 1, -1, -1, 1, -1, -1, -1, 1, -1, -1, 1, -1, 1, 1, -1, 1, -1, -1, -1, -1, -1, 1, -1, 1, -1, -1, -1, 1, 1, -1, 1, -1, -1, 1, 1, 1, 1, 1, 1, 1, -1, -1, -1, 1, 1, -1, 1, 1, 1, 1, 1, 1, 1, -1, 1, -1, 1, -1, -1, -1, 1, 1, 1, -1, 1, -1, -1, -1, -1, 1, 1, -1, -1, -1, -1, -1, -1, -1, 1, 1, -1, 1, 1, 1, -1, -1, 1, 1, 1, 1, 1, 1, 1, -1, 1, 1, 1, -1, -1, 1, -1, -1, -1, 1, -1, 1, -1, 1, 1, 1, 1, 1, 1, -1, -1, -1, -1, -1, 1, 1, 1, -1, -1, 1, 1, -1, 1, 1]
def chi761 (m : ℕ) : ℤ := chiT761.getD (m % 761) 0
def cF761 (m : ℕ) : ℤ := chi761 m * hcS m (Nat.sqrt m)

theorem jac761 (m : ℕ) : jacobiSym (m : ℤ) 761 = chi761 m := by
  rw [jacobiSym.mod_left]
  have e : ((m : ℤ) % ((761 : ℕ) : ℤ)) = ((m % 761 : ℕ) : ℤ) := by omega
  have e2 : chi761 m = chi761 (m % 761) := by simp only [chi761, Nat.mod_mod]
  rw [e, e2]
  have hr := Nat.mod_lt m (by norm_num : 761 > 0)
  generalize m % 761 = r at hr ⊢
  interval_cases r <;> norm_num [chi761, chiT761]

theorem aval761 (m : ℕ) (hm : m ≠ 0) : (EnT41.EnQ 761).LFunction m = cF761 m := by
  haveI : Fact (Nat.Prime 761) := ⟨by norm_num⟩
  have h : (EnT41.EnQ 761).LFunction m = jacobiSym (m : ℤ) 761 * E32Q.LFunction m := by
    rw [← EnT41.χn_eq_jacobiSym 761 m]
    exact EnT41.En_coeff_match_chi 761 (by norm_num) m hm
  rw [h, E32_LFunction_eq_hc, jac761, hc_fast, hcF_eq_hcS]
  rfl

theorem cv761_1 : cF761 1 = 1 := by decide +kernel
theorem cv761_5 : cF761 5 = -2 := by decide +kernel
theorem cv761_9 : cF761 9 = -3 := by decide +kernel
theorem cv761_13 : cF761 13 = -6 := by decide +kernel
theorem cv761_17 : cF761 17 = 2 := by decide +kernel
theorem cv761_25 : cF761 25 = -1 := by decide +kernel
theorem cv761_29 : cF761 29 = -10 := by decide +kernel
theorem cv761_37 : cF761 37 = -2 := by decide +kernel
theorem cv761_41 : cF761 41 = 10 := by decide +kernel
theorem cv761_45 : cF761 45 = 6 := by decide +kernel
theorem cv761_49 : cF761 49 = -7 := by decide +kernel
theorem cv761_53 : cF761 53 = -14 := by decide +kernel
theorem cv761_61 : cF761 61 = 10 := by decide +kernel
theorem cv761_65 : cF761 65 = 12 := by decide +kernel
theorem cv761_73 : cF761 73 = 6 := by decide +kernel
theorem cv761_81 : cF761 81 = 9 := by decide +kernel
theorem cv761_85 : cF761 85 = -4 := by decide +kernel
theorem cv761_89 : cF761 89 = 10 := by decide +kernel
theorem cv761_97 : cF761 97 = -18 := by decide +kernel
theorem cv761_101 : cF761 101 = -2 := by decide +kernel
theorem cv761_109 : cF761 109 = -6 := by decide +kernel
theorem cv761_113 : cF761 113 = -14 := by decide +kernel
theorem cv761_117 : cF761 117 = 18 := by decide +kernel
theorem cv761_121 : cF761 121 = -11 := by decide +kernel
theorem cv761_125 : cF761 125 = 12 := by decide +kernel
theorem cv761_137 : cF761 137 = -22 := by decide +kernel
theorem cv761_145 : cF761 145 = 20 := by decide +kernel
theorem cv761_149 : cF761 149 = 14 := by decide +kernel
theorem cv761_153 : cF761 153 = -6 := by decide +kernel
theorem cv761_157 : cF761 157 = -22 := by decide +kernel
theorem cv761_169 : cF761 169 = 23 := by decide +kernel
theorem cv761_173 : cF761 173 = 26 := by decide +kernel
theorem cv761_181 : cF761 181 = -18 := by decide +kernel
theorem cv761_185 : cF761 185 = 4 := by decide +kernel
theorem cv761_193 : cF761 193 = 14 := by decide +kernel
theorem cv761_197 : cF761 197 = 2 := by decide +kernel
theorem cv761_205 : cF761 205 = -20 := by decide +kernel
theorem cv761_221 : cF761 221 = -12 := by decide +kernel
theorem cv761_225 : cF761 225 = 3 := by decide +kernel
theorem cv761_229 : cF761 229 = -30 := by decide +kernel
theorem cv761_233 : cF761 233 = 26 := by decide +kernel
theorem cv761_241 : cF761 241 = 30 := by decide +kernel
theorem cv761_245 : cF761 245 = 14 := by decide +kernel
theorem cv761_257 : cF761 257 = -2 := by decide +kernel
theorem cv761_261 : cF761 261 = 30 := by decide +kernel
theorem cv761_265 : cF761 265 = 28 := by decide +kernel
theorem cv761_269 : cF761 269 = 26 := by decide +kernel
theorem cv761_277 : cF761 277 = -18 := by decide +kernel
theorem cv761_281 : cF761 281 = -10 := by decide +kernel
theorem cv761_289 : cF761 289 = -13 := by decide +kernel
theorem cv761_293 : cF761 293 = 34 := by decide +kernel
theorem cv761_305 : cF761 305 = -20 := by decide +kernel
theorem cv761_313 : cF761 313 = -26 := by decide +kernel
theorem cv761_317 : cF761 317 = -22 := by decide +kernel
theorem cv761_337 : cF761 337 = -18 := by decide +kernel
theorem cv761_353 : cF761 353 = -34 := by decide +kernel
theorem cv761_361 : cF761 361 = -19 := by decide +kernel
theorem cv761_365 : cF761 365 = -12 := by decide +kernel
theorem cv761_369 : cF761 369 = -30 := by decide +kernel
theorem cv761_373 : cF761 373 = -14 := by decide +kernel
theorem cv761_389 : cF761 389 = -34 := by decide +kernel
theorem cv761_405 : cF761 405 = -18 := by decide +kernel
theorem cv761_425 : cF761 425 = -2 := by decide +kernel
theorem cv761_445 : cF761 445 = -20 := by decide +kernel
theorem cv761_449 : cF761 449 = -14 := by decide +kernel
theorem cv761_461 : cF761 461 = -38 := by decide +kernel
theorem cv761_493 : cF761 493 = -20 := by decide +kernel
theorem cv761_529 : cF761 529 = -23 := by decide +kernel
theorem cv761_533 : cF761 533 = -60 := by decide +kernel
theorem cv761_549 : cF761 549 = -30 := by decide +kernel
theorem cv761_557 : cF761 557 = -38 := by decide +kernel
theorem cv761_569 : cF761 569 = -26 := by decide +kernel
theorem cv761_585 : cF761 585 = -36 := by decide +kernel
theorem cv761_593 : cF761 593 = -46 := by decide +kernel
theorem cv761_613 : cF761 613 = -34 := by decide +kernel
theorem cv761_617 : cF761 617 = -38 := by decide +kernel
theorem cv761_625 : cF761 625 = -19 := by decide +kernel
theorem cv761_629 : cF761 629 = -4 := by decide +kernel
theorem cv761_641 : cF761 641 = -50 := by decide +kernel
theorem cv761_657 : cF761 657 = -18 := by decide +kernel
theorem cv761_661 : cF761 661 = -50 := by decide +kernel
theorem cv761_677 : cF761 677 = -2 := by decide +kernel
theorem cv761_709 : cF761 709 = -30 := by decide +kernel
theorem cv761_729 : cF761 729 = -27 := by decide +kernel
theorem cv761_733 : cF761 733 = -54 := by decide +kernel
theorem cv761_745 : cF761 745 = -28 := by decide +kernel
theorem cv761_757 : cF761 757 = -18 := by decide +kernel
theorem cv761_793 : cF761 793 = -60 := by decide +kernel
theorem cv761_801 : cF761 801 = -30 := by decide +kernel
theorem cv761_809 : cF761 809 = -10 := by decide +kernel
theorem cv761_833 : cF761 833 = -14 := by decide +kernel
theorem cv761_845 : cF761 845 = -46 := by decide +kernel
theorem cv761_857 : cF761 857 = -58 := by decide +kernel
theorem cv761_865 : cF761 865 = -52 := by decide +kernel
theorem cv761_877 : cF761 877 = -58 := by decide +kernel
theorem cv761_881 : cF761 881 = -50 := by decide +kernel
theorem cv761_901 : cF761 901 = -28 := by decide +kernel
theorem cv761_929 : cF761 929 = -46 := by decide +kernel
theorem cv761_941 : cF761 941 = -58 := by decide +kernel
theorem cv761_949 : cF761 949 = -36 := by decide +kernel
theorem cv761_953 : cF761 953 = -26 := by decide +kernel
theorem cv761_961 : cF761 961 = -31 := by decide +kernel
theorem cv761_965 : cF761 965 = -28 := by decide +kernel
theorem cv761_985 : cF761 985 = -4 := by decide +kernel
theorem cv761_1013 : cF761 1013 = -46 := by decide +kernel
theorem cv761_1021 : cF761 1021 = -22 := by decide +kernel
theorem cv761_1025 : cF761 1025 = -10 := by decide +kernel
theorem cv761_1033 : cF761 1033 = -6 := by decide +kernel
theorem cv761_1053 : cF761 1053 = -54 := by decide +kernel
theorem cv761_1061 : cF761 1061 = -62 := by decide +kernel
theorem cv761_1069 : cF761 1069 = -26 := by decide +kernel
theorem cv761_1117 : cF761 1117 = -42 := by decide +kernel
theorem cv761_1125 : cF761 1125 = -36 := by decide +kernel
theorem cv761_1129 : cF761 1129 = -54 := by decide +kernel
theorem cv761_1157 : cF761 1157 = -60 := by decide +kernel
theorem cv761_1165 : cF761 1165 = -52 := by decide +kernel
theorem cv761_1181 : cF761 1181 = -10 := by decide +kernel
theorem cv761_1189 : cF761 1189 = -100 := by decide +kernel
theorem cv761_1193 : cF761 1193 = -26 := by decide +kernel
theorem cv761_1201 : cF761 1201 = -50 := by decide +kernel
theorem cv761_1205 : cF761 1205 = -60 := by decide +kernel
theorem cv761_1229 : cF761 1229 = -70 := by decide +kernel
theorem cv761_1289 : cF761 1289 = -70 := by decide +kernel
theorem cv761_1305 : cF761 1305 = -60 := by decide +kernel
theorem cv761_1321 : cF761 1321 = -10 := by decide +kernel
theorem cv761_1341 : cF761 1341 = -42 := by decide +kernel
theorem cv761_1345 : cF761 1345 = -52 := by decide +kernel
theorem cv761_1369 : cF761 1369 = -33 := by decide +kernel
theorem cv761_1373 : cF761 1373 = -74 := by decide +kernel
theorem cv761_1381 : cF761 1381 = -30 := by decide +kernel
theorem cv761_1453 : cF761 1453 = -6 := by decide +kernel
theorem cv761_1465 : cF761 1465 = -68 := by decide +kernel
theorem cv761_1481 : cF761 1481 = -70 := by decide +kernel
theorem cv761_1517 : cF761 1517 = -20 := by decide +kernel
theorem cv761_1521 : cF761 1521 = -69 := by decide +kernel
theorem cv761_1525 : cF761 1525 = -10 := by decide +kernel
theorem cv761_1549 : cF761 1549 = -70 := by decide +kernel
theorem cv761_1557 : cF761 1557 = -78 := by decide +kernel
theorem cv761_1613 : cF761 1613 = -26 := by decide +kernel
theorem cv761_1621 : cF761 1621 = -78 := by decide +kernel
theorem cv761_1625 : cF761 1625 = -72 := by decide +kernel
theorem cv761_1649 : cF761 1649 = -36 := by decide +kernel
theorem cv761_1665 : cF761 1665 = -12 := by decide +kernel
theorem cv761_1669 : cF761 1669 = -30 := by decide +kernel
theorem cv761_1693 : cF761 1693 = -74 := by decide +kernel
theorem cv761_1697 : cF761 1697 = -82 := by decide +kernel
theorem cv761_1709 : cF761 1709 = -70 := by decide +kernel
theorem cv761_1717 : cF761 1717 = -4 := by decide +kernel
theorem cv761_1737 : cF761 1737 = -42 := by decide +kernel
theorem cv761_1741 : cF761 1741 = -58 := by decide +kernel
theorem cv761_1745 : cF761 1745 = -20 := by decide +kernel
theorem cv761_1769 : cF761 1769 = -100 := by decide +kernel
theorem cv761_1773 : cF761 1773 = -6 := by decide +kernel
theorem cv761_1825 : cF761 1825 = -6 := by decide +kernel
theorem cv761_1849 : cF761 1849 = -43 := by decide +kernel
theorem cv761_1853 : cF761 1853 = -12 := by decide +kernel
theorem cv761_1861 : cF761 1861 = -62 := by decide +kernel
theorem cv761_1885 : cF761 1885 = -120 := by decide +kernel
theorem cv761_1889 : cF761 1889 = -34 := by decide +kernel
theorem cv761_1901 : cF761 1901 = -70 := by decide +kernel
theorem cv761_1913 : cF761 1913 = -86 := by decide +kernel
theorem cv761_1921 : cF761 1921 = -28 := by decide +kernel
theorem cv761_1937 : cF761 1937 = -84 := by decide +kernel
theorem cv761_1973 : cF761 1973 = -46 := by decide +kernel
theorem cv761_1985 : cF761 1985 = -76 := by decide +kernel
theorem cv761_1993 : cF761 1993 = -86 := by decide +kernel
theorem cv761_1997 : cF761 1997 = -58 := by decide +kernel
theorem cv761_2005 : cF761 2005 = -4 := by decide +kernel
theorem cv761_2009 : cF761 2009 = -70 := by decide +kernel
theorem cv761_2017 : cF761 2017 = -18 := by decide +kernel
theorem cv761_2025 : cF761 2025 = -9 := by decide +kernel
theorem cv761_2045 : cF761 2045 = -12 := by decide +kernel
theorem cv761_2053 : cF761 2053 = -34 := by decide +kernel
theorem cv761_2057 : cF761 2057 = -22 := by decide +kernel
theorem cv761_2069 : cF761 2069 = -50 := by decide +kernel
theorem cv761_2089 : cF761 2089 = -90 := by decide +kernel
theorem cv761_2097 : cF761 2097 = -78 := by decide +kernel
theorem cv761_2105 : cF761 2105 = -60 := by decide +kernel
theorem cv761_2117 : cF761 2117 = -60 := by decide +kernel
theorem cv761_2129 : cF761 2129 = -46 := by decide +kernel
theorem cv761_2137 : cF761 2137 = -58 := by decide +kernel
theorem cv761_2153 : cF761 2153 = -74 := by decide +kernel
theorem cv761_2165 : cF761 2165 = -68 := by decide +kernel
theorem cv761_2169 : cF761 2169 = -90 := by decide +kernel
theorem cv761_2173 : cF761 2173 = -140 := by decide +kernel
theorem cv761_2197 : cF761 2197 = -60 := by decide +kernel
theorem cv761_2205 : cF761 2205 = -42 := by decide +kernel
theorem cv761_2209 : cF761 2209 = -47 := by decide +kernel
theorem cv761_2213 : cF761 2213 = -94 := by decide +kernel
theorem cv761_2225 : cF761 2225 = -10 := by decide +kernel
theorem cv761_2249 : cF761 2249 = -156 := by decide +kernel
theorem cv761_2257 : cF761 2257 = -20 := by decide +kernel
theorem cv761_2273 : cF761 2273 = -94 := by decide +kernel
theorem cv761_2285 : cF761 2285 = -84 := by decide +kernel
theorem cv761_2309 : cF761 2309 = -94 := by decide +kernel
theorem cv761_2329 : cF761 2329 = -44 := by decide +kernel
theorem cv761_2349 : cF761 2349 = -90 := by decide +kernel
theorem cv761_2357 : cF761 2357 = -82 := by decide +kernel
theorem cv761_2385 : cF761 2385 = -84 := by decide +kernel
theorem cv761_2393 : cF761 2393 = -74 := by decide +kernel
theorem cv761_2405 : cF761 2405 = -24 := by decide +kernel
theorem cv761_2421 : cF761 2421 = -78 := by decide +kernel
theorem cv761_2437 : cF761 2437 = -98 := by decide +kernel
theorem cv761_2477 : cF761 2477 = -38 := by decide +kernel
theorem cv761_2509 : cF761 2509 = -84 := by decide +kernel
theorem cv761_2545 : cF761 2545 = -20 := by decide +kernel
theorem cv761_2549 : cF761 2549 = -14 := by decide +kernel
theorem cv761_2557 : cF761 2557 = -42 := by decide +kernel
theorem cv761_2561 : cF761 2561 = -12 := by decide +kernel
theorem cv761_2581 : cF761 2581 = -100 := by decide +kernel
theorem cv761_2593 : cF761 2593 = -34 := by decide +kernel
theorem cv761_2605 : cF761 2605 = -44 := by decide +kernel
theorem cv761_2617 : cF761 2617 = -102 := by decide +kernel
theorem cv761_2637 : cF761 2637 = -102 := by decide +kernel
theorem cv761_2657 : cF761 2657 = -98 := by decide +kernel
theorem cv761_2669 : cF761 2669 = -44 := by decide +kernel
theorem cv761_2677 : cF761 2677 = -78 := by decide +kernel
theorem cv761_2689 : cF761 2689 = -66 := by decide +kernel
theorem cv761_2701 : cF761 2701 = -12 := by decide +kernel
theorem cv761_2705 : cF761 2705 = -84 := by decide +kernel
theorem cv761_2729 : cF761 2729 = -10 := by decide +kernel
theorem cv761_2753 : cF761 2753 = -14 := by decide +kernel
theorem cv761_2777 : cF761 2777 = -58 := by decide +kernel
theorem cv761_2797 : cF761 2797 = -102 := by decide +kernel
theorem cv761_2801 : cF761 2801 = -98 := by decide +kernel
theorem cv761_2837 : cF761 2837 = -82 := by decide +kernel
theorem cv761_2885 : cF761 2885 = -4 := by decide +kernel
theorem cv761_2925 : cF761 2925 = -18 := by decide +kernel
theorem cv761_2969 : cF761 2969 = -74 := by decide +kernel
theorem cv761_2989 : cF761 2989 = -70 := by decide +kernel
theorem cv761_2997 : cF761 2997 = -18 := by decide +kernel
theorem cv761_3005 : cF761 3005 = -20 := by decide +kernel
theorem cv761_3029 : cF761 3029 = -156 := by decide +kernel
theorem cv761_3037 : cF761 3037 = -22 := by decide +kernel
theorem cv761_3077 : cF761 3077 = -36 := by decide +kernel
theorem cv761_3089 : cF761 3089 = -110 := by decide +kernel
theorem cv761_3109 : cF761 3109 = -94 := by decide +kernel
theorem cv761_3121 : cF761 3121 = -78 := by decide +kernel
theorem cv761_3125 : cF761 3125 = -22 := by decide +kernel
theorem cv761_3133 : cF761 3133 = -180 := by decide +kernel
theorem cv761_3141 : cF761 3141 = -30 := by decide +kernel
theorem cv761_3169 : cF761 3169 = -110 := by decide +kernel
theorem cv761_3181 : cF761 3181 = -90 := by decide +kernel
theorem cv761_3185 : cF761 3185 = -84 := by decide +kernel
theorem cv761_3217 : cF761 3217 = -18 := by decide +kernel
theorem cv761_3221 : cF761 3221 = -110 := by decide +kernel
theorem cv761_3233 : cF761 3233 = -140 := by decide +kernel
theorem cv761_3257 : cF761 3257 = -22 := by decide +kernel
theorem cv761_3265 : cF761 3265 = -52 := by decide +kernel
theorem cv761_3293 : cF761 3293 = -20 := by decide +kernel
theorem cv761_3313 : cF761 3313 = -114 := by decide +kernel
theorem cv761_3329 : cF761 3329 = -50 := by decide +kernel
theorem cv761_3365 : cF761 3365 = -92 := by decide +kernel
theorem cv761_3373 : cF761 3373 = -6 := by decide +kernel
theorem cv761_3393 : cF761 3393 = -180 := by decide +kernel
theorem cv761_3433 : cF761 3433 = -54 := by decide +kernel
theorem cv761_3445 : cF761 3445 = -168 := by decide +kernel
theorem cv761_3449 : cF761 3449 = -86 := by decide +kernel
theorem cv761_3461 : cF761 3461 = -62 := by decide +kernel
theorem cv761_3469 : cF761 3469 = -90 := by decide +kernel
theorem cv761_3481 : cF761 3481 = -59 := by decide +kernel
theorem cv761_3485 : cF761 3485 = -40 := by decide +kernel
theorem cv761_3497 : cF761 3497 = -156 := by decide +kernel
theorem cv761_3505 : cF761 3505 = -20 := by decide +kernel
theorem cv761_3533 : cF761 3533 = -26 := by decide +kernel
theorem cv761_3541 : cF761 3541 = -50 := by decide +kernel
theorem cv761_3573 : cF761 3573 = -114 := by decide +kernel
theorem cv761_3577 : cF761 3577 = -42 := by decide +kernel
theorem cv761_3581 : cF761 3581 = -118 := by decide +kernel
theorem cv761_3593 : cF761 3593 = -106 := by decide +kernel
theorem cv761_3609 : cF761 3609 = -6 := by decide +kernel
theorem cv761_3613 : cF761 3613 = -86 := by decide +kernel
theorem cv761_3625 : cF761 3625 = -120 := by decide +kernel
theorem cv761_3681 : cF761 3681 = -18 := by decide +kernel
theorem cv761_3697 : cF761 3697 = -98 := by decide +kernel
theorem cv761_3701 : cF761 3701 = -110 := by decide +kernel
theorem cv761_3725 : cF761 3725 = -14 := by decide +kernel
theorem cv761_3733 : cF761 3733 = -114 := by decide +kernel
theorem cv761_3761 : cF761 3761 = -50 := by decide +kernel
theorem cv761_3789 : cF761 3789 = -90 := by decide +kernel
theorem cv761_3793 : cF761 3793 = -66 := by decide +kernel
theorem cv761_3797 : cF761 3797 = -82 := by decide +kernel
theorem cv761_3809 : cF761 3809 = -204 := by decide +kernel
theorem cv761_3821 : cF761 3821 = -122 := by decide +kernel
theorem cv761_3833 : cF761 3833 = -106 := by decide +kernel
theorem cv761_3845 : cF761 3845 = -100 := by decide +kernel
theorem cv761_3853 : cF761 3853 = -6 := by decide +kernel
theorem cv761_3865 : cF761 3865 = -68 := by decide +kernel
theorem cv761_3869 : cF761 3869 = -84 := by decide +kernel
theorem cv761_3881 : cF761 3881 = -118 := by decide +kernel
theorem cv761_3893 : cF761 3893 = -60 := by decide +kernel
theorem cv761_3897 : cF761 3897 = -102 := by decide +kernel
theorem cv761_3969 : cF761 3969 = -63 := by decide +kernel
theorem cv761_3977 : cF761 3977 = -180 := by decide +kernel
theorem cv761_3985 : cF761 3985 = -44 := by decide +kernel
theorem cv761_3989 : cF761 3989 = -50 := by decide +kernel
theorem cv761_4021 : cF761 4021 = -78 := by decide +kernel
theorem cv761_4105 : cF761 4105 = -100 := by decide +kernel
theorem cv761_4113 : cF761 4113 = -126 := by decide +kernel
theorem cv761_4129 : cF761 4129 = -46 := by decide +kernel
theorem cv761_4133 : cF761 4133 = -34 := by decide +kernel
theorem cv761_4141 : cF761 4141 = -20 := by decide +kernel
theorem cv761_4145 : cF761 4145 = -108 := by decide +kernel
theorem cv761_4157 : cF761 4157 = -118 := by decide +kernel
theorem cv761_4205 : cF761 4205 = -142 := by decide +kernel
theorem cv761_4225 : cF761 4225 = -23 := by decide +kernel
theorem cv761_4241 : cF761 4241 = -130 := by decide +kernel
theorem cv761_4265 : cF761 4265 = -92 := by decide +kernel
theorem cv761_4273 : cF761 4273 = -114 := by decide +kernel
theorem cv761_4293 : cF761 4293 = -126 := by decide +kernel
theorem cv761_4297 : cF761 4297 = -122 := by decide +kernel
theorem cv761_4321 : cF761 4321 = -140 := by decide +kernel
theorem cv761_4325 : cF761 4325 = -26 := by decide +kernel
theorem cv761_4329 : cF761 4329 = -36 := by decide +kernel
theorem cv761_4337 : cF761 4337 = -98 := by decide +kernel
theorem cv761_4361 : cF761 4361 = -70 := by decide +kernel
theorem cv761_4365 : cF761 4365 = -108 := by decide +kernel
theorem cv761_4369 : cF761 4369 = -4 := by decide +kernel
theorem cv761_4373 : cF761 4373 = -46 := by decide +kernel
theorem cv761_4397 : cF761 4397 = -122 := by decide +kernel
theorem cv761_4409 : cF761 4409 = -106 := by decide +kernel
theorem cv761_4421 : cF761 4421 = -130 := by decide +kernel
theorem cv761_4469 : cF761 4469 = -60 := by decide +kernel
theorem cv761_4489 : cF761 4489 = -67 := by decide +kernel
theorem cv761_4493 : cF761 4493 = -134 := by decide +kernel
theorem cv761_4517 : cF761 4517 = -98 := by decide +kernel
theorem cv761_4537 : cF761 4537 = -60 := by decide +kernel
theorem cv761_4545 : cF761 4545 = -12 := by decide +kernel
theorem cv761_4549 : cF761 4549 = -130 := by decide +kernel
theorem cv761_4561 : cF761 4561 = -62 := by decide +kernel
theorem cv761_4581 : cF761 4581 = -30 := by decide +kernel
theorem cv761_4625 : cF761 4625 = -24 := by decide +kernel
theorem cv761_4633 : cF761 4633 = -140 := by decide +kernel
theorem cv761_4637 : cF761 4637 = -118 := by decide +kernel
theorem cv761_4649 : cF761 4649 = -10 := by decide +kernel
theorem cv761_4657 : cF761 4657 = -78 := by decide +kernel
theorem cv761_4673 : cF761 4673 = -14 := by decide +kernel
theorem cv761_4685 : cF761 4685 = -76 := by decide +kernel
theorem cv761_4689 : cF761 4689 = -66 := by decide +kernel
theorem cv761_4709 : cF761 4709 = -36 := by decide +kernel
theorem cv761_4717 : cF761 4717 = -140 := by decide +kernel
theorem cv761_4721 : cF761 4721 = -50 := by decide +kernel
theorem cv761_4729 : cF761 4729 = -90 := by decide +kernel
theorem cv761_4733 : cF761 4733 = -74 := by decide +kernel
theorem cv761_4777 : cF761 4777 = -20 := by decide +kernel
theorem cv761_4789 : cF761 4789 = -110 := by decide +kernel
theorem cv761_4793 : cF761 4793 = -26 := by decide +kernel
theorem cv761_4813 : cF761 4813 = -134 := by decide +kernel
theorem cv761_4817 : cF761 4817 = -82 := by decide +kernel
theorem cv761_4825 : cF761 4825 = -14 := by decide +kernel
theorem cv761_4861 : cF761 4861 = -138 := by decide +kernel
theorem cv761_4869 : cF761 4869 = -126 := by decide +kernel
theorem cv761_4877 : cF761 4877 = -122 := by decide +kernel
theorem cv761_4885 : cF761 4885 = -124 := by decide +kernel
theorem cv761_4889 : cF761 4889 = -134 := by decide +kernel
theorem cv761_4901 : cF761 4901 = -230 := by decide +kernel
theorem cv761_4905 : cF761 4905 = -36 := by decide +kernel
theorem cv761_4909 : cF761 4909 = -6 := by decide +kernel
theorem cv761_4913 : cF761 4913 = -60 := by decide +kernel
theorem cv761_4925 : cF761 4925 = -2 := by decide +kernel
theorem cv761_4957 : cF761 4957 = -138 := by decide +kernel
theorem cv761_4961 : cF761 4961 = -110 := by decide +kernel
theorem cv761_4973 : cF761 4973 = -134 := by decide +kernel
theorem cv761_4985 : cF761 4985 = -124 := by decide +kernel
theorem cv761_4993 : cF761 4993 = -126 := by decide +kernel
theorem cv761_5017 : cF761 5017 = -260 := by decide +kernel
theorem cv761_5041 : cF761 5041 = -71 := by decide +kernel
theorem cv761_5045 : cF761 5045 = -60 := by decide +kernel
theorem cv761_5085 : cF761 5085 = -84 := by decide +kernel
theorem cv761_5161 : cF761 5161 = -228 := by decide +kernel
theorem cv761_5185 : cF761 5185 = -40 := by decide +kernel
theorem cv761_5193 : cF761 5193 = -6 := by decide +kernel
theorem cv761_5213 : cF761 5213 = -12 := by decide +kernel
theorem cv761_5233 : cF761 5233 = -14 := by decide +kernel
theorem cv761_5245 : cF761 5245 = -20 := by decide +kernel
theorem cv761_5309 : cF761 5309 = -106 := by decide +kernel
theorem cv761_5317 : cF761 5317 = -36 := by decide +kernel
theorem cv761_5321 : cF761 5321 = -52 := by decide +kernel
theorem cv761_5329 : cF761 5329 = -37 := by decide +kernel
theorem cv761_5365 : cF761 5365 = -40 := by decide +kernel
theorem cv761_5389 : cF761 5389 = -44 := by decide +kernel
theorem cv761_5409 : cF761 5409 = -30 := by decide +kernel
theorem cv761_5413 : cF761 5413 = -126 := by decide +kernel
theorem cv761_5417 : cF761 5417 = -118 := by decide +kernel
theorem cv761_5445 : cF761 5445 = -66 := by decide +kernel
theorem cv761_5465 : cF761 5465 = -132 := by decide +kernel
theorem cv761_5473 : cF761 5473 = -180 := by decide +kernel
theorem cv761_5485 : cF761 5485 = -116 := by decide +kernel
theorem cv761_5513 : cF761 5513 = -28 := by decide +kernel
theorem cv761_5521 : cF761 5521 = -130 := by decide +kernel
theorem cv761_5545 : cF761 5545 = -100 := by decide +kernel
theorem cv761_5557 : cF761 5557 = -18 := by decide +kernel
theorem cv761_5569 : cF761 5569 = -126 := by decide +kernel
theorem cv761_5573 : cF761 5573 = -94 := by decide +kernel
theorem cv761_5581 : cF761 5581 = -70 := by decide +kernel
theorem cv761_5597 : cF761 5597 = -140 := by decide +kernel
theorem cv761_5617 : cF761 5617 = -220 := by decide +kernel
theorem cv761_5629 : cF761 5629 = -204 := by decide +kernel
theorem cv761_5669 : cF761 5669 = -130 := by decide +kernel
theorem cv761_5689 : cF761 5689 = -150 := by decide +kernel
theorem cv761_5701 : cF761 5701 = -30 := by decide +kernel
theorem cv761_5713 : cF761 5713 = -20 := by decide +kernel
theorem cv761_5729 : cF761 5729 = -36 := by decide +kernel
theorem cv761_5733 : cF761 5733 = -126 := by decide +kernel
theorem cv761_5737 : cF761 5737 = -102 := by decide +kernel
theorem cv761_5741 : cF761 5741 = -58 := by decide +kernel
theorem cv761_5765 : cF761 5765 = -132 := by decide +kernel
theorem cv761_5801 : cF761 5801 = -10 := by decide +kernel
theorem cv761_5821 : cF761 5821 = -150 := by decide +kernel
theorem cv761_5825 : cF761 5825 = -26 := by decide +kernel
theorem cv761_5849 : cF761 5849 = -70 := by decide +kernel
theorem cv761_5857 : cF761 5857 = -18 := by decide +kernel
theorem cv761_5861 : cF761 5861 = -62 := by decide +kernel
theorem cv761_5869 : cF761 5869 = -90 := by decide +kernel
theorem cv761_5877 : cF761 5877 = -78 := by decide +kernel
theorem cv761_5881 : cF761 5881 = -150 := by decide +kernel
theorem cv761_5917 : cF761 5917 = -180 := by decide +kernel
theorem cv761_5941 : cF761 5941 = -252 := by decide +kernel
theorem cv761_5953 : cF761 5953 = -114 := by decide +kernel
theorem cv761_6001 : cF761 6001 = -68 := by decide +kernel
theorem cv761_6025 : cF761 6025 = -30 := by decide +kernel
theorem cv761_6029 : cF761 6029 = -154 := by decide +kernel
theorem cv761_6053 : cF761 6053 = -94 := by decide +kernel
theorem cv761_6057 : cF761 6057 = -138 := by decide +kernel
theorem cv761_6065 : cF761 6065 = -108 := by decide +kernel
theorem cv761_6073 : cF761 6073 = -154 := by decide +kernel
theorem cv761_6085 : cF761 6085 = -124 := by decide +kernel
theorem cv761_6089 : cF761 6089 = -134 := by decide +kernel
theorem cv761_6125 : cF761 6125 = -84 := by decide +kernel
theorem cv761_6137 : cF761 6137 = -38 := by decide +kernel
theorem cv761_6161 : cF761 6161 = -20 := by decide +kernel
theorem cv761_6165 : cF761 6165 = -132 := by decide +kernel
theorem cv761_6173 : cF761 6173 = -106 := by decide +kernel
theorem cv761_6185 : cF761 6185 = -36 := by decide +kernel
theorem cv761_6197 : cF761 6197 = -142 := by decide +kernel
theorem cv761_6201 : cF761 6201 = -252 := by decide +kernel
theorem cv761_6205 : cF761 6205 = -24 := by decide +kernel
theorem cv761_6241 : cF761 6241 = -79 := by decide +kernel
theorem cv761_6245 : cF761 6245 = -60 := by decide +kernel
theorem cv761_6253 : cF761 6253 = -46 := by decide +kernel
theorem cv761_6257 : cF761 6257 = -158 := by decide +kernel
theorem cv761_6269 : cF761 6269 = -74 := by decide +kernel
theorem cv761_6273 : cF761 6273 = -60 := by decide +kernel
theorem cv761_6305 : cF761 6305 = -216 := by decide +kernel
theorem cv761_6309 : cF761 6309 = -30 := by decide +kernel
theorem cv761_6329 : cF761 6329 = -154 := by decide +kernel
theorem cv761_6337 : cF761 6337 = -142 := by decide +kernel
theorem cv761_6341 : cF761 6341 = -28 := by decide +kernel
theorem cv761_6353 : cF761 6353 = -146 := by decide +kernel
theorem cv761_6361 : cF761 6361 = -138 := by decide +kernel
theorem cv761_6385 : cF761 6385 = -44 := by decide +kernel
theorem cv761_6401 : cF761 6401 = -52 := by decide +kernel
theorem cv761_6437 : cF761 6437 = -220 := by decide +kernel
theorem cv761_6449 : cF761 6449 = -14 := by decide +kernel
theorem cv761_6473 : cF761 6473 = -86 := by decide +kernel
theorem cv761_6485 : cF761 6485 = -4 := by decide +kernel
theorem cv761_6505 : cF761 6505 = -100 := by decide +kernel
theorem cv761_6521 : cF761 6521 = -22 := by decide +kernel
theorem cv761_6525 : cF761 6525 = -30 := by decide +kernel
theorem cv761_6565 : cF761 6565 = -24 := by decide +kernel
theorem cv761_6569 : cF761 6569 = -26 := by decide +kernel
theorem cv761_6581 : cF761 6581 = -82 := by decide +kernel
theorem cv761_6613 : cF761 6613 = -68 := by decide +kernel
theorem cv761_6617 : cF761 6617 = -60 := by decide +kernel
theorem cv761_6625 : cF761 6625 = -168 := by decide +kernel
theorem cv761_6649 : cF761 6649 = -60 := by decide +kernel
theorem cv761_6653 : cF761 6653 = -106 := by decide +kernel
theorem cv761_6661 : cF761 6661 = -162 := by decide +kernel
theorem cv761_6725 : cF761 6725 = -26 := by decide +kernel
theorem cv761_6757 : cF761 6757 = -260 := by decide +kernel
theorem cv761_6773 : cF761 6773 = -132 := by decide +kernel
theorem cv761_6805 : cF761 6805 = -124 := by decide +kernel
theorem cv761_6829 : cF761 6829 = -154 := by decide +kernel
theorem cv761_6833 : cF761 6833 = -94 := by decide +kernel
theorem cv761_6885 : cF761 6885 = -36 := by decide +kernel
theorem cv761_6889 : cF761 6889 = -83 := by decide +kernel
theorem cv761_6893 : cF761 6893 = -140 := by decide +kernel
theorem cv761_6921 : cF761 6921 = -150 := by decide +kernel
theorem cv761_6957 : cF761 6957 = -102 := by decide +kernel
theorem cv761_6961 : cF761 6961 = -162 := by decide +kernel
theorem cv761_6977 : cF761 6977 = -142 := by decide +kernel
theorem cv761_6989 : cF761 6989 = -300 := by decide +kernel
theorem cv761_7001 : cF761 7001 = -70 := by decide +kernel
theorem cv761_7013 : cF761 7013 = -34 := by decide +kernel
theorem cv761_7033 : cF761 7033 = -252 := by decide +kernel
theorem cv761_7045 : cF761 7045 = -100 := by decide +kernel
theorem cv761_7057 : cF761 7057 = -2 := by decide +kernel
theorem cv761_7065 : cF761 7065 = -132 := by decide +kernel
theorem cv761_7069 : cF761 7069 = -150 := by decide +kernel
theorem cv761_7081 : cF761 7081 = -108 := by decide +kernel
theorem cv761_7085 : cF761 7085 = -72 := by decide +kernel
theorem cv761_7105 : cF761 7105 = -140 := by decide +kernel
theorem cv761_7109 : cF761 7109 = -94 := by decide +kernel
theorem cv761_7121 : cF761 7121 = -110 := by decide +kernel
theorem cv761_7141 : cF761 7141 = -28 := by decide +kernel
theorem cv761_7145 : cF761 7145 = -92 := by decide +kernel
theorem cv761_7165 : cF761 7165 = -148 := by decide +kernel
theorem cv761_7173 : cF761 7173 = -66 := by decide +kernel
theorem cv761_7177 : cF761 7177 = -22 := by decide +kernel
theorem cv761_7229 : cF761 7229 = -170 := by decide +kernel
theorem cv761_7289 : cF761 7289 = -4 := by decide +kernel
theorem cv761_7301 : cF761 7301 = -98 := by decide +kernel
theorem cv761_7325 : cF761 7325 = -34 := by decide +kernel
theorem cv761_7345 : cF761 7345 = -168 := by decide +kernel
theorem cv761_7349 : cF761 7349 = -50 := by decide +kernel
theorem cv761_7369 : cF761 7369 = -170 := by decide +kernel
theorem cv761_7373 : cF761 7373 = -12 := by decide +kernel
theorem cv761_7381 : cF761 7381 = -110 := by decide +kernel
theorem cv761_7389 : cF761 7389 = -150 := by decide +kernel
theorem cv761_7393 : cF761 7393 = -94 := by decide +kernel
theorem cv761_7421 : cF761 7421 = -180 := by decide +kernel
theorem cv761_7433 : cF761 7433 = -106 := by decide +kernel
theorem cv761_7445 : cF761 7445 = -132 := by decide +kernel
theorem cv761_7461 : cF761 7461 = -162 := by decide +kernel
theorem cv761_7465 : cF761 7465 = -28 := by decide +kernel
theorem cv761_7501 : cF761 7501 = -12 := by decide +kernel
theorem cv761_7541 : cF761 7541 = -142 := by decide +kernel
theorem cv761_7561 : cF761 7561 = -150 := by decide +kernel
theorem cv761_7565 : cF761 7565 = -40 := by decide +kernel
theorem cv761_7569 : cF761 7569 = -213 := by decide +kernel
theorem cv761_7577 : cF761 7577 = -118 := by decide +kernel
theorem cv761_7589 : cF761 7589 = -130 := by decide +kernel
theorem cv761_7621 : cF761 7621 = -30 := by decide +kernel
theorem cv761_7633 : cF761 7633 = -28 := by decide +kernel
theorem cv761_7649 : cF761 7649 = -110 := by decide +kernel
theorem cv761_7677 : cF761 7677 = -138 := by decide +kernel
theorem cv761_7681 : cF761 7681 = -50 := by decide +kernel
theorem cv761_7685 : cF761 7685 = -280 := by decide +kernel
theorem cv761_7717 : cF761 7717 = -162 := by decide +kernel
theorem cv761_7741 : cF761 7741 = -150 := by decide +kernel
theorem cv761_7753 : cF761 7753 = -6 := by decide +kernel
theorem cv761_7757 : cF761 7757 = -38 := by decide +kernel
theorem cv761_7765 : cF761 7765 = -92 := by decide +kernel
theorem cv761_7793 : cF761 7793 = -14 := by decide +kernel
theorem cv761 : cF761 1 = 1 ∧ cF761 5 = -2 ∧ cF761 9 = -3 ∧ cF761 13 = -6 ∧ cF761 17 = 2 ∧ cF761 25 = -1 ∧ cF761 29 = -10 ∧ cF761 37 = -2 ∧ cF761 41 = 10 ∧ cF761 45 = 6 ∧ cF761 49 = -7 ∧ cF761 53 = -14 ∧ cF761 61 = 10 ∧ cF761 65 = 12 ∧ cF761 73 = 6 ∧ cF761 81 = 9 ∧ cF761 85 = -4 ∧ cF761 89 = 10 ∧ cF761 97 = -18 ∧ cF761 101 = -2 ∧ cF761 109 = -6 ∧ cF761 113 = -14 ∧ cF761 117 = 18 ∧ cF761 121 = -11 ∧ cF761 125 = 12 ∧ cF761 137 = -22 ∧ cF761 145 = 20 ∧ cF761 149 = 14 ∧ cF761 153 = -6 ∧ cF761 157 = -22 ∧ cF761 169 = 23 ∧ cF761 173 = 26 ∧ cF761 181 = -18 ∧ cF761 185 = 4 ∧ cF761 193 = 14 ∧ cF761 197 = 2 ∧ cF761 205 = -20 ∧ cF761 221 = -12 ∧ cF761 225 = 3 ∧ cF761 229 = -30 ∧ cF761 233 = 26 ∧ cF761 241 = 30 ∧ cF761 245 = 14 ∧ cF761 257 = -2 ∧ cF761 261 = 30 ∧ cF761 265 = 28 ∧ cF761 269 = 26 ∧ cF761 277 = -18 ∧ cF761 281 = -10 ∧ cF761 289 = -13 ∧ cF761 293 = 34 ∧ cF761 305 = -20 ∧ cF761 313 = -26 ∧ cF761 317 = -22 ∧ cF761 337 = -18 ∧ cF761 353 = -34 ∧ cF761 361 = -19 ∧ cF761 365 = -12 ∧ cF761 369 = -30 ∧ cF761 373 = -14 ∧ cF761 389 = -34 ∧ cF761 405 = -18 ∧ cF761 425 = -2 ∧ cF761 445 = -20 ∧ cF761 449 = -14 ∧ cF761 461 = -38 ∧ cF761 493 = -20 ∧ cF761 529 = -23 ∧ cF761 533 = -60 ∧ cF761 549 = -30 ∧ cF761 557 = -38 ∧ cF761 569 = -26 ∧ cF761 585 = -36 ∧ cF761 593 = -46 ∧ cF761 613 = -34 ∧ cF761 617 = -38 ∧ cF761 625 = -19 ∧ cF761 629 = -4 ∧ cF761 641 = -50 ∧ cF761 657 = -18 ∧ cF761 661 = -50 ∧ cF761 677 = -2 ∧ cF761 709 = -30 ∧ cF761 729 = -27 ∧ cF761 733 = -54 ∧ cF761 745 = -28 ∧ cF761 757 = -18 ∧ cF761 793 = -60 ∧ cF761 801 = -30 ∧ cF761 809 = -10 ∧ cF761 833 = -14 ∧ cF761 845 = -46 ∧ cF761 857 = -58 ∧ cF761 865 = -52 ∧ cF761 877 = -58 ∧ cF761 881 = -50 ∧ cF761 901 = -28 ∧ cF761 929 = -46 ∧ cF761 941 = -58 ∧ cF761 949 = -36 ∧ cF761 953 = -26 ∧ cF761 961 = -31 ∧ cF761 965 = -28 ∧ cF761 985 = -4 ∧ cF761 1013 = -46 ∧ cF761 1021 = -22 ∧ cF761 1025 = -10 ∧ cF761 1033 = -6 ∧ cF761 1053 = -54 ∧ cF761 1061 = -62 ∧ cF761 1069 = -26 ∧ cF761 1117 = -42 ∧ cF761 1125 = -36 ∧ cF761 1129 = -54 ∧ cF761 1157 = -60 ∧ cF761 1165 = -52 ∧ cF761 1181 = -10 ∧ cF761 1189 = -100 ∧ cF761 1193 = -26 ∧ cF761 1201 = -50 ∧ cF761 1205 = -60 ∧ cF761 1229 = -70 ∧ cF761 1289 = -70 ∧ cF761 1305 = -60 ∧ cF761 1321 = -10 ∧ cF761 1341 = -42 ∧ cF761 1345 = -52 ∧ cF761 1369 = -33 ∧ cF761 1373 = -74 ∧ cF761 1381 = -30 ∧ cF761 1453 = -6 ∧ cF761 1465 = -68 ∧ cF761 1481 = -70 ∧ cF761 1517 = -20 ∧ cF761 1521 = -69 ∧ cF761 1525 = -10 ∧ cF761 1549 = -70 ∧ cF761 1557 = -78 ∧ cF761 1613 = -26 ∧ cF761 1621 = -78 ∧ cF761 1625 = -72 ∧ cF761 1649 = -36 ∧ cF761 1665 = -12 ∧ cF761 1669 = -30 ∧ cF761 1693 = -74 ∧ cF761 1697 = -82 ∧ cF761 1709 = -70 ∧ cF761 1717 = -4 ∧ cF761 1737 = -42 ∧ cF761 1741 = -58 ∧ cF761 1745 = -20 ∧ cF761 1769 = -100 ∧ cF761 1773 = -6 ∧ cF761 1825 = -6 ∧ cF761 1849 = -43 ∧ cF761 1853 = -12 ∧ cF761 1861 = -62 ∧ cF761 1885 = -120 ∧ cF761 1889 = -34 ∧ cF761 1901 = -70 ∧ cF761 1913 = -86 ∧ cF761 1921 = -28 ∧ cF761 1937 = -84 ∧ cF761 1973 = -46 ∧ cF761 1985 = -76 ∧ cF761 1993 = -86 ∧ cF761 1997 = -58 ∧ cF761 2005 = -4 ∧ cF761 2009 = -70 ∧ cF761 2017 = -18 ∧ cF761 2025 = -9 ∧ cF761 2045 = -12 ∧ cF761 2053 = -34 ∧ cF761 2057 = -22 ∧ cF761 2069 = -50 ∧ cF761 2089 = -90 ∧ cF761 2097 = -78 ∧ cF761 2105 = -60 ∧ cF761 2117 = -60 ∧ cF761 2129 = -46 ∧ cF761 2137 = -58 ∧ cF761 2153 = -74 ∧ cF761 2165 = -68 ∧ cF761 2169 = -90 ∧ cF761 2173 = -140 ∧ cF761 2197 = -60 ∧ cF761 2205 = -42 ∧ cF761 2209 = -47 ∧ cF761 2213 = -94 ∧ cF761 2225 = -10 ∧ cF761 2249 = -156 ∧ cF761 2257 = -20 ∧ cF761 2273 = -94 ∧ cF761 2285 = -84 ∧ cF761 2309 = -94 ∧ cF761 2329 = -44 ∧ cF761 2349 = -90 ∧ cF761 2357 = -82 ∧ cF761 2385 = -84 ∧ cF761 2393 = -74 ∧ cF761 2405 = -24 ∧ cF761 2421 = -78 ∧ cF761 2437 = -98 ∧ cF761 2477 = -38 ∧ cF761 2509 = -84 ∧ cF761 2545 = -20 ∧ cF761 2549 = -14 ∧ cF761 2557 = -42 ∧ cF761 2561 = -12 ∧ cF761 2581 = -100 ∧ cF761 2593 = -34 ∧ cF761 2605 = -44 ∧ cF761 2617 = -102 ∧ cF761 2637 = -102 ∧ cF761 2657 = -98 ∧ cF761 2669 = -44 ∧ cF761 2677 = -78 ∧ cF761 2689 = -66 ∧ cF761 2701 = -12 ∧ cF761 2705 = -84 ∧ cF761 2729 = -10 ∧ cF761 2753 = -14 ∧ cF761 2777 = -58 ∧ cF761 2797 = -102 ∧ cF761 2801 = -98 ∧ cF761 2837 = -82 ∧ cF761 2885 = -4 ∧ cF761 2925 = -18 ∧ cF761 2969 = -74 ∧ cF761 2989 = -70 ∧ cF761 2997 = -18 ∧ cF761 3005 = -20 ∧ cF761 3029 = -156 ∧ cF761 3037 = -22 ∧ cF761 3077 = -36 ∧ cF761 3089 = -110 ∧ cF761 3109 = -94 ∧ cF761 3121 = -78 ∧ cF761 3125 = -22 ∧ cF761 3133 = -180 ∧ cF761 3141 = -30 ∧ cF761 3169 = -110 ∧ cF761 3181 = -90 ∧ cF761 3185 = -84 ∧ cF761 3217 = -18 ∧ cF761 3221 = -110 ∧ cF761 3233 = -140 ∧ cF761 3257 = -22 ∧ cF761 3265 = -52 ∧ cF761 3293 = -20 ∧ cF761 3313 = -114 ∧ cF761 3329 = -50 ∧ cF761 3365 = -92 ∧ cF761 3373 = -6 ∧ cF761 3393 = -180 ∧ cF761 3433 = -54 ∧ cF761 3445 = -168 ∧ cF761 3449 = -86 ∧ cF761 3461 = -62 ∧ cF761 3469 = -90 ∧ cF761 3481 = -59 ∧ cF761 3485 = -40 ∧ cF761 3497 = -156 ∧ cF761 3505 = -20 ∧ cF761 3533 = -26 ∧ cF761 3541 = -50 ∧ cF761 3573 = -114 ∧ cF761 3577 = -42 ∧ cF761 3581 = -118 ∧ cF761 3593 = -106 ∧ cF761 3609 = -6 ∧ cF761 3613 = -86 ∧ cF761 3625 = -120 ∧ cF761 3681 = -18 ∧ cF761 3697 = -98 ∧ cF761 3701 = -110 ∧ cF761 3725 = -14 ∧ cF761 3733 = -114 ∧ cF761 3761 = -50 ∧ cF761 3789 = -90 ∧ cF761 3793 = -66 ∧ cF761 3797 = -82 ∧ cF761 3809 = -204 ∧ cF761 3821 = -122 ∧ cF761 3833 = -106 ∧ cF761 3845 = -100 ∧ cF761 3853 = -6 ∧ cF761 3865 = -68 ∧ cF761 3869 = -84 ∧ cF761 3881 = -118 ∧ cF761 3893 = -60 ∧ cF761 3897 = -102 ∧ cF761 3969 = -63 ∧ cF761 3977 = -180 ∧ cF761 3985 = -44 ∧ cF761 3989 = -50 ∧ cF761 4021 = -78 ∧ cF761 4105 = -100 ∧ cF761 4113 = -126 ∧ cF761 4129 = -46 ∧ cF761 4133 = -34 ∧ cF761 4141 = -20 ∧ cF761 4145 = -108 ∧ cF761 4157 = -118 ∧ cF761 4205 = -142 ∧ cF761 4225 = -23 ∧ cF761 4241 = -130 ∧ cF761 4265 = -92 ∧ cF761 4273 = -114 ∧ cF761 4293 = -126 ∧ cF761 4297 = -122 ∧ cF761 4321 = -140 ∧ cF761 4325 = -26 ∧ cF761 4329 = -36 ∧ cF761 4337 = -98 ∧ cF761 4361 = -70 ∧ cF761 4365 = -108 ∧ cF761 4369 = -4 ∧ cF761 4373 = -46 ∧ cF761 4397 = -122 ∧ cF761 4409 = -106 ∧ cF761 4421 = -130 ∧ cF761 4469 = -60 ∧ cF761 4489 = -67 ∧ cF761 4493 = -134 ∧ cF761 4517 = -98 ∧ cF761 4537 = -60 ∧ cF761 4545 = -12 ∧ cF761 4549 = -130 ∧ cF761 4561 = -62 ∧ cF761 4581 = -30 ∧ cF761 4625 = -24 ∧ cF761 4633 = -140 ∧ cF761 4637 = -118 ∧ cF761 4649 = -10 ∧ cF761 4657 = -78 ∧ cF761 4673 = -14 ∧ cF761 4685 = -76 ∧ cF761 4689 = -66 ∧ cF761 4709 = -36 ∧ cF761 4717 = -140 ∧ cF761 4721 = -50 ∧ cF761 4729 = -90 ∧ cF761 4733 = -74 ∧ cF761 4777 = -20 ∧ cF761 4789 = -110 ∧ cF761 4793 = -26 ∧ cF761 4813 = -134 ∧ cF761 4817 = -82 ∧ cF761 4825 = -14 ∧ cF761 4861 = -138 ∧ cF761 4869 = -126 ∧ cF761 4877 = -122 ∧ cF761 4885 = -124 ∧ cF761 4889 = -134 ∧ cF761 4901 = -230 ∧ cF761 4905 = -36 ∧ cF761 4909 = -6 ∧ cF761 4913 = -60 ∧ cF761 4925 = -2 ∧ cF761 4957 = -138 ∧ cF761 4961 = -110 ∧ cF761 4973 = -134 ∧ cF761 4985 = -124 ∧ cF761 4993 = -126 ∧ cF761 5017 = -260 ∧ cF761 5041 = -71 ∧ cF761 5045 = -60 ∧ cF761 5085 = -84 ∧ cF761 5161 = -228 ∧ cF761 5185 = -40 ∧ cF761 5193 = -6 ∧ cF761 5213 = -12 ∧ cF761 5233 = -14 ∧ cF761 5245 = -20 ∧ cF761 5309 = -106 ∧ cF761 5317 = -36 ∧ cF761 5321 = -52 ∧ cF761 5329 = -37 ∧ cF761 5365 = -40 ∧ cF761 5389 = -44 ∧ cF761 5409 = -30 ∧ cF761 5413 = -126 ∧ cF761 5417 = -118 ∧ cF761 5445 = -66 ∧ cF761 5465 = -132 ∧ cF761 5473 = -180 ∧ cF761 5485 = -116 ∧ cF761 5513 = -28 ∧ cF761 5521 = -130 ∧ cF761 5545 = -100 ∧ cF761 5557 = -18 ∧ cF761 5569 = -126 ∧ cF761 5573 = -94 ∧ cF761 5581 = -70 ∧ cF761 5597 = -140 ∧ cF761 5617 = -220 ∧ cF761 5629 = -204 ∧ cF761 5669 = -130 ∧ cF761 5689 = -150 ∧ cF761 5701 = -30 ∧ cF761 5713 = -20 ∧ cF761 5729 = -36 ∧ cF761 5733 = -126 ∧ cF761 5737 = -102 ∧ cF761 5741 = -58 ∧ cF761 5765 = -132 ∧ cF761 5801 = -10 ∧ cF761 5821 = -150 ∧ cF761 5825 = -26 ∧ cF761 5849 = -70 ∧ cF761 5857 = -18 ∧ cF761 5861 = -62 ∧ cF761 5869 = -90 ∧ cF761 5877 = -78 ∧ cF761 5881 = -150 ∧ cF761 5917 = -180 ∧ cF761 5941 = -252 ∧ cF761 5953 = -114 ∧ cF761 6001 = -68 ∧ cF761 6025 = -30 ∧ cF761 6029 = -154 ∧ cF761 6053 = -94 ∧ cF761 6057 = -138 ∧ cF761 6065 = -108 ∧ cF761 6073 = -154 ∧ cF761 6085 = -124 ∧ cF761 6089 = -134 ∧ cF761 6125 = -84 ∧ cF761 6137 = -38 ∧ cF761 6161 = -20 ∧ cF761 6165 = -132 ∧ cF761 6173 = -106 ∧ cF761 6185 = -36 ∧ cF761 6197 = -142 ∧ cF761 6201 = -252 ∧ cF761 6205 = -24 ∧ cF761 6241 = -79 ∧ cF761 6245 = -60 ∧ cF761 6253 = -46 ∧ cF761 6257 = -158 ∧ cF761 6269 = -74 ∧ cF761 6273 = -60 ∧ cF761 6305 = -216 ∧ cF761 6309 = -30 ∧ cF761 6329 = -154 ∧ cF761 6337 = -142 ∧ cF761 6341 = -28 ∧ cF761 6353 = -146 ∧ cF761 6361 = -138 ∧ cF761 6385 = -44 ∧ cF761 6401 = -52 ∧ cF761 6437 = -220 ∧ cF761 6449 = -14 ∧ cF761 6473 = -86 ∧ cF761 6485 = -4 ∧ cF761 6505 = -100 ∧ cF761 6521 = -22 ∧ cF761 6525 = -30 ∧ cF761 6565 = -24 ∧ cF761 6569 = -26 ∧ cF761 6581 = -82 ∧ cF761 6613 = -68 ∧ cF761 6617 = -60 ∧ cF761 6625 = -168 ∧ cF761 6649 = -60 ∧ cF761 6653 = -106 ∧ cF761 6661 = -162 ∧ cF761 6725 = -26 ∧ cF761 6757 = -260 ∧ cF761 6773 = -132 ∧ cF761 6805 = -124 ∧ cF761 6829 = -154 ∧ cF761 6833 = -94 ∧ cF761 6885 = -36 ∧ cF761 6889 = -83 ∧ cF761 6893 = -140 ∧ cF761 6921 = -150 ∧ cF761 6957 = -102 ∧ cF761 6961 = -162 ∧ cF761 6977 = -142 ∧ cF761 6989 = -300 ∧ cF761 7001 = -70 ∧ cF761 7013 = -34 ∧ cF761 7033 = -252 ∧ cF761 7045 = -100 ∧ cF761 7057 = -2 ∧ cF761 7065 = -132 ∧ cF761 7069 = -150 ∧ cF761 7081 = -108 ∧ cF761 7085 = -72 ∧ cF761 7105 = -140 ∧ cF761 7109 = -94 ∧ cF761 7121 = -110 ∧ cF761 7141 = -28 ∧ cF761 7145 = -92 ∧ cF761 7165 = -148 ∧ cF761 7173 = -66 ∧ cF761 7177 = -22 ∧ cF761 7229 = -170 ∧ cF761 7289 = -4 ∧ cF761 7301 = -98 ∧ cF761 7325 = -34 ∧ cF761 7345 = -168 ∧ cF761 7349 = -50 ∧ cF761 7369 = -170 ∧ cF761 7373 = -12 ∧ cF761 7381 = -110 ∧ cF761 7389 = -150 ∧ cF761 7393 = -94 ∧ cF761 7421 = -180 ∧ cF761 7433 = -106 ∧ cF761 7445 = -132 ∧ cF761 7461 = -162 ∧ cF761 7465 = -28 ∧ cF761 7501 = -12 ∧ cF761 7541 = -142 ∧ cF761 7561 = -150 ∧ cF761 7565 = -40 ∧ cF761 7569 = -213 ∧ cF761 7577 = -118 ∧ cF761 7589 = -130 ∧ cF761 7621 = -30 ∧ cF761 7633 = -28 ∧ cF761 7649 = -110 ∧ cF761 7677 = -138 ∧ cF761 7681 = -50 ∧ cF761 7685 = -280 ∧ cF761 7717 = -162 ∧ cF761 7741 = -150 ∧ cF761 7753 = -6 ∧ cF761 7757 = -38 ∧ cF761 7765 = -92 ∧ cF761 7793 = -14 :=
  ⟨cv761_1, cv761_5, cv761_9, cv761_13, cv761_17, cv761_25, cv761_29, cv761_37, cv761_41, cv761_45, cv761_49, cv761_53, cv761_61, cv761_65, cv761_73, cv761_81, cv761_85, cv761_89, cv761_97, cv761_101, cv761_109, cv761_113, cv761_117, cv761_121, cv761_125, cv761_137, cv761_145, cv761_149, cv761_153, cv761_157, cv761_169, cv761_173, cv761_181, cv761_185, cv761_193, cv761_197, cv761_205, cv761_221, cv761_225, cv761_229, cv761_233, cv761_241, cv761_245, cv761_257, cv761_261, cv761_265, cv761_269, cv761_277, cv761_281, cv761_289, cv761_293, cv761_305, cv761_313, cv761_317, cv761_337, cv761_353, cv761_361, cv761_365, cv761_369, cv761_373, cv761_389, cv761_405, cv761_425, cv761_445, cv761_449, cv761_461, cv761_493, cv761_529, cv761_533, cv761_549, cv761_557, cv761_569, cv761_585, cv761_593, cv761_613, cv761_617, cv761_625, cv761_629, cv761_641, cv761_657, cv761_661, cv761_677, cv761_709, cv761_729, cv761_733, cv761_745, cv761_757, cv761_793, cv761_801, cv761_809, cv761_833, cv761_845, cv761_857, cv761_865, cv761_877, cv761_881, cv761_901, cv761_929, cv761_941, cv761_949, cv761_953, cv761_961, cv761_965, cv761_985, cv761_1013, cv761_1021, cv761_1025, cv761_1033, cv761_1053, cv761_1061, cv761_1069, cv761_1117, cv761_1125, cv761_1129, cv761_1157, cv761_1165, cv761_1181, cv761_1189, cv761_1193, cv761_1201, cv761_1205, cv761_1229, cv761_1289, cv761_1305, cv761_1321, cv761_1341, cv761_1345, cv761_1369, cv761_1373, cv761_1381, cv761_1453, cv761_1465, cv761_1481, cv761_1517, cv761_1521, cv761_1525, cv761_1549, cv761_1557, cv761_1613, cv761_1621, cv761_1625, cv761_1649, cv761_1665, cv761_1669, cv761_1693, cv761_1697, cv761_1709, cv761_1717, cv761_1737, cv761_1741, cv761_1745, cv761_1769, cv761_1773, cv761_1825, cv761_1849, cv761_1853, cv761_1861, cv761_1885, cv761_1889, cv761_1901, cv761_1913, cv761_1921, cv761_1937, cv761_1973, cv761_1985, cv761_1993, cv761_1997, cv761_2005, cv761_2009, cv761_2017, cv761_2025, cv761_2045, cv761_2053, cv761_2057, cv761_2069, cv761_2089, cv761_2097, cv761_2105, cv761_2117, cv761_2129, cv761_2137, cv761_2153, cv761_2165, cv761_2169, cv761_2173, cv761_2197, cv761_2205, cv761_2209, cv761_2213, cv761_2225, cv761_2249, cv761_2257, cv761_2273, cv761_2285, cv761_2309, cv761_2329, cv761_2349, cv761_2357, cv761_2385, cv761_2393, cv761_2405, cv761_2421, cv761_2437, cv761_2477, cv761_2509, cv761_2545, cv761_2549, cv761_2557, cv761_2561, cv761_2581, cv761_2593, cv761_2605, cv761_2617, cv761_2637, cv761_2657, cv761_2669, cv761_2677, cv761_2689, cv761_2701, cv761_2705, cv761_2729, cv761_2753, cv761_2777, cv761_2797, cv761_2801, cv761_2837, cv761_2885, cv761_2925, cv761_2969, cv761_2989, cv761_2997, cv761_3005, cv761_3029, cv761_3037, cv761_3077, cv761_3089, cv761_3109, cv761_3121, cv761_3125, cv761_3133, cv761_3141, cv761_3169, cv761_3181, cv761_3185, cv761_3217, cv761_3221, cv761_3233, cv761_3257, cv761_3265, cv761_3293, cv761_3313, cv761_3329, cv761_3365, cv761_3373, cv761_3393, cv761_3433, cv761_3445, cv761_3449, cv761_3461, cv761_3469, cv761_3481, cv761_3485, cv761_3497, cv761_3505, cv761_3533, cv761_3541, cv761_3573, cv761_3577, cv761_3581, cv761_3593, cv761_3609, cv761_3613, cv761_3625, cv761_3681, cv761_3697, cv761_3701, cv761_3725, cv761_3733, cv761_3761, cv761_3789, cv761_3793, cv761_3797, cv761_3809, cv761_3821, cv761_3833, cv761_3845, cv761_3853, cv761_3865, cv761_3869, cv761_3881, cv761_3893, cv761_3897, cv761_3969, cv761_3977, cv761_3985, cv761_3989, cv761_4021, cv761_4105, cv761_4113, cv761_4129, cv761_4133, cv761_4141, cv761_4145, cv761_4157, cv761_4205, cv761_4225, cv761_4241, cv761_4265, cv761_4273, cv761_4293, cv761_4297, cv761_4321, cv761_4325, cv761_4329, cv761_4337, cv761_4361, cv761_4365, cv761_4369, cv761_4373, cv761_4397, cv761_4409, cv761_4421, cv761_4469, cv761_4489, cv761_4493, cv761_4517, cv761_4537, cv761_4545, cv761_4549, cv761_4561, cv761_4581, cv761_4625, cv761_4633, cv761_4637, cv761_4649, cv761_4657, cv761_4673, cv761_4685, cv761_4689, cv761_4709, cv761_4717, cv761_4721, cv761_4729, cv761_4733, cv761_4777, cv761_4789, cv761_4793, cv761_4813, cv761_4817, cv761_4825, cv761_4861, cv761_4869, cv761_4877, cv761_4885, cv761_4889, cv761_4901, cv761_4905, cv761_4909, cv761_4913, cv761_4925, cv761_4957, cv761_4961, cv761_4973, cv761_4985, cv761_4993, cv761_5017, cv761_5041, cv761_5045, cv761_5085, cv761_5161, cv761_5185, cv761_5193, cv761_5213, cv761_5233, cv761_5245, cv761_5309, cv761_5317, cv761_5321, cv761_5329, cv761_5365, cv761_5389, cv761_5409, cv761_5413, cv761_5417, cv761_5445, cv761_5465, cv761_5473, cv761_5485, cv761_5513, cv761_5521, cv761_5545, cv761_5557, cv761_5569, cv761_5573, cv761_5581, cv761_5597, cv761_5617, cv761_5629, cv761_5669, cv761_5689, cv761_5701, cv761_5713, cv761_5729, cv761_5733, cv761_5737, cv761_5741, cv761_5765, cv761_5801, cv761_5821, cv761_5825, cv761_5849, cv761_5857, cv761_5861, cv761_5869, cv761_5877, cv761_5881, cv761_5917, cv761_5941, cv761_5953, cv761_6001, cv761_6025, cv761_6029, cv761_6053, cv761_6057, cv761_6065, cv761_6073, cv761_6085, cv761_6089, cv761_6125, cv761_6137, cv761_6161, cv761_6165, cv761_6173, cv761_6185, cv761_6197, cv761_6201, cv761_6205, cv761_6241, cv761_6245, cv761_6253, cv761_6257, cv761_6269, cv761_6273, cv761_6305, cv761_6309, cv761_6329, cv761_6337, cv761_6341, cv761_6353, cv761_6361, cv761_6385, cv761_6401, cv761_6437, cv761_6449, cv761_6473, cv761_6485, cv761_6505, cv761_6521, cv761_6525, cv761_6565, cv761_6569, cv761_6581, cv761_6613, cv761_6617, cv761_6625, cv761_6649, cv761_6653, cv761_6661, cv761_6725, cv761_6757, cv761_6773, cv761_6805, cv761_6829, cv761_6833, cv761_6885, cv761_6889, cv761_6893, cv761_6921, cv761_6957, cv761_6961, cv761_6977, cv761_6989, cv761_7001, cv761_7013, cv761_7033, cv761_7045, cv761_7057, cv761_7065, cv761_7069, cv761_7081, cv761_7085, cv761_7105, cv761_7109, cv761_7121, cv761_7141, cv761_7145, cv761_7165, cv761_7173, cv761_7177, cv761_7229, cv761_7289, cv761_7301, cv761_7325, cv761_7345, cv761_7349, cv761_7369, cv761_7373, cv761_7381, cv761_7389, cv761_7393, cv761_7421, cv761_7433, cv761_7445, cv761_7461, cv761_7465, cv761_7501, cv761_7541, cv761_7561, cv761_7565, cv761_7569, cv761_7577, cv761_7589, cv761_7621, cv761_7633, cv761_7649, cv761_7677, cv761_7681, cv761_7685, cv761_7717, cv761_7741, cv761_7753, cv761_7757, cv761_7765, cv761_7793⟩
def spec761 : List ℕ := [5, 9, 13, 17, 25, 29, 37, 41, 45, 49, 53, 61, 65, 73, 81, 85, 89, 97, 101, 109, 113, 117, 121, 125, 137, 145, 149, 153, 157, 169, 173, 181, 185, 193, 197, 205, 221, 225, 229, 233, 241, 245, 257, 261, 265, 269, 277, 281, 289, 293, 305, 313, 317, 337, 353, 361, 365, 369, 373, 389, 405, 425, 445, 449, 461, 493, 529, 533, 549, 557, 569, 585, 593, 613, 617, 625, 629, 641, 657, 661, 677, 709, 729, 733, 745, 757, 793, 801, 809, 833, 845, 857, 865, 877, 881, 901, 929, 941, 949, 953, 961, 965, 985, 1013, 1021, 1025, 1033, 1053, 1061, 1069, 1117, 1125, 1129, 1157, 1165, 1181, 1189, 1193, 1201, 1205, 1229, 1289, 1305, 1321, 1341, 1345, 1369, 1373, 1381, 1453, 1465, 1481, 1517, 1521, 1525, 1549, 1557, 1613, 1621, 1625, 1649, 1665, 1669, 1693, 1697, 1709, 1717, 1737, 1741, 1745, 1769, 1773, 1825, 1849, 1853, 1861, 1885, 1889, 1901, 1913, 1921, 1937, 1973, 1985, 1993, 1997, 2005, 2009, 2017, 2025, 2045, 2053, 2057, 2069, 2089, 2097, 2105, 2117, 2129, 2137, 2153, 2165, 2169, 2173, 2197, 2205, 2209, 2213, 2225, 2249, 2257, 2273, 2285, 2309, 2329, 2349, 2357, 2385, 2393, 2405, 2421, 2437, 2477, 2509, 2545, 2549, 2557, 2561, 2581, 2593, 2605, 2617, 2637, 2657, 2669, 2677, 2689, 2701, 2705, 2729, 2753, 2777, 2797, 2801, 2837, 2885, 2925, 2969, 2989, 2997, 3005, 3029, 3037, 3077, 3089, 3109, 3121, 3125, 3133, 3141, 3169, 3181, 3185, 3217, 3221, 3233, 3257, 3265, 3293, 3313, 3329, 3365, 3373, 3393, 3433, 3445, 3449, 3461, 3469, 3481, 3485, 3497, 3505, 3533, 3541, 3573, 3577, 3581, 3593, 3609, 3613, 3625, 3681, 3697, 3701, 3725, 3733, 3761, 3789, 3793, 3797, 3809, 3821, 3833, 3845, 3853, 3865, 3869, 3881, 3893, 3897, 3969, 3977, 3985, 3989, 4021, 4105, 4113, 4129, 4133, 4141, 4145, 4157, 4205, 4225, 4241, 4265, 4273, 4293, 4297, 4321, 4325, 4329, 4337, 4361, 4365, 4369, 4373, 4397, 4409, 4421, 4469, 4489, 4493, 4517, 4537, 4545, 4549, 4561, 4581, 4625, 4633, 4637, 4649, 4657, 4673, 4685, 4689, 4709, 4717, 4721, 4729, 4733, 4777, 4789, 4793, 4813, 4817, 4825, 4861, 4869, 4877, 4885, 4889, 4901, 4905, 4909, 4913, 4925, 4957, 4961, 4973, 4985, 4993, 5017, 5041, 5045, 5085, 5161, 5185, 5193, 5213, 5233, 5245, 5309, 5317, 5321, 5329, 5365, 5389, 5409, 5413, 5417, 5445, 5465, 5473, 5485, 5513, 5521, 5545, 5557, 5569, 5573, 5581, 5597, 5617, 5629, 5669, 5689, 5701, 5713, 5729, 5733, 5737, 5741, 5765, 5801, 5821, 5825, 5849, 5857, 5861, 5869, 5877, 5881, 5917, 5941, 5953, 6001, 6025, 6029, 6053, 6057, 6065, 6073, 6085, 6089, 6125, 6137, 6161, 6165, 6173, 6185, 6197, 6201, 6205, 6241, 6245, 6253, 6257, 6269, 6273, 6305, 6309, 6329, 6337, 6341, 6353, 6361, 6385, 6401, 6437, 6449, 6473, 6485, 6505, 6521, 6525, 6565, 6569, 6581, 6613, 6617, 6625, 6649, 6653, 6661, 6725, 6757, 6773, 6805, 6829, 6833, 6885, 6889, 6893, 6921, 6957, 6961, 6977, 6989, 7001, 7013, 7033, 7045, 7057, 7065, 7069, 7081, 7085, 7105, 7109, 7121, 7141, 7145, 7165, 7173, 7177, 7229, 7289, 7301, 7325, 7345, 7349, 7369, 7373, 7381, 7389, 7393, 7421, 7433, 7445, 7461, 7465, 7501, 7541, 7561, 7565, 7569, 7577, 7589, 7621, 7633, 7649, 7677, 7681, 7685, 7717, 7741, 7753, 7757, 7765, 7793]
theorem cnC761_0 : (List.range' 0 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_1 : (List.range' 25 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_2 : (List.range' 50 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_3 : (List.range' 75 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_4 : (List.range' 100 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_5 : (List.range' 125 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_6 : (List.range' 150 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_7 : (List.range' 175 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_8 : (List.range' 200 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_9 : (List.range' 225 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_10 : (List.range' 250 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_11 : (List.range' 275 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_12 : (List.range' 300 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_13 : (List.range' 325 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_14 : (List.range' 350 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_15 : (List.range' 375 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_16 : (List.range' 400 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_17 : (List.range' 425 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_18 : (List.range' 450 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_19 : (List.range' 475 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_20 : (List.range' 500 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_21 : (List.range' 525 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_22 : (List.range' 550 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_23 : (List.range' 575 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_24 : (List.range' 600 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_25 : (List.range' 625 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_26 : (List.range' 650 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_27 : (List.range' 675 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_28 : (List.range' 700 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_29 : (List.range' 725 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_30 : (List.range' 750 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_31 : (List.range' 775 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_32 : (List.range' 800 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_33 : (List.range' 825 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_34 : (List.range' 850 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_35 : (List.range' 875 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_36 : (List.range' 900 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_37 : (List.range' 925 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_38 : (List.range' 950 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_39 : (List.range' 975 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_40 : (List.range' 1000 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_41 : (List.range' 1025 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_42 : (List.range' 1050 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_43 : (List.range' 1075 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_44 : (List.range' 1100 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_45 : (List.range' 1125 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_46 : (List.range' 1150 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_47 : (List.range' 1175 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_48 : (List.range' 1200 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_49 : (List.range' 1225 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_50 : (List.range' 1250 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_51 : (List.range' 1275 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_52 : (List.range' 1300 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_53 : (List.range' 1325 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_54 : (List.range' 1350 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_55 : (List.range' 1375 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_56 : (List.range' 1400 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_57 : (List.range' 1425 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_58 : (List.range' 1450 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_59 : (List.range' 1475 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_60 : (List.range' 1500 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_61 : (List.range' 1525 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_62 : (List.range' 1550 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_63 : (List.range' 1575 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_64 : (List.range' 1600 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_65 : (List.range' 1625 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_66 : (List.range' 1650 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_67 : (List.range' 1675 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_68 : (List.range' 1700 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_69 : (List.range' 1725 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_70 : (List.range' 1750 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_71 : (List.range' 1775 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_72 : (List.range' 1800 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_73 : (List.range' 1825 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_74 : (List.range' 1850 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_75 : (List.range' 1875 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_76 : (List.range' 1900 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_77 : (List.range' 1925 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_78 : (List.range' 1950 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_79 : (List.range' 1975 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_80 : (List.range' 2000 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_81 : (List.range' 2025 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_82 : (List.range' 2050 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_83 : (List.range' 2075 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_84 : (List.range' 2100 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_85 : (List.range' 2125 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_86 : (List.range' 2150 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_87 : (List.range' 2175 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_88 : (List.range' 2200 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_89 : (List.range' 2225 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_90 : (List.range' 2250 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_91 : (List.range' 2275 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_92 : (List.range' 2300 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_93 : (List.range' 2325 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_94 : (List.range' 2350 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_95 : (List.range' 2375 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_96 : (List.range' 2400 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_97 : (List.range' 2425 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_98 : (List.range' 2450 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_99 : (List.range' 2475 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_100 : (List.range' 2500 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_101 : (List.range' 2525 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_102 : (List.range' 2550 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_103 : (List.range' 2575 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_104 : (List.range' 2600 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_105 : (List.range' 2625 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_106 : (List.range' 2650 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_107 : (List.range' 2675 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_108 : (List.range' 2700 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_109 : (List.range' 2725 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_110 : (List.range' 2750 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_111 : (List.range' 2775 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_112 : (List.range' 2800 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_113 : (List.range' 2825 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_114 : (List.range' 2850 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_115 : (List.range' 2875 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_116 : (List.range' 2900 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_117 : (List.range' 2925 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_118 : (List.range' 2950 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_119 : (List.range' 2975 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_120 : (List.range' 3000 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_121 : (List.range' 3025 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_122 : (List.range' 3050 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_123 : (List.range' 3075 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_124 : (List.range' 3100 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_125 : (List.range' 3125 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_126 : (List.range' 3150 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_127 : (List.range' 3175 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_128 : (List.range' 3200 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_129 : (List.range' 3225 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_130 : (List.range' 3250 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_131 : (List.range' 3275 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_132 : (List.range' 3300 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_133 : (List.range' 3325 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_134 : (List.range' 3350 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_135 : (List.range' 3375 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_136 : (List.range' 3400 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_137 : (List.range' 3425 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_138 : (List.range' 3450 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_139 : (List.range' 3475 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_140 : (List.range' 3500 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_141 : (List.range' 3525 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_142 : (List.range' 3550 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_143 : (List.range' 3575 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_144 : (List.range' 3600 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_145 : (List.range' 3625 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_146 : (List.range' 3650 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_147 : (List.range' 3675 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_148 : (List.range' 3700 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_149 : (List.range' 3725 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_150 : (List.range' 3750 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_151 : (List.range' 3775 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_152 : (List.range' 3800 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_153 : (List.range' 3825 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_154 : (List.range' 3850 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_155 : (List.range' 3875 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_156 : (List.range' 3900 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_157 : (List.range' 3925 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_158 : (List.range' 3950 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_159 : (List.range' 3975 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_160 : (List.range' 4000 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_161 : (List.range' 4025 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_162 : (List.range' 4050 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_163 : (List.range' 4075 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_164 : (List.range' 4100 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_165 : (List.range' 4125 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_166 : (List.range' 4150 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_167 : (List.range' 4175 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_168 : (List.range' 4200 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_169 : (List.range' 4225 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_170 : (List.range' 4250 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_171 : (List.range' 4275 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_172 : (List.range' 4300 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_173 : (List.range' 4325 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_174 : (List.range' 4350 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_175 : (List.range' 4375 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_176 : (List.range' 4400 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_177 : (List.range' 4425 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_178 : (List.range' 4450 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_179 : (List.range' 4475 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_180 : (List.range' 4500 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_181 : (List.range' 4525 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_182 : (List.range' 4550 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_183 : (List.range' 4575 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_184 : (List.range' 4600 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_185 : (List.range' 4625 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_186 : (List.range' 4650 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_187 : (List.range' 4675 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_188 : (List.range' 4700 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_189 : (List.range' 4725 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_190 : (List.range' 4750 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_191 : (List.range' 4775 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_192 : (List.range' 4800 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_193 : (List.range' 4825 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_194 : (List.range' 4850 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_195 : (List.range' 4875 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_196 : (List.range' 4900 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_197 : (List.range' 4925 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_198 : (List.range' 4950 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_199 : (List.range' 4975 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_200 : (List.range' 5000 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_201 : (List.range' 5025 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_202 : (List.range' 5050 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_203 : (List.range' 5075 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_204 : (List.range' 5100 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_205 : (List.range' 5125 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_206 : (List.range' 5150 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_207 : (List.range' 5175 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_208 : (List.range' 5200 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_209 : (List.range' 5225 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_210 : (List.range' 5250 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_211 : (List.range' 5275 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_212 : (List.range' 5300 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_213 : (List.range' 5325 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_214 : (List.range' 5350 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_215 : (List.range' 5375 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_216 : (List.range' 5400 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_217 : (List.range' 5425 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_218 : (List.range' 5450 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_219 : (List.range' 5475 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_220 : (List.range' 5500 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_221 : (List.range' 5525 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_222 : (List.range' 5550 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_223 : (List.range' 5575 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_224 : (List.range' 5600 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_225 : (List.range' 5625 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_226 : (List.range' 5650 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_227 : (List.range' 5675 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_228 : (List.range' 5700 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_229 : (List.range' 5725 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_230 : (List.range' 5750 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_231 : (List.range' 5775 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_232 : (List.range' 5800 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_233 : (List.range' 5825 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_234 : (List.range' 5850 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_235 : (List.range' 5875 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_236 : (List.range' 5900 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_237 : (List.range' 5925 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_238 : (List.range' 5950 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_239 : (List.range' 5975 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_240 : (List.range' 6000 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_241 : (List.range' 6025 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_242 : (List.range' 6050 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_243 : (List.range' 6075 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_244 : (List.range' 6100 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_245 : (List.range' 6125 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_246 : (List.range' 6150 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_247 : (List.range' 6175 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_248 : (List.range' 6200 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_249 : (List.range' 6225 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_250 : (List.range' 6250 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_251 : (List.range' 6275 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_252 : (List.range' 6300 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_253 : (List.range' 6325 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_254 : (List.range' 6350 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_255 : (List.range' 6375 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_256 : (List.range' 6400 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_257 : (List.range' 6425 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_258 : (List.range' 6450 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_259 : (List.range' 6475 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_260 : (List.range' 6500 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_261 : (List.range' 6525 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_262 : (List.range' 6550 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_263 : (List.range' 6575 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_264 : (List.range' 6600 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_265 : (List.range' 6625 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_266 : (List.range' 6650 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_267 : (List.range' 6675 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_268 : (List.range' 6700 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_269 : (List.range' 6725 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_270 : (List.range' 6750 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_271 : (List.range' 6775 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_272 : (List.range' 6800 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_273 : (List.range' 6825 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_274 : (List.range' 6850 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_275 : (List.range' 6875 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_276 : (List.range' 6900 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_277 : (List.range' 6925 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_278 : (List.range' 6950 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_279 : (List.range' 6975 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_280 : (List.range' 7000 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_281 : (List.range' 7025 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_282 : (List.range' 7050 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_283 : (List.range' 7075 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_284 : (List.range' 7100 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_285 : (List.range' 7125 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_286 : (List.range' 7150 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_287 : (List.range' 7175 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_288 : (List.range' 7200 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_289 : (List.range' 7225 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_290 : (List.range' 7250 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_291 : (List.range' 7275 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_292 : (List.range' 7300 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_293 : (List.range' 7325 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_294 : (List.range' 7350 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_295 : (List.range' 7375 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_296 : (List.range' 7400 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_297 : (List.range' 7425 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_298 : (List.range' 7450 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_299 : (List.range' 7475 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_300 : (List.range' 7500 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_301 : (List.range' 7525 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_302 : (List.range' 7550 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_303 : (List.range' 7575 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_304 : (List.range' 7600 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_305 : (List.range' 7625 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_306 : (List.range' 7650 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_307 : (List.range' 7675 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_308 : (List.range' 7700 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_309 : (List.range' 7725 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_310 : (List.range' 7750 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cnC761_311 : (List.range' 7775 25).all (fun m => spec761.contains m || decide (0 ≤ cF761 m)) = true := by
  decide +kernel
theorem cn7610 : ∀ m < 7800, m ∈ spec761 ∨ 0 ≤ cF761 m := by
  intro m hm
  have h1 : m / 25 * 25 ≤ m := by omega
  have h2 : m < m / 25 * 25 + 25 := by omega
  have hi : m / 25 < 312 := by omega
  generalize m / 25 = i at h1 h2 hi
  interval_cases i
  · exact of_chunk spec761 cF761 0 25 m cnC761_0 (by omega) (by omega)
  · exact of_chunk spec761 cF761 25 25 m cnC761_1 (by omega) (by omega)
  · exact of_chunk spec761 cF761 50 25 m cnC761_2 (by omega) (by omega)
  · exact of_chunk spec761 cF761 75 25 m cnC761_3 (by omega) (by omega)
  · exact of_chunk spec761 cF761 100 25 m cnC761_4 (by omega) (by omega)
  · exact of_chunk spec761 cF761 125 25 m cnC761_5 (by omega) (by omega)
  · exact of_chunk spec761 cF761 150 25 m cnC761_6 (by omega) (by omega)
  · exact of_chunk spec761 cF761 175 25 m cnC761_7 (by omega) (by omega)
  · exact of_chunk spec761 cF761 200 25 m cnC761_8 (by omega) (by omega)
  · exact of_chunk spec761 cF761 225 25 m cnC761_9 (by omega) (by omega)
  · exact of_chunk spec761 cF761 250 25 m cnC761_10 (by omega) (by omega)
  · exact of_chunk spec761 cF761 275 25 m cnC761_11 (by omega) (by omega)
  · exact of_chunk spec761 cF761 300 25 m cnC761_12 (by omega) (by omega)
  · exact of_chunk spec761 cF761 325 25 m cnC761_13 (by omega) (by omega)
  · exact of_chunk spec761 cF761 350 25 m cnC761_14 (by omega) (by omega)
  · exact of_chunk spec761 cF761 375 25 m cnC761_15 (by omega) (by omega)
  · exact of_chunk spec761 cF761 400 25 m cnC761_16 (by omega) (by omega)
  · exact of_chunk spec761 cF761 425 25 m cnC761_17 (by omega) (by omega)
  · exact of_chunk spec761 cF761 450 25 m cnC761_18 (by omega) (by omega)
  · exact of_chunk spec761 cF761 475 25 m cnC761_19 (by omega) (by omega)
  · exact of_chunk spec761 cF761 500 25 m cnC761_20 (by omega) (by omega)
  · exact of_chunk spec761 cF761 525 25 m cnC761_21 (by omega) (by omega)
  · exact of_chunk spec761 cF761 550 25 m cnC761_22 (by omega) (by omega)
  · exact of_chunk spec761 cF761 575 25 m cnC761_23 (by omega) (by omega)
  · exact of_chunk spec761 cF761 600 25 m cnC761_24 (by omega) (by omega)
  · exact of_chunk spec761 cF761 625 25 m cnC761_25 (by omega) (by omega)
  · exact of_chunk spec761 cF761 650 25 m cnC761_26 (by omega) (by omega)
  · exact of_chunk spec761 cF761 675 25 m cnC761_27 (by omega) (by omega)
  · exact of_chunk spec761 cF761 700 25 m cnC761_28 (by omega) (by omega)
  · exact of_chunk spec761 cF761 725 25 m cnC761_29 (by omega) (by omega)
  · exact of_chunk spec761 cF761 750 25 m cnC761_30 (by omega) (by omega)
  · exact of_chunk spec761 cF761 775 25 m cnC761_31 (by omega) (by omega)
  · exact of_chunk spec761 cF761 800 25 m cnC761_32 (by omega) (by omega)
  · exact of_chunk spec761 cF761 825 25 m cnC761_33 (by omega) (by omega)
  · exact of_chunk spec761 cF761 850 25 m cnC761_34 (by omega) (by omega)
  · exact of_chunk spec761 cF761 875 25 m cnC761_35 (by omega) (by omega)
  · exact of_chunk spec761 cF761 900 25 m cnC761_36 (by omega) (by omega)
  · exact of_chunk spec761 cF761 925 25 m cnC761_37 (by omega) (by omega)
  · exact of_chunk spec761 cF761 950 25 m cnC761_38 (by omega) (by omega)
  · exact of_chunk spec761 cF761 975 25 m cnC761_39 (by omega) (by omega)
  · exact of_chunk spec761 cF761 1000 25 m cnC761_40 (by omega) (by omega)
  · exact of_chunk spec761 cF761 1025 25 m cnC761_41 (by omega) (by omega)
  · exact of_chunk spec761 cF761 1050 25 m cnC761_42 (by omega) (by omega)
  · exact of_chunk spec761 cF761 1075 25 m cnC761_43 (by omega) (by omega)
  · exact of_chunk spec761 cF761 1100 25 m cnC761_44 (by omega) (by omega)
  · exact of_chunk spec761 cF761 1125 25 m cnC761_45 (by omega) (by omega)
  · exact of_chunk spec761 cF761 1150 25 m cnC761_46 (by omega) (by omega)
  · exact of_chunk spec761 cF761 1175 25 m cnC761_47 (by omega) (by omega)
  · exact of_chunk spec761 cF761 1200 25 m cnC761_48 (by omega) (by omega)
  · exact of_chunk spec761 cF761 1225 25 m cnC761_49 (by omega) (by omega)
  · exact of_chunk spec761 cF761 1250 25 m cnC761_50 (by omega) (by omega)
  · exact of_chunk spec761 cF761 1275 25 m cnC761_51 (by omega) (by omega)
  · exact of_chunk spec761 cF761 1300 25 m cnC761_52 (by omega) (by omega)
  · exact of_chunk spec761 cF761 1325 25 m cnC761_53 (by omega) (by omega)
  · exact of_chunk spec761 cF761 1350 25 m cnC761_54 (by omega) (by omega)
  · exact of_chunk spec761 cF761 1375 25 m cnC761_55 (by omega) (by omega)
  · exact of_chunk spec761 cF761 1400 25 m cnC761_56 (by omega) (by omega)
  · exact of_chunk spec761 cF761 1425 25 m cnC761_57 (by omega) (by omega)
  · exact of_chunk spec761 cF761 1450 25 m cnC761_58 (by omega) (by omega)
  · exact of_chunk spec761 cF761 1475 25 m cnC761_59 (by omega) (by omega)
  · exact of_chunk spec761 cF761 1500 25 m cnC761_60 (by omega) (by omega)
  · exact of_chunk spec761 cF761 1525 25 m cnC761_61 (by omega) (by omega)
  · exact of_chunk spec761 cF761 1550 25 m cnC761_62 (by omega) (by omega)
  · exact of_chunk spec761 cF761 1575 25 m cnC761_63 (by omega) (by omega)
  · exact of_chunk spec761 cF761 1600 25 m cnC761_64 (by omega) (by omega)
  · exact of_chunk spec761 cF761 1625 25 m cnC761_65 (by omega) (by omega)
  · exact of_chunk spec761 cF761 1650 25 m cnC761_66 (by omega) (by omega)
  · exact of_chunk spec761 cF761 1675 25 m cnC761_67 (by omega) (by omega)
  · exact of_chunk spec761 cF761 1700 25 m cnC761_68 (by omega) (by omega)
  · exact of_chunk spec761 cF761 1725 25 m cnC761_69 (by omega) (by omega)
  · exact of_chunk spec761 cF761 1750 25 m cnC761_70 (by omega) (by omega)
  · exact of_chunk spec761 cF761 1775 25 m cnC761_71 (by omega) (by omega)
  · exact of_chunk spec761 cF761 1800 25 m cnC761_72 (by omega) (by omega)
  · exact of_chunk spec761 cF761 1825 25 m cnC761_73 (by omega) (by omega)
  · exact of_chunk spec761 cF761 1850 25 m cnC761_74 (by omega) (by omega)
  · exact of_chunk spec761 cF761 1875 25 m cnC761_75 (by omega) (by omega)
  · exact of_chunk spec761 cF761 1900 25 m cnC761_76 (by omega) (by omega)
  · exact of_chunk spec761 cF761 1925 25 m cnC761_77 (by omega) (by omega)
  · exact of_chunk spec761 cF761 1950 25 m cnC761_78 (by omega) (by omega)
  · exact of_chunk spec761 cF761 1975 25 m cnC761_79 (by omega) (by omega)
  · exact of_chunk spec761 cF761 2000 25 m cnC761_80 (by omega) (by omega)
  · exact of_chunk spec761 cF761 2025 25 m cnC761_81 (by omega) (by omega)
  · exact of_chunk spec761 cF761 2050 25 m cnC761_82 (by omega) (by omega)
  · exact of_chunk spec761 cF761 2075 25 m cnC761_83 (by omega) (by omega)
  · exact of_chunk spec761 cF761 2100 25 m cnC761_84 (by omega) (by omega)
  · exact of_chunk spec761 cF761 2125 25 m cnC761_85 (by omega) (by omega)
  · exact of_chunk spec761 cF761 2150 25 m cnC761_86 (by omega) (by omega)
  · exact of_chunk spec761 cF761 2175 25 m cnC761_87 (by omega) (by omega)
  · exact of_chunk spec761 cF761 2200 25 m cnC761_88 (by omega) (by omega)
  · exact of_chunk spec761 cF761 2225 25 m cnC761_89 (by omega) (by omega)
  · exact of_chunk spec761 cF761 2250 25 m cnC761_90 (by omega) (by omega)
  · exact of_chunk spec761 cF761 2275 25 m cnC761_91 (by omega) (by omega)
  · exact of_chunk spec761 cF761 2300 25 m cnC761_92 (by omega) (by omega)
  · exact of_chunk spec761 cF761 2325 25 m cnC761_93 (by omega) (by omega)
  · exact of_chunk spec761 cF761 2350 25 m cnC761_94 (by omega) (by omega)
  · exact of_chunk spec761 cF761 2375 25 m cnC761_95 (by omega) (by omega)
  · exact of_chunk spec761 cF761 2400 25 m cnC761_96 (by omega) (by omega)
  · exact of_chunk spec761 cF761 2425 25 m cnC761_97 (by omega) (by omega)
  · exact of_chunk spec761 cF761 2450 25 m cnC761_98 (by omega) (by omega)
  · exact of_chunk spec761 cF761 2475 25 m cnC761_99 (by omega) (by omega)
  · exact of_chunk spec761 cF761 2500 25 m cnC761_100 (by omega) (by omega)
  · exact of_chunk spec761 cF761 2525 25 m cnC761_101 (by omega) (by omega)
  · exact of_chunk spec761 cF761 2550 25 m cnC761_102 (by omega) (by omega)
  · exact of_chunk spec761 cF761 2575 25 m cnC761_103 (by omega) (by omega)
  · exact of_chunk spec761 cF761 2600 25 m cnC761_104 (by omega) (by omega)
  · exact of_chunk spec761 cF761 2625 25 m cnC761_105 (by omega) (by omega)
  · exact of_chunk spec761 cF761 2650 25 m cnC761_106 (by omega) (by omega)
  · exact of_chunk spec761 cF761 2675 25 m cnC761_107 (by omega) (by omega)
  · exact of_chunk spec761 cF761 2700 25 m cnC761_108 (by omega) (by omega)
  · exact of_chunk spec761 cF761 2725 25 m cnC761_109 (by omega) (by omega)
  · exact of_chunk spec761 cF761 2750 25 m cnC761_110 (by omega) (by omega)
  · exact of_chunk spec761 cF761 2775 25 m cnC761_111 (by omega) (by omega)
  · exact of_chunk spec761 cF761 2800 25 m cnC761_112 (by omega) (by omega)
  · exact of_chunk spec761 cF761 2825 25 m cnC761_113 (by omega) (by omega)
  · exact of_chunk spec761 cF761 2850 25 m cnC761_114 (by omega) (by omega)
  · exact of_chunk spec761 cF761 2875 25 m cnC761_115 (by omega) (by omega)
  · exact of_chunk spec761 cF761 2900 25 m cnC761_116 (by omega) (by omega)
  · exact of_chunk spec761 cF761 2925 25 m cnC761_117 (by omega) (by omega)
  · exact of_chunk spec761 cF761 2950 25 m cnC761_118 (by omega) (by omega)
  · exact of_chunk spec761 cF761 2975 25 m cnC761_119 (by omega) (by omega)
  · exact of_chunk spec761 cF761 3000 25 m cnC761_120 (by omega) (by omega)
  · exact of_chunk spec761 cF761 3025 25 m cnC761_121 (by omega) (by omega)
  · exact of_chunk spec761 cF761 3050 25 m cnC761_122 (by omega) (by omega)
  · exact of_chunk spec761 cF761 3075 25 m cnC761_123 (by omega) (by omega)
  · exact of_chunk spec761 cF761 3100 25 m cnC761_124 (by omega) (by omega)
  · exact of_chunk spec761 cF761 3125 25 m cnC761_125 (by omega) (by omega)
  · exact of_chunk spec761 cF761 3150 25 m cnC761_126 (by omega) (by omega)
  · exact of_chunk spec761 cF761 3175 25 m cnC761_127 (by omega) (by omega)
  · exact of_chunk spec761 cF761 3200 25 m cnC761_128 (by omega) (by omega)
  · exact of_chunk spec761 cF761 3225 25 m cnC761_129 (by omega) (by omega)
  · exact of_chunk spec761 cF761 3250 25 m cnC761_130 (by omega) (by omega)
  · exact of_chunk spec761 cF761 3275 25 m cnC761_131 (by omega) (by omega)
  · exact of_chunk spec761 cF761 3300 25 m cnC761_132 (by omega) (by omega)
  · exact of_chunk spec761 cF761 3325 25 m cnC761_133 (by omega) (by omega)
  · exact of_chunk spec761 cF761 3350 25 m cnC761_134 (by omega) (by omega)
  · exact of_chunk spec761 cF761 3375 25 m cnC761_135 (by omega) (by omega)
  · exact of_chunk spec761 cF761 3400 25 m cnC761_136 (by omega) (by omega)
  · exact of_chunk spec761 cF761 3425 25 m cnC761_137 (by omega) (by omega)
  · exact of_chunk spec761 cF761 3450 25 m cnC761_138 (by omega) (by omega)
  · exact of_chunk spec761 cF761 3475 25 m cnC761_139 (by omega) (by omega)
  · exact of_chunk spec761 cF761 3500 25 m cnC761_140 (by omega) (by omega)
  · exact of_chunk spec761 cF761 3525 25 m cnC761_141 (by omega) (by omega)
  · exact of_chunk spec761 cF761 3550 25 m cnC761_142 (by omega) (by omega)
  · exact of_chunk spec761 cF761 3575 25 m cnC761_143 (by omega) (by omega)
  · exact of_chunk spec761 cF761 3600 25 m cnC761_144 (by omega) (by omega)
  · exact of_chunk spec761 cF761 3625 25 m cnC761_145 (by omega) (by omega)
  · exact of_chunk spec761 cF761 3650 25 m cnC761_146 (by omega) (by omega)
  · exact of_chunk spec761 cF761 3675 25 m cnC761_147 (by omega) (by omega)
  · exact of_chunk spec761 cF761 3700 25 m cnC761_148 (by omega) (by omega)
  · exact of_chunk spec761 cF761 3725 25 m cnC761_149 (by omega) (by omega)
  · exact of_chunk spec761 cF761 3750 25 m cnC761_150 (by omega) (by omega)
  · exact of_chunk spec761 cF761 3775 25 m cnC761_151 (by omega) (by omega)
  · exact of_chunk spec761 cF761 3800 25 m cnC761_152 (by omega) (by omega)
  · exact of_chunk spec761 cF761 3825 25 m cnC761_153 (by omega) (by omega)
  · exact of_chunk spec761 cF761 3850 25 m cnC761_154 (by omega) (by omega)
  · exact of_chunk spec761 cF761 3875 25 m cnC761_155 (by omega) (by omega)
  · exact of_chunk spec761 cF761 3900 25 m cnC761_156 (by omega) (by omega)
  · exact of_chunk spec761 cF761 3925 25 m cnC761_157 (by omega) (by omega)
  · exact of_chunk spec761 cF761 3950 25 m cnC761_158 (by omega) (by omega)
  · exact of_chunk spec761 cF761 3975 25 m cnC761_159 (by omega) (by omega)
  · exact of_chunk spec761 cF761 4000 25 m cnC761_160 (by omega) (by omega)
  · exact of_chunk spec761 cF761 4025 25 m cnC761_161 (by omega) (by omega)
  · exact of_chunk spec761 cF761 4050 25 m cnC761_162 (by omega) (by omega)
  · exact of_chunk spec761 cF761 4075 25 m cnC761_163 (by omega) (by omega)
  · exact of_chunk spec761 cF761 4100 25 m cnC761_164 (by omega) (by omega)
  · exact of_chunk spec761 cF761 4125 25 m cnC761_165 (by omega) (by omega)
  · exact of_chunk spec761 cF761 4150 25 m cnC761_166 (by omega) (by omega)
  · exact of_chunk spec761 cF761 4175 25 m cnC761_167 (by omega) (by omega)
  · exact of_chunk spec761 cF761 4200 25 m cnC761_168 (by omega) (by omega)
  · exact of_chunk spec761 cF761 4225 25 m cnC761_169 (by omega) (by omega)
  · exact of_chunk spec761 cF761 4250 25 m cnC761_170 (by omega) (by omega)
  · exact of_chunk spec761 cF761 4275 25 m cnC761_171 (by omega) (by omega)
  · exact of_chunk spec761 cF761 4300 25 m cnC761_172 (by omega) (by omega)
  · exact of_chunk spec761 cF761 4325 25 m cnC761_173 (by omega) (by omega)
  · exact of_chunk spec761 cF761 4350 25 m cnC761_174 (by omega) (by omega)
  · exact of_chunk spec761 cF761 4375 25 m cnC761_175 (by omega) (by omega)
  · exact of_chunk spec761 cF761 4400 25 m cnC761_176 (by omega) (by omega)
  · exact of_chunk spec761 cF761 4425 25 m cnC761_177 (by omega) (by omega)
  · exact of_chunk spec761 cF761 4450 25 m cnC761_178 (by omega) (by omega)
  · exact of_chunk spec761 cF761 4475 25 m cnC761_179 (by omega) (by omega)
  · exact of_chunk spec761 cF761 4500 25 m cnC761_180 (by omega) (by omega)
  · exact of_chunk spec761 cF761 4525 25 m cnC761_181 (by omega) (by omega)
  · exact of_chunk spec761 cF761 4550 25 m cnC761_182 (by omega) (by omega)
  · exact of_chunk spec761 cF761 4575 25 m cnC761_183 (by omega) (by omega)
  · exact of_chunk spec761 cF761 4600 25 m cnC761_184 (by omega) (by omega)
  · exact of_chunk spec761 cF761 4625 25 m cnC761_185 (by omega) (by omega)
  · exact of_chunk spec761 cF761 4650 25 m cnC761_186 (by omega) (by omega)
  · exact of_chunk spec761 cF761 4675 25 m cnC761_187 (by omega) (by omega)
  · exact of_chunk spec761 cF761 4700 25 m cnC761_188 (by omega) (by omega)
  · exact of_chunk spec761 cF761 4725 25 m cnC761_189 (by omega) (by omega)
  · exact of_chunk spec761 cF761 4750 25 m cnC761_190 (by omega) (by omega)
  · exact of_chunk spec761 cF761 4775 25 m cnC761_191 (by omega) (by omega)
  · exact of_chunk spec761 cF761 4800 25 m cnC761_192 (by omega) (by omega)
  · exact of_chunk spec761 cF761 4825 25 m cnC761_193 (by omega) (by omega)
  · exact of_chunk spec761 cF761 4850 25 m cnC761_194 (by omega) (by omega)
  · exact of_chunk spec761 cF761 4875 25 m cnC761_195 (by omega) (by omega)
  · exact of_chunk spec761 cF761 4900 25 m cnC761_196 (by omega) (by omega)
  · exact of_chunk spec761 cF761 4925 25 m cnC761_197 (by omega) (by omega)
  · exact of_chunk spec761 cF761 4950 25 m cnC761_198 (by omega) (by omega)
  · exact of_chunk spec761 cF761 4975 25 m cnC761_199 (by omega) (by omega)
  · exact of_chunk spec761 cF761 5000 25 m cnC761_200 (by omega) (by omega)
  · exact of_chunk spec761 cF761 5025 25 m cnC761_201 (by omega) (by omega)
  · exact of_chunk spec761 cF761 5050 25 m cnC761_202 (by omega) (by omega)
  · exact of_chunk spec761 cF761 5075 25 m cnC761_203 (by omega) (by omega)
  · exact of_chunk spec761 cF761 5100 25 m cnC761_204 (by omega) (by omega)
  · exact of_chunk spec761 cF761 5125 25 m cnC761_205 (by omega) (by omega)
  · exact of_chunk spec761 cF761 5150 25 m cnC761_206 (by omega) (by omega)
  · exact of_chunk spec761 cF761 5175 25 m cnC761_207 (by omega) (by omega)
  · exact of_chunk spec761 cF761 5200 25 m cnC761_208 (by omega) (by omega)
  · exact of_chunk spec761 cF761 5225 25 m cnC761_209 (by omega) (by omega)
  · exact of_chunk spec761 cF761 5250 25 m cnC761_210 (by omega) (by omega)
  · exact of_chunk spec761 cF761 5275 25 m cnC761_211 (by omega) (by omega)
  · exact of_chunk spec761 cF761 5300 25 m cnC761_212 (by omega) (by omega)
  · exact of_chunk spec761 cF761 5325 25 m cnC761_213 (by omega) (by omega)
  · exact of_chunk spec761 cF761 5350 25 m cnC761_214 (by omega) (by omega)
  · exact of_chunk spec761 cF761 5375 25 m cnC761_215 (by omega) (by omega)
  · exact of_chunk spec761 cF761 5400 25 m cnC761_216 (by omega) (by omega)
  · exact of_chunk spec761 cF761 5425 25 m cnC761_217 (by omega) (by omega)
  · exact of_chunk spec761 cF761 5450 25 m cnC761_218 (by omega) (by omega)
  · exact of_chunk spec761 cF761 5475 25 m cnC761_219 (by omega) (by omega)
  · exact of_chunk spec761 cF761 5500 25 m cnC761_220 (by omega) (by omega)
  · exact of_chunk spec761 cF761 5525 25 m cnC761_221 (by omega) (by omega)
  · exact of_chunk spec761 cF761 5550 25 m cnC761_222 (by omega) (by omega)
  · exact of_chunk spec761 cF761 5575 25 m cnC761_223 (by omega) (by omega)
  · exact of_chunk spec761 cF761 5600 25 m cnC761_224 (by omega) (by omega)
  · exact of_chunk spec761 cF761 5625 25 m cnC761_225 (by omega) (by omega)
  · exact of_chunk spec761 cF761 5650 25 m cnC761_226 (by omega) (by omega)
  · exact of_chunk spec761 cF761 5675 25 m cnC761_227 (by omega) (by omega)
  · exact of_chunk spec761 cF761 5700 25 m cnC761_228 (by omega) (by omega)
  · exact of_chunk spec761 cF761 5725 25 m cnC761_229 (by omega) (by omega)
  · exact of_chunk spec761 cF761 5750 25 m cnC761_230 (by omega) (by omega)
  · exact of_chunk spec761 cF761 5775 25 m cnC761_231 (by omega) (by omega)
  · exact of_chunk spec761 cF761 5800 25 m cnC761_232 (by omega) (by omega)
  · exact of_chunk spec761 cF761 5825 25 m cnC761_233 (by omega) (by omega)
  · exact of_chunk spec761 cF761 5850 25 m cnC761_234 (by omega) (by omega)
  · exact of_chunk spec761 cF761 5875 25 m cnC761_235 (by omega) (by omega)
  · exact of_chunk spec761 cF761 5900 25 m cnC761_236 (by omega) (by omega)
  · exact of_chunk spec761 cF761 5925 25 m cnC761_237 (by omega) (by omega)
  · exact of_chunk spec761 cF761 5950 25 m cnC761_238 (by omega) (by omega)
  · exact of_chunk spec761 cF761 5975 25 m cnC761_239 (by omega) (by omega)
  · exact of_chunk spec761 cF761 6000 25 m cnC761_240 (by omega) (by omega)
  · exact of_chunk spec761 cF761 6025 25 m cnC761_241 (by omega) (by omega)
  · exact of_chunk spec761 cF761 6050 25 m cnC761_242 (by omega) (by omega)
  · exact of_chunk spec761 cF761 6075 25 m cnC761_243 (by omega) (by omega)
  · exact of_chunk spec761 cF761 6100 25 m cnC761_244 (by omega) (by omega)
  · exact of_chunk spec761 cF761 6125 25 m cnC761_245 (by omega) (by omega)
  · exact of_chunk spec761 cF761 6150 25 m cnC761_246 (by omega) (by omega)
  · exact of_chunk spec761 cF761 6175 25 m cnC761_247 (by omega) (by omega)
  · exact of_chunk spec761 cF761 6200 25 m cnC761_248 (by omega) (by omega)
  · exact of_chunk spec761 cF761 6225 25 m cnC761_249 (by omega) (by omega)
  · exact of_chunk spec761 cF761 6250 25 m cnC761_250 (by omega) (by omega)
  · exact of_chunk spec761 cF761 6275 25 m cnC761_251 (by omega) (by omega)
  · exact of_chunk spec761 cF761 6300 25 m cnC761_252 (by omega) (by omega)
  · exact of_chunk spec761 cF761 6325 25 m cnC761_253 (by omega) (by omega)
  · exact of_chunk spec761 cF761 6350 25 m cnC761_254 (by omega) (by omega)
  · exact of_chunk spec761 cF761 6375 25 m cnC761_255 (by omega) (by omega)
  · exact of_chunk spec761 cF761 6400 25 m cnC761_256 (by omega) (by omega)
  · exact of_chunk spec761 cF761 6425 25 m cnC761_257 (by omega) (by omega)
  · exact of_chunk spec761 cF761 6450 25 m cnC761_258 (by omega) (by omega)
  · exact of_chunk spec761 cF761 6475 25 m cnC761_259 (by omega) (by omega)
  · exact of_chunk spec761 cF761 6500 25 m cnC761_260 (by omega) (by omega)
  · exact of_chunk spec761 cF761 6525 25 m cnC761_261 (by omega) (by omega)
  · exact of_chunk spec761 cF761 6550 25 m cnC761_262 (by omega) (by omega)
  · exact of_chunk spec761 cF761 6575 25 m cnC761_263 (by omega) (by omega)
  · exact of_chunk spec761 cF761 6600 25 m cnC761_264 (by omega) (by omega)
  · exact of_chunk spec761 cF761 6625 25 m cnC761_265 (by omega) (by omega)
  · exact of_chunk spec761 cF761 6650 25 m cnC761_266 (by omega) (by omega)
  · exact of_chunk spec761 cF761 6675 25 m cnC761_267 (by omega) (by omega)
  · exact of_chunk spec761 cF761 6700 25 m cnC761_268 (by omega) (by omega)
  · exact of_chunk spec761 cF761 6725 25 m cnC761_269 (by omega) (by omega)
  · exact of_chunk spec761 cF761 6750 25 m cnC761_270 (by omega) (by omega)
  · exact of_chunk spec761 cF761 6775 25 m cnC761_271 (by omega) (by omega)
  · exact of_chunk spec761 cF761 6800 25 m cnC761_272 (by omega) (by omega)
  · exact of_chunk spec761 cF761 6825 25 m cnC761_273 (by omega) (by omega)
  · exact of_chunk spec761 cF761 6850 25 m cnC761_274 (by omega) (by omega)
  · exact of_chunk spec761 cF761 6875 25 m cnC761_275 (by omega) (by omega)
  · exact of_chunk spec761 cF761 6900 25 m cnC761_276 (by omega) (by omega)
  · exact of_chunk spec761 cF761 6925 25 m cnC761_277 (by omega) (by omega)
  · exact of_chunk spec761 cF761 6950 25 m cnC761_278 (by omega) (by omega)
  · exact of_chunk spec761 cF761 6975 25 m cnC761_279 (by omega) (by omega)
  · exact of_chunk spec761 cF761 7000 25 m cnC761_280 (by omega) (by omega)
  · exact of_chunk spec761 cF761 7025 25 m cnC761_281 (by omega) (by omega)
  · exact of_chunk spec761 cF761 7050 25 m cnC761_282 (by omega) (by omega)
  · exact of_chunk spec761 cF761 7075 25 m cnC761_283 (by omega) (by omega)
  · exact of_chunk spec761 cF761 7100 25 m cnC761_284 (by omega) (by omega)
  · exact of_chunk spec761 cF761 7125 25 m cnC761_285 (by omega) (by omega)
  · exact of_chunk spec761 cF761 7150 25 m cnC761_286 (by omega) (by omega)
  · exact of_chunk spec761 cF761 7175 25 m cnC761_287 (by omega) (by omega)
  · exact of_chunk spec761 cF761 7200 25 m cnC761_288 (by omega) (by omega)
  · exact of_chunk spec761 cF761 7225 25 m cnC761_289 (by omega) (by omega)
  · exact of_chunk spec761 cF761 7250 25 m cnC761_290 (by omega) (by omega)
  · exact of_chunk spec761 cF761 7275 25 m cnC761_291 (by omega) (by omega)
  · exact of_chunk spec761 cF761 7300 25 m cnC761_292 (by omega) (by omega)
  · exact of_chunk spec761 cF761 7325 25 m cnC761_293 (by omega) (by omega)
  · exact of_chunk spec761 cF761 7350 25 m cnC761_294 (by omega) (by omega)
  · exact of_chunk spec761 cF761 7375 25 m cnC761_295 (by omega) (by omega)
  · exact of_chunk spec761 cF761 7400 25 m cnC761_296 (by omega) (by omega)
  · exact of_chunk spec761 cF761 7425 25 m cnC761_297 (by omega) (by omega)
  · exact of_chunk spec761 cF761 7450 25 m cnC761_298 (by omega) (by omega)
  · exact of_chunk spec761 cF761 7475 25 m cnC761_299 (by omega) (by omega)
  · exact of_chunk spec761 cF761 7500 25 m cnC761_300 (by omega) (by omega)
  · exact of_chunk spec761 cF761 7525 25 m cnC761_301 (by omega) (by omega)
  · exact of_chunk spec761 cF761 7550 25 m cnC761_302 (by omega) (by omega)
  · exact of_chunk spec761 cF761 7575 25 m cnC761_303 (by omega) (by omega)
  · exact of_chunk spec761 cF761 7600 25 m cnC761_304 (by omega) (by omega)
  · exact of_chunk spec761 cF761 7625 25 m cnC761_305 (by omega) (by omega)
  · exact of_chunk spec761 cF761 7650 25 m cnC761_306 (by omega) (by omega)
  · exact of_chunk spec761 cF761 7675 25 m cnC761_307 (by omega) (by omega)
  · exact of_chunk spec761 cF761 7700 25 m cnC761_308 (by omega) (by omega)
  · exact of_chunk spec761 cF761 7725 25 m cnC761_309 (by omega) (by omega)
  · exact of_chunk spec761 cF761 7750 25 m cnC761_310 (by omega) (by omega)
  · exact of_chunk spec761 cF761 7775 25 m cnC761_311 (by omega) (by omega)
theorem cn761 : ∀ m < 7800, m ≠ 5 → m ≠ 9 → m ≠ 13 → m ≠ 17 → m ≠ 25 → m ≠ 29 → m ≠ 37 → m ≠ 41 → m ≠ 45 → m ≠ 49 → m ≠ 53 → m ≠ 61 → m ≠ 65 → m ≠ 73 → m ≠ 81 → m ≠ 85 → m ≠ 89 → m ≠ 97 → m ≠ 101 → m ≠ 109 → m ≠ 113 → m ≠ 117 → m ≠ 121 → m ≠ 125 → m ≠ 137 → m ≠ 145 → m ≠ 149 → m ≠ 153 → m ≠ 157 → m ≠ 169 → m ≠ 173 → m ≠ 181 → m ≠ 185 → m ≠ 193 → m ≠ 197 → m ≠ 205 → m ≠ 221 → m ≠ 225 → m ≠ 229 → m ≠ 233 → m ≠ 241 → m ≠ 245 → m ≠ 257 → m ≠ 261 → m ≠ 265 → m ≠ 269 → m ≠ 277 → m ≠ 281 → m ≠ 289 → m ≠ 293 → m ≠ 305 → m ≠ 313 → m ≠ 317 → m ≠ 337 → m ≠ 353 → m ≠ 361 → m ≠ 365 → m ≠ 369 → m ≠ 373 → m ≠ 389 → m ≠ 405 → m ≠ 425 → m ≠ 445 → m ≠ 449 → m ≠ 461 → m ≠ 493 → m ≠ 529 → m ≠ 533 → m ≠ 549 → m ≠ 557 → m ≠ 569 → m ≠ 585 → m ≠ 593 → m ≠ 613 → m ≠ 617 → m ≠ 625 → m ≠ 629 → m ≠ 641 → m ≠ 657 → m ≠ 661 → m ≠ 677 → m ≠ 709 → m ≠ 729 → m ≠ 733 → m ≠ 745 → m ≠ 757 → m ≠ 793 → m ≠ 801 → m ≠ 809 → m ≠ 833 → m ≠ 845 → m ≠ 857 → m ≠ 865 → m ≠ 877 → m ≠ 881 → m ≠ 901 → m ≠ 929 → m ≠ 941 → m ≠ 949 → m ≠ 953 → m ≠ 961 → m ≠ 965 → m ≠ 985 → m ≠ 1013 → m ≠ 1021 → m ≠ 1025 → m ≠ 1033 → m ≠ 1053 → m ≠ 1061 → m ≠ 1069 → m ≠ 1117 → m ≠ 1125 → m ≠ 1129 → m ≠ 1157 → m ≠ 1165 → m ≠ 1181 → m ≠ 1189 → m ≠ 1193 → m ≠ 1201 → m ≠ 1205 → m ≠ 1229 → m ≠ 1289 → m ≠ 1305 → m ≠ 1321 → m ≠ 1341 → m ≠ 1345 → m ≠ 1369 → m ≠ 1373 → m ≠ 1381 → m ≠ 1453 → m ≠ 1465 → m ≠ 1481 → m ≠ 1517 → m ≠ 1521 → m ≠ 1525 → m ≠ 1549 → m ≠ 1557 → m ≠ 1613 → m ≠ 1621 → m ≠ 1625 → m ≠ 1649 → m ≠ 1665 → m ≠ 1669 → m ≠ 1693 → m ≠ 1697 → m ≠ 1709 → m ≠ 1717 → m ≠ 1737 → m ≠ 1741 → m ≠ 1745 → m ≠ 1769 → m ≠ 1773 → m ≠ 1825 → m ≠ 1849 → m ≠ 1853 → m ≠ 1861 → m ≠ 1885 → m ≠ 1889 → m ≠ 1901 → m ≠ 1913 → m ≠ 1921 → m ≠ 1937 → m ≠ 1973 → m ≠ 1985 → m ≠ 1993 → m ≠ 1997 → m ≠ 2005 → m ≠ 2009 → m ≠ 2017 → m ≠ 2025 → m ≠ 2045 → m ≠ 2053 → m ≠ 2057 → m ≠ 2069 → m ≠ 2089 → m ≠ 2097 → m ≠ 2105 → m ≠ 2117 → m ≠ 2129 → m ≠ 2137 → m ≠ 2153 → m ≠ 2165 → m ≠ 2169 → m ≠ 2173 → m ≠ 2197 → m ≠ 2205 → m ≠ 2209 → m ≠ 2213 → m ≠ 2225 → m ≠ 2249 → m ≠ 2257 → m ≠ 2273 → m ≠ 2285 → m ≠ 2309 → m ≠ 2329 → m ≠ 2349 → m ≠ 2357 → m ≠ 2385 → m ≠ 2393 → m ≠ 2405 → m ≠ 2421 → m ≠ 2437 → m ≠ 2477 → m ≠ 2509 → m ≠ 2545 → m ≠ 2549 → m ≠ 2557 → m ≠ 2561 → m ≠ 2581 → m ≠ 2593 → m ≠ 2605 → m ≠ 2617 → m ≠ 2637 → m ≠ 2657 → m ≠ 2669 → m ≠ 2677 → m ≠ 2689 → m ≠ 2701 → m ≠ 2705 → m ≠ 2729 → m ≠ 2753 → m ≠ 2777 → m ≠ 2797 → m ≠ 2801 → m ≠ 2837 → m ≠ 2885 → m ≠ 2925 → m ≠ 2969 → m ≠ 2989 → m ≠ 2997 → m ≠ 3005 → m ≠ 3029 → m ≠ 3037 → m ≠ 3077 → m ≠ 3089 → m ≠ 3109 → m ≠ 3121 → m ≠ 3125 → m ≠ 3133 → m ≠ 3141 → m ≠ 3169 → m ≠ 3181 → m ≠ 3185 → m ≠ 3217 → m ≠ 3221 → m ≠ 3233 → m ≠ 3257 → m ≠ 3265 → m ≠ 3293 → m ≠ 3313 → m ≠ 3329 → m ≠ 3365 → m ≠ 3373 → m ≠ 3393 → m ≠ 3433 → m ≠ 3445 → m ≠ 3449 → m ≠ 3461 → m ≠ 3469 → m ≠ 3481 → m ≠ 3485 → m ≠ 3497 → m ≠ 3505 → m ≠ 3533 → m ≠ 3541 → m ≠ 3573 → m ≠ 3577 → m ≠ 3581 → m ≠ 3593 → m ≠ 3609 → m ≠ 3613 → m ≠ 3625 → m ≠ 3681 → m ≠ 3697 → m ≠ 3701 → m ≠ 3725 → m ≠ 3733 → m ≠ 3761 → m ≠ 3789 → m ≠ 3793 → m ≠ 3797 → m ≠ 3809 → m ≠ 3821 → m ≠ 3833 → m ≠ 3845 → m ≠ 3853 → m ≠ 3865 → m ≠ 3869 → m ≠ 3881 → m ≠ 3893 → m ≠ 3897 → m ≠ 3969 → m ≠ 3977 → m ≠ 3985 → m ≠ 3989 → m ≠ 4021 → m ≠ 4105 → m ≠ 4113 → m ≠ 4129 → m ≠ 4133 → m ≠ 4141 → m ≠ 4145 → m ≠ 4157 → m ≠ 4205 → m ≠ 4225 → m ≠ 4241 → m ≠ 4265 → m ≠ 4273 → m ≠ 4293 → m ≠ 4297 → m ≠ 4321 → m ≠ 4325 → m ≠ 4329 → m ≠ 4337 → m ≠ 4361 → m ≠ 4365 → m ≠ 4369 → m ≠ 4373 → m ≠ 4397 → m ≠ 4409 → m ≠ 4421 → m ≠ 4469 → m ≠ 4489 → m ≠ 4493 → m ≠ 4517 → m ≠ 4537 → m ≠ 4545 → m ≠ 4549 → m ≠ 4561 → m ≠ 4581 → m ≠ 4625 → m ≠ 4633 → m ≠ 4637 → m ≠ 4649 → m ≠ 4657 → m ≠ 4673 → m ≠ 4685 → m ≠ 4689 → m ≠ 4709 → m ≠ 4717 → m ≠ 4721 → m ≠ 4729 → m ≠ 4733 → m ≠ 4777 → m ≠ 4789 → m ≠ 4793 → m ≠ 4813 → m ≠ 4817 → m ≠ 4825 → m ≠ 4861 → m ≠ 4869 → m ≠ 4877 → m ≠ 4885 → m ≠ 4889 → m ≠ 4901 → m ≠ 4905 → m ≠ 4909 → m ≠ 4913 → m ≠ 4925 → m ≠ 4957 → m ≠ 4961 → m ≠ 4973 → m ≠ 4985 → m ≠ 4993 → m ≠ 5017 → m ≠ 5041 → m ≠ 5045 → m ≠ 5085 → m ≠ 5161 → m ≠ 5185 → m ≠ 5193 → m ≠ 5213 → m ≠ 5233 → m ≠ 5245 → m ≠ 5309 → m ≠ 5317 → m ≠ 5321 → m ≠ 5329 → m ≠ 5365 → m ≠ 5389 → m ≠ 5409 → m ≠ 5413 → m ≠ 5417 → m ≠ 5445 → m ≠ 5465 → m ≠ 5473 → m ≠ 5485 → m ≠ 5513 → m ≠ 5521 → m ≠ 5545 → m ≠ 5557 → m ≠ 5569 → m ≠ 5573 → m ≠ 5581 → m ≠ 5597 → m ≠ 5617 → m ≠ 5629 → m ≠ 5669 → m ≠ 5689 → m ≠ 5701 → m ≠ 5713 → m ≠ 5729 → m ≠ 5733 → m ≠ 5737 → m ≠ 5741 → m ≠ 5765 → m ≠ 5801 → m ≠ 5821 → m ≠ 5825 → m ≠ 5849 → m ≠ 5857 → m ≠ 5861 → m ≠ 5869 → m ≠ 5877 → m ≠ 5881 → m ≠ 5917 → m ≠ 5941 → m ≠ 5953 → m ≠ 6001 → m ≠ 6025 → m ≠ 6029 → m ≠ 6053 → m ≠ 6057 → m ≠ 6065 → m ≠ 6073 → m ≠ 6085 → m ≠ 6089 → m ≠ 6125 → m ≠ 6137 → m ≠ 6161 → m ≠ 6165 → m ≠ 6173 → m ≠ 6185 → m ≠ 6197 → m ≠ 6201 → m ≠ 6205 → m ≠ 6241 → m ≠ 6245 → m ≠ 6253 → m ≠ 6257 → m ≠ 6269 → m ≠ 6273 → m ≠ 6305 → m ≠ 6309 → m ≠ 6329 → m ≠ 6337 → m ≠ 6341 → m ≠ 6353 → m ≠ 6361 → m ≠ 6385 → m ≠ 6401 → m ≠ 6437 → m ≠ 6449 → m ≠ 6473 → m ≠ 6485 → m ≠ 6505 → m ≠ 6521 → m ≠ 6525 → m ≠ 6565 → m ≠ 6569 → m ≠ 6581 → m ≠ 6613 → m ≠ 6617 → m ≠ 6625 → m ≠ 6649 → m ≠ 6653 → m ≠ 6661 → m ≠ 6725 → m ≠ 6757 → m ≠ 6773 → m ≠ 6805 → m ≠ 6829 → m ≠ 6833 → m ≠ 6885 → m ≠ 6889 → m ≠ 6893 → m ≠ 6921 → m ≠ 6957 → m ≠ 6961 → m ≠ 6977 → m ≠ 6989 → m ≠ 7001 → m ≠ 7013 → m ≠ 7033 → m ≠ 7045 → m ≠ 7057 → m ≠ 7065 → m ≠ 7069 → m ≠ 7081 → m ≠ 7085 → m ≠ 7105 → m ≠ 7109 → m ≠ 7121 → m ≠ 7141 → m ≠ 7145 → m ≠ 7165 → m ≠ 7173 → m ≠ 7177 → m ≠ 7229 → m ≠ 7289 → m ≠ 7301 → m ≠ 7325 → m ≠ 7345 → m ≠ 7349 → m ≠ 7369 → m ≠ 7373 → m ≠ 7381 → m ≠ 7389 → m ≠ 7393 → m ≠ 7421 → m ≠ 7433 → m ≠ 7445 → m ≠ 7461 → m ≠ 7465 → m ≠ 7501 → m ≠ 7541 → m ≠ 7561 → m ≠ 7565 → m ≠ 7569 → m ≠ 7577 → m ≠ 7589 → m ≠ 7621 → m ≠ 7633 → m ≠ 7649 → m ≠ 7677 → m ≠ 7681 → m ≠ 7685 → m ≠ 7717 → m ≠ 7741 → m ≠ 7753 → m ≠ 7757 → m ≠ 7765 → m ≠ 7793 → 0 ≤ cF761 m := by
  intro m hm h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35 h36 h37 h38 h39 h40 h41 h42 h43 h44 h45 h46 h47 h48 h49 h50 h51 h52 h53 h54 h55 h56 h57 h58 h59 h60 h61 h62 h63 h64 h65 h66 h67 h68 h69 h70 h71 h72 h73 h74 h75 h76 h77 h78 h79 h80 h81 h82 h83 h84 h85 h86 h87 h88 h89 h90 h91 h92 h93 h94 h95 h96 h97 h98 h99 h100 h101 h102 h103 h104 h105 h106 h107 h108 h109 h110 h111 h112 h113 h114 h115 h116 h117 h118 h119 h120 h121 h122 h123 h124 h125 h126 h127 h128 h129 h130 h131 h132 h133 h134 h135 h136 h137 h138 h139 h140 h141 h142 h143 h144 h145 h146 h147 h148 h149 h150 h151 h152 h153 h154 h155 h156 h157 h158 h159 h160 h161 h162 h163 h164 h165 h166 h167 h168 h169 h170 h171 h172 h173 h174 h175 h176 h177 h178 h179 h180 h181 h182 h183 h184 h185 h186 h187 h188 h189 h190 h191 h192 h193 h194 h195 h196 h197 h198 h199 h200 h201 h202 h203 h204 h205 h206 h207 h208 h209 h210 h211 h212 h213 h214 h215 h216 h217 h218 h219 h220 h221 h222 h223 h224 h225 h226 h227 h228 h229 h230 h231 h232 h233 h234 h235 h236 h237 h238 h239 h240 h241 h242 h243 h244 h245 h246 h247 h248 h249 h250 h251 h252 h253 h254 h255 h256 h257 h258 h259 h260 h261 h262 h263 h264 h265 h266 h267 h268 h269 h270 h271 h272 h273 h274 h275 h276 h277 h278 h279 h280 h281 h282 h283 h284 h285 h286 h287 h288 h289 h290 h291 h292 h293 h294 h295 h296 h297 h298 h299 h300 h301 h302 h303 h304 h305 h306 h307 h308 h309 h310 h311 h312 h313 h314 h315 h316 h317 h318 h319 h320 h321 h322 h323 h324 h325 h326 h327 h328 h329 h330 h331 h332 h333 h334 h335 h336 h337 h338 h339 h340 h341 h342 h343 h344 h345 h346 h347 h348 h349 h350 h351 h352 h353 h354 h355 h356 h357 h358 h359 h360 h361 h362 h363 h364 h365 h366 h367 h368 h369 h370 h371 h372 h373 h374 h375 h376 h377 h378 h379 h380 h381 h382 h383 h384 h385 h386 h387 h388 h389 h390 h391 h392 h393 h394 h395 h396 h397 h398 h399 h400 h401 h402 h403 h404 h405 h406 h407 h408 h409 h410 h411 h412 h413 h414 h415 h416 h417 h418 h419 h420 h421 h422 h423 h424 h425 h426 h427 h428 h429 h430 h431 h432 h433 h434 h435 h436 h437 h438 h439 h440 h441 h442 h443 h444 h445 h446 h447 h448 h449 h450 h451 h452 h453 h454 h455 h456 h457 h458 h459 h460 h461 h462 h463 h464 h465 h466 h467 h468 h469 h470 h471 h472 h473 h474 h475 h476 h477 h478 h479 h480 h481 h482 h483 h484 h485 h486 h487 h488 h489 h490 h491 h492 h493 h494 h495 h496 h497 h498 h499 h500 h501 h502 h503 h504 h505 h506 h507 h508 h509 h510 h511 h512 h513 h514 h515 h516 h517 h518 h519 h520 h521 h522 h523 h524 h525 h526 h527 h528 h529 h530 h531 h532
  rcases cn7610 m hm with h | h
  · simp only [spec761, List.mem_cons, List.not_mem_nil, or_false] at h
    omega
  · exact h
def Lq761 (k : ℕ) : ℚ := if k = 0 then (24062 : ℚ) else if k = 4 then (-1473685589 / 250000 : ℚ) else if k = 8 then (-3791883951 / 1000000 : ℚ) else if k = 12 then (-274365321 / 62500 : ℚ) else if k = 16 then (413676489 / 500000 : ℚ) else if k = 24 then (-6645773 / 25000 : ℚ) else if k = 28 then (-209476931 / 100000 : ℚ) else if k = 36 then (-140558337 / 500000 : ℚ) else if k = 40 then (48006217 / 50000 : ℚ) else if k = 44 then (122267001 / 250000 : ℚ) else if k = 48 then (-122540243 / 200000 : ℚ) else if k = 52 then (-267612373 / 250000 : ℚ) else if k = 60 then (1468788 / 3125 : ℚ) else if k = 64 then (125282133 / 250000 : ℚ) else if k = 72 then (6288531 / 31250 : ℚ) else if k = 80 then (49418847 / 200000 : ℚ) else if k = 84 then (-32865361 / 250000 : ℚ) else if k = 88 then (11414229 / 50000 : ℚ) else if k = 96 then (-46226601 / 100000 : ℚ) else if k = 100 then (-4757963 / 100000 : ℚ) else if k = 108 then (-6169203 / 50000 : ℚ) else if k = 112 then (-134277661 / 500000 : ℚ) else if k = 116 then (117911331 / 500000 : ℚ) else if k = 120 then (-3693943 / 20000 : ℚ) else if k = 124 then (8550579 / 62500 : ℚ) else if k = 136 then (-144426271 / 500000 : ℚ) else if k = 144 then (4141339 / 25000 : ℚ) else if k = 148 then (54614399 / 500000 : ℚ) else if k = 152 then (-3937383 / 62500 : ℚ) else if k = 156 then (-547723 / 2500 : ℚ) else if k = 168 then (216591 / 1600 : ℚ) else if k = 172 then (72539337 / 500000 : ℚ) else if k = 180 then (-33313941 / 250000 : ℚ) else if k = 184 then (23901 / 1250 : ℚ) else if k = 192 then (757631 / 12500 : ℚ) else if k = 196 then (4124711 / 500000 : ℚ) else if k = 204 then (-5669483 / 50000 : ℚ) else if k = 220 then (-14427939 / 250000 : ℚ) else if k = 224 then (4490721 / 500000 : ℚ) else if k = 228 then (-2666871 / 20000 : ℚ) else if k = 232 then (35701757 / 500000 : ℚ) else if k = 240 then (1514649 / 20000 : ℚ) else if k = 244 then (16954441 / 500000 : ℚ) else if k = 256 then (-3426513 / 500000 : ℚ) else if k = 260 then (6185451 / 100000 : ℚ) else if k = 264 then (3469501 / 62500 : ℚ) else if k = 268 then (12396397 / 250000 : ℚ) else if k = 276 then (-12971133 / 250000 : ℚ) else if k = 280 then (-2787681 / 100000 : ℚ) else if k = 288 then (-33931417 / 1000000 : ℚ) else if k = 292 then (12945449 / 250000 : ℚ) else if k = 304 then (-1991743 / 25000 : ℚ) else if k = 312 then (-48254271 / 500000 : ℚ) else if k = 316 then (-1972091 / 25000 : ℚ) else if k = 336 then (-5464683 / 100000 : ℚ) else if k = 352 then (-11377063 / 125000 : ℚ) else if k = 360 then (-47866757 / 1000000 : ℚ) else if k = 364 then (-3667917 / 125000 : ℚ) else if k = 368 then (-3561351 / 50000 : ℚ) else if k = 372 then (-16142133 / 500000 : ℚ) else if k = 388 then (-17499239 / 250000 : ℚ) else if k = 404 then (-16620669 / 500000 : ℚ) else if k = 424 then (-811033 / 250000 : ℚ) else if k = 444 then (-358391 / 12500 : ℚ) else if k = 448 then (-1959363 / 100000 : ℚ) else if k = 460 then (-6193791 / 125000 : ℚ) else if k = 492 then (-544717 / 25000 : ℚ) else if k = 528 then (-20754119 / 1000000 : ℚ) else if k = 532 then (-132657 / 2500 : ℚ) else if k = 548 then (-2451699 / 100000 : ℚ) else if k = 556 then (-2987883 / 100000 : ℚ) else if k = 568 then (-4828343 / 250000 : ℚ) else if k = 584 then (-388053 / 15625 : ℚ) else if k = 592 then (-15302797 / 500000 : ℚ) else if k = 612 then (-5176891 / 250000 : ℚ) else if k = 616 then (-11373039 / 500000 : ℚ) else if k = 624 then (-2197863 / 200000 : ℚ) else if k = 628 then (-568637 / 250000 : ℚ) else if k = 640 then (-6759 / 250 : ℚ) else if k = 656 then (-284823 / 31250 : ℚ) else if k = 660 then (-62279 / 2500 : ℚ) else if k = 676 then (-93497 / 100000 : ℚ) else if k = 708 then (-62007 / 5000 : ℚ) else if k = 728 then (-10364193 / 1000000 : ℚ) else if k = 732 then (-319194 / 15625 : ℚ) else if k = 744 then (-158501 / 15625 : ℚ) else if k = 756 then (-3124701 / 500000 : ℚ) else if k = 792 then (-184053 / 10000 : ℚ) else if k = 800 then (-179193 / 20000 : ℚ) else if k = 808 then (-145423 / 50000 : ℚ) else if k = 832 then (-1855133 / 500000 : ℚ) else if k = 844 then (-1447689 / 125000 : ℚ) else if k = 856 then (-6941063 / 500000 : ℚ) else if k = 864 then (-300937 / 25000 : ℚ) else if k = 876 then (-6388787 / 500000 : ℚ) else if k = 880 then (-8669 / 800 : ℚ) else if k = 900 then (-1399251 / 250000 : ℚ) else if k = 928 then (-4116839 / 500000 : ℚ) else if k = 940 then (-4955491 / 500000 : ℚ) else if k = 948 then (-745767 / 125000 : ℚ) else if k = 952 then (-2121899 / 500000 : ℚ) else if k = 960 then (-4909067 / 1000000 : ℚ) else if k = 964 then (-136493 / 31250 : ℚ) else if k = 984 then (-144813 / 250000 : ℚ) else if k = 1012 then (-7521 / 1250 : ℚ) else if k = 1020 then (-1398243 / 500000 : ℚ) else if k = 1024 then (-62659 / 50000 : ℚ) else if k = 1032 then (-365469 / 500000 : ℚ) else if k = 1052 then (-3067389 / 500000 : ℚ) else if k = 1060 then (-3426027 / 500000 : ℚ) else if k = 1068 then (-1397903 / 500000 : ℚ) else if k = 1116 then (-480879 / 125000 : ℚ) else if k = 1124 then (-803133 / 250000 : ℚ) else if k = 1128 then (-1189161 / 250000 : ℚ) else if k = 1156 then (-241587 / 50000 : ℚ) else if k = 1164 then (-1020773 / 250000 : ℚ) else if k = 1180 then (-74691 / 100000 : ℚ) else if k = 1188 then (-4554 / 625 : ℚ) else if k = 1192 then (-233909 / 125000 : ℚ) else if k = 1200 then (-17557 / 5000 : ℚ) else if k = 1204 then (-13008 / 3125 : ℚ) else if k = 1228 then (-28231 / 6250 : ℚ) else if k = 1288 then (-379043 / 100000 : ℚ) else if k = 1304 then (-155229 / 50000 : ℚ) else if k = 1320 then (-4947 / 10000 : ℚ) else if k = 1340 then (-245721 / 125000 : ℚ) else if k = 1344 then (-150449 / 62500 : ℚ) else if k = 1368 then (-1431111 / 1000000 : ℚ) else if k = 1372 then (-793687 / 250000 : ℚ) else if k = 1380 then (-15747 / 12500 : ℚ) else if k = 1452 then (-261 / 1250 : ℚ) else if k = 1464 then (-573869 / 250000 : ℚ) else if k = 1480 then (-113491 / 50000 : ℚ) else if k = 1516 then (-29667 / 50000 : ℚ) else if k = 1520 then (-2027151 / 1000000 : ℚ) else if k = 1524 then (-5819 / 20000 : ℚ) else if k = 1548 then (-192213 / 100000 : ℚ) else if k = 1556 then (-52533 / 25000 : ℚ) else if k = 1612 then (-19201 / 31250 : ℚ) else if k = 1620 then (-452439 / 250000 : ℚ) else if k = 1624 then (-206919 / 125000 : ℚ) else if k = 1648 then (-97983 / 125000 : ℚ) else if k = 1664 then (-3939 / 15625 : ℚ) else if k = 1668 then (-62463 / 100000 : ℚ) else if k = 1692 then (-730639 / 500000 : ℚ) else if k = 1696 then (-401267 / 250000 : ℚ) else if k = 1708 then (-133483 / 100000 : ℚ) else if k = 1716 then (-18741 / 250000 : ℚ) else if k = 1736 then (-377013 / 500000 : ℚ) else if k = 1740 then (-2581 / 2500 : ℚ) else if k = 1744 then (-17649 / 50000 : ℚ) else if k = 1768 then (-2097 / 1250 : ℚ) else if k = 1772 then (-12477 / 125000 : ℚ) else if k = 1824 then (-22413 / 250000 : ℚ) else if k = 1848 then (-122421 / 200000 : ℚ) else if k = 1852 then (-42363 / 250000 : ℚ) else if k = 1860 then (-430807 / 500000 : ℚ) else if k = 1884 then (-39753 / 25000 : ℚ) else if k = 1888 then (-223499 / 500000 : ℚ) else if k = 1900 then (-89887 / 100000 : ℚ) else if k = 1912 then (-16856 / 15625 : ℚ) else if k = 1920 then (-5404 / 15625 : ℚ) else if k = 1936 then (-251517 / 250000 : ℚ) else if k = 1972 then (-51451 / 100000 : ℚ) else if k = 1984 then (-25973 / 31250 : ℚ) else if k = 1992 then (-231641 / 250000 : ℚ) else if k = 1996 then (-155063 / 250000 : ℚ) else if k = 2004 then (-1317 / 31250 : ℚ) else if k = 2008 then (-73213 / 100000 : ℚ) else if k = 2016 then (-18549 / 100000 : ℚ) else if k = 2024 then (-18279 / 200000 : ℚ) else if k = 2044 then (-29373 / 250000 : ℚ) else if k = 2052 then (-3281 / 10000 : ℚ) else if k = 2056 then (-105391 / 500000 : ℚ) else if k = 2068 then (-293 / 625 : ℚ) else if k = 2088 then (-81423 / 100000 : ℚ) else if k = 2096 then (-8697 / 12500 : ℚ) else if k = 2104 then (-13191 / 25000 : ℚ) else if k = 2116 then (-25833 / 50000 : ℚ) else if k = 2128 then (-12121 / 31250 : ℚ) else if k = 2136 then (-48227 / 100000 : ℚ) else if k = 2152 then (-37407 / 62500 : ℚ) else if k = 2164 then (-134691 / 250000 : ℚ) else if k = 2168 then (-70821 / 100000 : ℚ) else if k = 2172 then (-6839 / 6250 : ℚ) else if k = 2196 then (-1407 / 3125 : ℚ) else if k = 2204 then (-155463 / 500000 : ℚ) else if k = 2208 then (-172819 / 500000 : ℚ) else if k = 2212 then (-42911 / 62500 : ℚ) else if k = 2224 then (-7159 / 100000 : ℚ) else if k = 2248 then (-3354 / 3125 : ℚ) else if k = 2256 then (-679 / 5000 : ℚ) else if k = 2272 then (-62181 / 100000 : ℚ) else if k = 2284 then (-136227 / 250000 : ℚ) else if k = 2308 then (-1833 / 3125 : ℚ) else if k = 2328 then (-16621 / 62500 : ℚ) else if k = 2348 then (-1647 / 3125 : ℚ) else if k = 2356 then (-118531 / 250000 : ℚ) else if k = 2384 then (-23247 / 50000 : ℚ) else if k = 2392 then (-202279 / 500000 : ℚ) else if k = 2404 then (-16101 / 125000 : ℚ) else if k = 2420 then (-51051 / 125000 : ℚ) else if k = 2436 then (-25039 / 50000 : ℚ) else if k = 2476 then (-22857 / 125000 : ℚ) else if k = 2508 then (-96369 / 250000 : ℚ) else if k = 2544 then (-4353 / 50000 : ℚ) else if k = 2548 then (-3787 / 62500 : ℚ) else if k = 2556 then (-44919 / 250000 : ℚ) else if k = 2560 then (-6381 / 125000 : ℚ) else if k = 2580 then (-4133 / 10000 : ℚ) else if k = 2592 then (-69071 / 500000 : ℚ) else if k = 2604 then (-21967 / 125000 : ℚ) else if k = 2616 then (-200277 / 500000 : ℚ) else if k = 2636 then (-97359 / 250000 : ℚ) else if k = 2656 then (-181937 / 500000 : ℚ) else if k = 2668 then (-10043 / 62500 : ℚ) else if k = 2676 then (-35217 / 125000 : ℚ) else if k = 2688 then (-117249 / 500000 : ℚ) else if k = 2700 then (-2097 / 50000 : ℚ) else if k = 2704 then (-18249 / 62500 : ℚ) else if k = 2728 then (-673 / 20000 : ℚ) else if k = 2752 then (-11403 / 250000 : ℚ) else if k = 2776 then (-18299 / 100000 : ℚ) else if k = 2796 then (-156723 / 500000 : ℚ) else if k = 2800 then (-149793 / 500000 : ℚ) else if k = 2836 then (-119597 / 500000 : ℚ) else if k = 2884 then (-1371 / 125000 : ℚ) else if k = 2924 then (-23463 / 500000 : ℚ) else if k = 2968 then (-22829 / 125000 : ℚ) else if k = 2988 then (-2107 / 12500 : ℚ) else if k = 2996 then (-1341 / 31250 : ℚ) else if k = 3004 then (-2361 / 50000 : ℚ) else if k = 3028 then (-89427 / 250000 : ℚ) else if k = 3036 then (-24981 / 500000 : ℚ) else if k = 3076 then (-3897 / 50000 : ℚ) else if k = 3088 then (-11737 / 50000 : ℚ) else if k = 3108 then (-24487 / 125000 : ℚ) else if k = 3120 then (-16029 / 100000 : ℚ) else if k = 3124 then (-11253 / 250000 : ℚ) else if k = 3132 then (-9117 / 25000 : ℚ) else if k = 3140 then (-753 / 12500 : ℚ) else if k = 3168 then (-21373 / 100000 : ℚ) else if k = 3180 then (-17253 / 100000 : ℚ) else if k = 3184 then (-10017 / 62500 : ℚ) else if k = 3216 then (-207 / 6250 : ℚ) else if k = 3220 then (-20141 / 100000 : ℚ) else if k = 3232 then (-12649 / 50000 : ℚ) else if k = 3256 then (-9669 / 250000 : ℚ) else if k = 3264 then (-22659 / 250000 : ℚ) else if k = 3292 then (-1689 / 50000 : ℚ) else if k = 3312 then (-23541 / 125000 : ℚ) else if k = 3328 then (-203 / 2500 : ℚ) else if k = 3364 then (-35903 / 250000 : ℚ) else if k = 3372 then (-1161 / 125000 : ℚ) else if k = 3392 then (-2727 / 10000 : ℚ) else if k = 3432 then (-39177 / 500000 : ℚ) else if k = 3444 then (-30093 / 125000 : ℚ) else if k = 3448 then (-61361 / 500000 : ℚ) else if k = 3460 then (-43679 / 500000 : ℚ) else if k = 3468 then (-12573 / 100000 : ℚ) else if k = 3480 then (-4071 / 50000 : ℚ) else if k = 3484 then (-687 / 12500 : ℚ) else if k = 3496 then (-52923 / 250000 : ℚ) else if k = 3504 then (-673 / 25000 : ℚ) else if k = 3532 then (-16991 / 500000 : ℚ) else if k = 3540 then (-1297 / 20000 : ℚ) else if k = 3572 then (-14307 / 100000 : ℚ) else if k = 3576 then (-21 / 400 : ℚ) else if k = 3580 then (-14691 / 100000 : ℚ) else if k = 3592 then (-6519 / 50000 : ℚ) else if k = 3608 then (-363 / 50000 : ℚ) else if k = 3612 then (-10363 / 100000 : ℚ) else if k = 3624 then (-3573 / 25000 : ℚ) else if k = 3680 then (-10143 / 500000 : ℚ) else if k = 3696 then (-54341 / 500000 : ℚ) else if k = 3700 then (-2431 / 20000 : ℚ) else if k = 3724 then (-7553 / 500000 : ℚ) else if k = 3732 then (-61047 / 500000 : ℚ) else if k = 3760 then (-521 / 10000 : ℚ) else if k = 3788 then (-1827 / 20000 : ℚ) else if k = 3792 then (-33363 / 500000 : ℚ) else if k = 3796 then (-41287 / 500000 : ℚ) else if k = 3808 then (-12699 / 62500 : ℚ) else if k = 3820 then (-7503 / 62500 : ℚ) else if k = 3832 then (-51569 / 500000 : ℚ) else if k = 3844 then (-481 / 5000 : ℚ) else if k = 3852 then (-573 / 100000 : ℚ) else if k = 3864 then (-1003 / 15625 : ℚ) else if k = 3868 then (-19761 / 250000 : ℚ) else if k = 3880 then (-5487 / 50000 : ℚ) else if k = 3892 then (-69 / 1250 : ℚ) else if k = 3896 then (-46767 / 500000 : ℚ) else if k = 3968 then (-27027 / 500000 : ℚ) else if k = 3976 then (-1917 / 12500 : ℚ) else if k = 3984 then (-4653 / 125000 : ℚ) else if k = 3988 then (-843 / 20000 : ℚ) else if k = 4020 then (-31941 / 500000 : ℚ) else if k = 4104 then (-373 / 5000 : ℚ) else if k = 4112 then (-46557 / 500000 : ℚ) else if k = 4128 then (-8349 / 250000 : ℚ) else if k = 4132 then (-12291 / 500000 : ℚ) else if k = 4140 then (-179 / 12500 : ℚ) else if k = 4144 then (-19251 / 250000 : ℚ) else if k = 4156 then (-1298 / 15625 : ℚ) else if k = 4204 then (-47357 / 500000 : ℚ) else if k = 4224 then (-3749 / 250000 : ℚ) else if k = 4240 then (-8333 / 100000 : ℚ) else if k = 4264 then (-897 / 15625 : ℚ) else if k = 4272 then (-17613 / 250000 : ℚ) else if k = 4292 then (-7623 / 100000 : ℚ) else if k = 4296 then (-18361 / 250000 : ℚ) else if k = 4320 then (-4109 / 50000 : ℚ) else if k = 4324 then (-949 / 62500 : ℚ) else if k = 4328 then (-2619 / 125000 : ℚ) else if k = 4336 then (-28273 / 500000 : ℚ) else if k = 4360 then (-1967 / 50000 : ℚ) else if k = 4364 then (-189 / 3125 : ℚ) else if k = 4368 then (-557 / 250000 : ℚ) else if k = 4372 then (-2553 / 100000 : ℚ) else if k = 4396 then (-33001 / 500000 : ℚ) else if k = 4408 then (-14151 / 250000 : ℚ) else if k = 4420 then (-6851 / 100000 : ℚ) else if k = 4468 then (-1503 / 50000 : ℚ) else if k = 4488 then (-32897 / 1000000 : ℚ) else if k = 4492 then (-32763 / 500000 : ℚ) else if k = 4516 then (-23373 / 500000 : ℚ) else if k = 4536 then (-1401 / 50000 : ℚ) else if k = 4544 then (-1389 / 250000 : ℚ) else if k = 4548 then (-5993 / 100000 : ℚ) else if k = 4560 then (-2821 / 100000 : ℚ) else if k = 4580 then (-669 / 50000 : ℚ) else if k = 4624 then (-639 / 62500 : ℚ) else if k = 4632 then (-2961 / 50000 : ℚ) else if k = 4636 then (-24839 / 500000 : ℚ) else if k = 4648 then (-13 / 3125 : ℚ) else if k = 4656 then (-16107 / 500000 : ℚ) else if k = 4672 then (-1421 / 250000 : ℚ) else if k = 4684 then (-7619 / 250000 : ℚ) else if k = 4688 then (-33 / 1250 : ℚ) else if k = 4708 then (-441 / 31250 : ℚ) else if k = 4716 then (-2723 / 50000 : ℚ) else if k = 4720 then (-387 / 20000 : ℚ) else if k = 4728 then (-108 / 3125 : ℚ) else if k = 4732 then (-7067 / 250000 : ℚ) else if k = 4776 then (-183 / 25000 : ℚ) else if k = 4788 then (-1991 / 50000 : ℚ) else if k = 4792 then (-117 / 12500 : ℚ) else if k = 4812 then (-23651 / 500000 : ℚ) else if k = 4816 then (-451 / 15625 : ℚ) else if k = 4824 then (-2443 / 500000 : ℚ) else if k = 4860 then (-23253 / 500000 : ℚ) else if k = 4868 then (-4221 / 100000 : ℚ) else if k = 4876 then (-5063 / 125000 : ℚ) else if k = 4884 then (-10199 / 250000 : ℚ) else if k = 4888 then (-2747 / 62500 : ℚ) else if k = 4900 then (-1863 / 25000 : ℚ) else if k = 4904 then (-2907 / 250000 : ℚ) else if k = 4908 then (-483 / 250000 : ℚ) else if k = 4912 then (-963 / 50000 : ℚ) else if k = 4924 then (-317 / 500000 : ℚ) else if k = 4956 then (-21183 / 500000 : ℚ) else if k = 4960 then (-1683 / 50000 : ℚ) else if k = 4972 then (-20301 / 500000 : ℚ) else if k = 4984 then (-9269 / 250000 : ℚ) else if k = 4992 then (-18711 / 500000 : ℚ) else if k = 5016 then (-377 / 5000 : ℚ) else if k = 5040 then (-5041 / 250000 : ℚ) else if k = 5044 then (-849 / 50000 : ℚ) else if k = 5084 then (-5733 / 250000 : ℚ) else if k = 5160 then (-7239 / 125000 : ℚ) else if k = 5184 then (-249 / 25000 : ℚ) else if k = 5192 then (-741 / 500000 : ℚ) else if k = 5212 then (-363 / 125000 : ℚ) else if k = 5232 then (-833 / 250000 : ℚ) else if k = 5244 then (-47 / 10000 : ℚ) else if k = 5308 then (-5883 / 250000 : ℚ) else if k = 5316 then (-1989 / 250000 : ℚ) else if k = 5320 then (-143 / 12500 : ℚ) else if k = 5328 then (-4033 / 500000 : ℚ) else if k = 5364 then (-211 / 25000 : ℚ) else if k = 5388 then (-2277 / 250000 : ℚ) else if k = 5408 then (-609 / 100000 : ℚ) else if k = 5412 then (-12789 / 500000 : ℚ) else if k = 5416 then (-5959 / 250000 : ℚ) else if k = 5444 then (-6501 / 500000 : ℚ) else if k = 5464 then (-3201 / 125000 : ℚ) else if k = 5472 then (-108 / 3125 : ℚ) else if k = 5484 then (-551 / 25000 : ℚ) else if k = 5512 then (-651 / 125000 : ℚ) else if k = 5520 then (-481 / 20000 : ℚ) else if k = 5544 then (-181 / 10000 : ℚ) else if k = 5556 then (-1611 / 500000 : ℚ) else if k = 5568 then (-11151 / 500000 : ℚ) else if k = 5572 then (-8319 / 500000 : ℚ) else if k = 5580 then (-49 / 4000 : ℚ) else if k = 5596 then (-1211 / 50000 : ℚ) else if k = 5616 then (-187 / 5000 : ℚ) else if k = 5628 then (-1071 / 31250 : ℚ) else if k = 5668 then (-2119 / 100000 : ℚ) else if k = 5688 then (-3 / 125 : ℚ) else if k = 5700 then (-477 / 100000 : ℚ) else if k = 5712 then (-157 / 50000 : ℚ) else if k = 5728 then (-279 / 50000 : ℚ) else if k = 5732 then (-4851 / 250000 : ℚ) else if k = 5736 then (-3927 / 250000 : ℚ) else if k = 5740 then (-4437 / 500000 : ℚ) else if k = 5764 then (-99 / 5000 : ℚ) else if k = 5800 then (-73 / 50000 : ℚ) else if k = 5820 then (-27 / 1250 : ℚ) else if k = 5824 then (-1859 / 500000 : ℚ) else if k = 5848 then (-49 / 5000 : ℚ) else if k = 5856 then (-1251 / 500000 : ℚ) else if k = 5860 then (-4309 / 500000 : ℚ) else if k = 5868 then (-621 / 50000 : ℚ) else if k = 5876 then (-5343 / 500000 : ℚ) else if k = 5880 then (-411 / 20000 : ℚ) else if k = 5916 then (-1197 / 50000 : ℚ) else if k = 5940 then (-819 / 25000 : ℚ) else if k = 5952 then (-7353 / 500000 : ℚ) else if k = 6000 then (-527 / 62500 : ℚ) else if k = 6024 then (-183 / 50000 : ℚ) else if k = 6028 then (-9317 / 500000 : ℚ) else if k = 6052 then (-5593 / 500000 : ℚ) else if k = 6056 then (-8211 / 500000 : ℚ) else if k = 6064 then (-1593 / 125000 : ℚ) else if k = 6072 then (-9009 / 500000 : ℚ) else if k = 6084 then (-899 / 62500 : ℚ) else if k = 6088 then (-1943 / 125000 : ℚ) else if k = 6124 then (-2373 / 250000 : ℚ) else if k = 6136 then (-133 / 31250 : ℚ) else if k = 6160 then (-11 / 5000 : ℚ) else if k = 6164 then (-3597 / 250000 : ℚ) else if k = 6172 then (-5777 / 500000 : ℚ) else if k = 6184 then (-243 / 62500 : ℚ) else if k = 6196 then (-7597 / 500000 : ℚ) else if k = 6200 then (-3339 / 125000 : ℚ) else if k = 6204 then (-159 / 62500 : ℚ) else if k = 6240 then (-8137 / 1000000 : ℚ) else if k = 6244 then (-309 / 50000 : ℚ) else if k = 6252 then (-1173 / 250000 : ℚ) else if k = 6256 then (-4029 / 250000 : ℚ) else if k = 6268 then (-3737 / 500000 : ℚ) else if k = 6272 then (-303 / 50000 : ℚ) else if k = 6304 then (-1323 / 62500 : ℚ) else if k = 6308 then (-147 / 50000 : ℚ) else if k = 6328 then (-231 / 15625 : ℚ) else if k = 6336 then (-213 / 15625 : ℚ) else if k = 6340 then (-42 / 15625 : ℚ) else if k = 6352 then (-1387 / 100000 : ℚ) else if k = 6360 then (-3243 / 250000 : ℚ) else if k = 6384 then (-253 / 62500 : ℚ) else if k = 6400 then (-1183 / 250000 : ℚ) else if k = 6436 then (-979 / 50000 : ℚ) else if k = 6448 then (-77 / 62500 : ℚ) else if k = 6472 then (-3741 / 500000 : ℚ) else if k = 6484 then (-43 / 125000 : ℚ) else if k = 6504 then (-17 / 2000 : ℚ) else if k = 6520 then (-231 / 125000 : ℚ) else if k = 6524 then (-249 / 100000 : ℚ) else if k = 6564 then (-243 / 125000 : ℚ) else if k = 6568 then (-1053 / 500000 : ℚ) else if k = 6580 then (-41 / 6250 : ℚ) else if k = 6612 then (-663 / 125000 : ℚ) else if k = 6616 then (-117 / 25000 : ℚ) else if k = 6624 then (-819 / 62500 : ℚ) else if k = 6648 then (-57 / 12500 : ℚ) else if k = 6652 then (-1007 / 125000 : ℚ) else if k = 6660 then (-1539 / 125000 : ℚ) else if k = 6724 then (-117 / 62500 : ℚ) else if k = 6756 then (-923 / 50000 : ℚ) else if k = 6772 then (-231 / 25000 : ℚ) else if k = 6804 then (-527 / 62500 : ℚ) else if k = 6828 then (-5159 / 500000 : ℚ) else if k = 6832 then (-3149 / 500000 : ℚ) else if k = 6884 then (-117 / 50000 : ℚ) else if k = 6888 then (-83 / 15625 : ℚ) else if k = 6892 then (-28 / 3125 : ℚ) else if k = 6920 then (-189 / 20000 : ℚ) else if k = 6956 then (-3111 / 500000 : ℚ) else if k = 6960 then (-4941 / 500000 : ℚ) else if k = 6976 then (-4331 / 500000 : ℚ) else if k = 6988 then (-9 / 500 : ℚ) else if k = 7000 then (-21 / 5000 : ℚ) else if k = 7012 then (-1003 / 500000 : ℚ) else if k = 7032 then (-1827 / 125000 : ℚ) else if k = 7044 then (-29 / 5000 : ℚ) else if k = 7056 then (-57 / 500000 : ℚ) else if k = 7064 then (-1881 / 250000 : ℚ) else if k = 7068 then (-171 / 20000 : ℚ) else if k = 7080 then (-189 / 31250 : ℚ) else if k = 7084 then (-63 / 15625 : ℚ) else if k = 7104 then (-49 / 6250 : ℚ) else if k = 7108 then (-517 / 100000 : ℚ) else if k = 7120 then (-121 / 20000 : ℚ) else if k = 7140 then (-189 / 125000 : ℚ) else if k = 7144 then (-621 / 125000 : ℚ) else if k = 7164 then (-1961 / 250000 : ℚ) else if k = 7172 then (-1749 / 500000 : ℚ) else if k = 7176 then (-583 / 500000 : ℚ) else if k = 7228 then (-867 / 100000 : ℚ) else if k = 7288 then (-49 / 250000 : ℚ) else if k = 7300 then (-2401 / 500000 : ℚ) else if k = 7324 then (-51 / 31250 : ℚ) else if k = 7344 then (-987 / 125000 : ℚ) else if k = 7348 then (-47 / 20000 : ℚ) else if k = 7368 then (-799 / 100000 : ℚ) else if k = 7372 then (-141 / 250000 : ℚ) else if k = 7380 then (-253 / 50000 : ℚ) else if k = 7388 then (-69 / 10000 : ℚ) else if k = 7392 then (-1081 / 250000 : ℚ) else if k = 7420 then (-81 / 10000 : ℚ) else if k = 7432 then (-477 / 100000 : ℚ) else if k = 7444 then (-363 / 62500 : ℚ) else if k = 7460 then (-891 / 125000 : ℚ) else if k = 7464 then (-77 / 62500 : ℚ) else if k = 7500 then (-129 / 250000 : ℚ) else if k = 7540 then (-1491 / 250000 : ℚ) else if k = 7560 then (-123 / 20000 : ℚ) else if k = 7564 then (-41 / 25000 : ℚ) else if k = 7568 then (-8733 / 1000000 : ℚ) else if k = 7576 then (-2419 / 500000 : ℚ) else if k = 7588 then (-533 / 100000 : ℚ) else if k = 7620 then (-3 / 2500 : ℚ) else if k = 7632 then (-273 / 250000 : ℚ) else if k = 7648 then (-429 / 100000 : ℚ) else if k = 7676 then (-1311 / 250000 : ℚ) else if k = 7680 then (-19 / 10000 : ℚ) else if k = 7684 then (-133 / 12500 : ℚ) else if k = 7716 then (-2997 / 500000 : ℚ) else if k = 7740 then (-111 / 20000 : ℚ) else if k = 7752 then (-111 / 500000 : ℚ) else if k = 7756 then (-703 / 500000 : ℚ) else if k = 7764 then (-207 / 62500 : ℚ) else if k = 7792 then (-63 / 125000 : ℚ) else 0
theorem LsC761_0 : ∑ j ∈ Finset.range 250, Lq761 (0 + j) = (4282171937 / 500000 : ℚ) := by
  decide +kernel
theorem LsP761_1 : ∑ k ∈ Finset.range 250, Lq761 k = (4282171937 / 500000 : ℚ) := by
  have h := LsC761_0
  simpa using h
theorem LsC761_1 : ∑ j ∈ Finset.range 250, Lq761 (250 + j) = (-354672417 / 500000 : ℚ) := by
  decide +kernel
theorem LsP761_2 : ∑ k ∈ Finset.range 500, Lq761 k = (24546872 / 3125 : ℚ) := by
  rw [show (500 : ℕ) = 250 + 250 from rfl, Finset.sum_range_add, LsP761_1, LsC761_1]
  norm_num
theorem LsC761_2 : ∑ j ∈ Finset.range 250, Lq761 (500 + j) = (-375019581 / 1000000 : ℚ) := by
  decide +kernel
theorem LsP761_3 : ∑ k ∈ Finset.range 750, Lq761 k = (7479979459 / 1000000 : ℚ) := by
  rw [show (750 : ℕ) = 500 + 250 from rfl, Finset.sum_range_add, LsP761_2, LsC761_2]
  norm_num
theorem LsC761_3 : ∑ j ∈ Finset.range 250, Lq761 (750 + j) = (-145155713 / 1000000 : ℚ) := by
  decide +kernel
theorem LsP761_4 : ∑ k ∈ Finset.range 1000, Lq761 k = (3667411873 / 500000 : ℚ) := by
  rw [show (1000 : ℕ) = 750 + 250 from rfl, Finset.sum_range_add, LsP761_3, LsC761_3]
  norm_num
theorem LsC761_4 : ∑ j ∈ Finset.range 250, Lq761 (1000 + j) = (-8675823 / 125000 : ℚ) := by
  decide +kernel
theorem LsP761_5 : ∑ k ∈ Finset.range 1250, Lq761 k = (3632708581 / 500000 : ℚ) := by
  rw [show (1250 : ℕ) = 1000 + 250 from rfl, Finset.sum_range_add, LsP761_4, LsC761_4]
  norm_num
theorem LsC761_5 : ∑ j ∈ Finset.range 250, Lq761 (1250 + j) = (-22402377 / 1000000 : ℚ) := by
  decide +kernel
theorem LsP761_6 : ∑ k ∈ Finset.range 1500, Lq761 k = (1448602957 / 200000 : ℚ) := by
  rw [show (1500 : ℕ) = 1250 + 250 from rfl, Finset.sum_range_add, LsP761_5, LsC761_5]
  norm_num
theorem LsC761_6 : ∑ j ∈ Finset.range 250, Lq761 (1500 + j) = (-19290567 / 1000000 : ℚ) := by
  decide +kernel
theorem LsP761_7 : ∑ k ∈ Finset.range 1750, Lq761 k = (3611862109 / 500000 : ℚ) := by
  rw [show (1750 : ℕ) = 1500 + 250 from rfl, Finset.sum_range_add, LsP761_6, LsC761_6]
  norm_num
theorem LsC761_7 : ∑ j ∈ Finset.range 250, Lq761 (1750 + j) = (-11769397 / 1000000 : ℚ) := by
  decide +kernel
theorem LsP761_8 : ∑ k ∈ Finset.range 2000, Lq761 k = (7211954821 / 1000000 : ℚ) := by
  rw [show (2000 : ℕ) = 1750 + 250 from rfl, Finset.sum_range_add, LsP761_7, LsC761_7]
  norm_num
theorem LsC761_8 : ∑ j ∈ Finset.range 250, Lq761 (2000 + j) = (-11478741 / 1000000 : ℚ) := by
  decide +kernel
theorem LsP761_9 : ∑ k ∈ Finset.range 2250, Lq761 k = (90005951 / 12500 : ℚ) := by
  rw [show (2250 : ℕ) = 2000 + 250 from rfl, Finset.sum_range_add, LsP761_8, LsC761_8]
  norm_num
theorem LsC761_9 : ∑ j ∈ Finset.range 250, Lq761 (2250 + j) = (-81977 / 15625 : ℚ) := by
  decide +kernel
theorem LsP761_10 : ∑ k ∈ Finset.range 2500, Lq761 k = (449701847 / 62500 : ℚ) := by
  rw [show (2500 : ℕ) = 2250 + 250 from rfl, Finset.sum_range_add, LsP761_9, LsC761_9]
  norm_num
theorem LsC761_10 : ∑ j ∈ Finset.range 250, Lq761 (2500 + j) = (-368939 / 100000 : ℚ) := by
  decide +kernel
theorem LsP761_11 : ∑ k ∈ Finset.range 2750, Lq761 k = (3595770081 / 500000 : ℚ) := by
  rw [show (2750 : ℕ) = 2500 + 250 from rfl, Finset.sum_range_add, LsP761_10, LsC761_10]
  norm_num
theorem LsC761_11 : ∑ j ∈ Finset.range 250, Lq761 (2750 + j) = (-766413 / 500000 : ℚ) := by
  decide +kernel
theorem LsP761_12 : ∑ k ∈ Finset.range 3000, Lq761 k = (898750917 / 125000 : ℚ) := by
  rw [show (3000 : ℕ) = 2750 + 250 from rfl, Finset.sum_range_add, LsP761_11, LsC761_11]
  norm_num
theorem LsC761_12 : ∑ j ∈ Finset.range 250, Lq761 (3000 + j) = (-262773 / 100000 : ℚ) := by
  decide +kernel
theorem LsP761_13 : ∑ k ∈ Finset.range 3250, Lq761 k = (3593689803 / 500000 : ℚ) := by
  rw [show (3250 : ℕ) = 3000 + 250 from rfl, Finset.sum_range_add, LsP761_12, LsC761_12]
  norm_num
theorem LsC761_13 : ∑ j ∈ Finset.range 250, Lq761 (3250 + j) = (-4653 / 2500 : ℚ) := by
  decide +kernel
theorem LsP761_14 : ∑ k ∈ Finset.range 3500, Lq761 k = (3592759203 / 500000 : ℚ) := by
  rw [show (3500 : ℕ) = 3250 + 250 from rfl, Finset.sum_range_add, LsP761_13, LsC761_13]
  norm_num
theorem LsC761_14 : ∑ j ∈ Finset.range 250, Lq761 (3500 + j) = (-62007 / 50000 : ℚ) := by
  decide +kernel
theorem LsP761_15 : ∑ k ∈ Finset.range 3750, Lq761 k = (3592139133 / 500000 : ℚ) := by
  rw [show (3750 : ℕ) = 3500 + 250 from rfl, Finset.sum_range_add, LsP761_14, LsC761_14]
  norm_num
theorem LsC761_15 : ∑ j ∈ Finset.range 250, Lq761 (3750 + j) = (-377387 / 250000 : ℚ) := by
  decide +kernel
theorem LsP761_16 : ∑ k ∈ Finset.range 4000, Lq761 k = (3591384359 / 500000 : ℚ) := by
  rw [show (4000 : ℕ) = 3750 + 250 from rfl, Finset.sum_range_add, LsP761_15, LsC761_15]
  norm_num
theorem LsC761_16 : ∑ j ∈ Finset.range 250, Lq761 (4000 + j) = (-65701 / 100000 : ℚ) := by
  decide +kernel
theorem LsP761_17 : ∑ k ∈ Finset.range 4250, Lq761 k = (1795527927 / 250000 : ℚ) := by
  rw [show (4250 : ℕ) = 4000 + 250 from rfl, Finset.sum_range_add, LsP761_16, LsC761_16]
  norm_num
theorem LsC761_17 : ∑ j ∈ Finset.range 250, Lq761 (4250 + j) = (-899573 / 1000000 : ℚ) := by
  decide +kernel
theorem LsP761_18 : ∑ k ∈ Finset.range 4500, Lq761 k = (1436242427 / 200000 : ℚ) := by
  rw [show (4500 : ℕ) = 4250 + 250 from rfl, Finset.sum_range_add, LsP761_17, LsC761_17]
  norm_num
theorem LsC761_18 : ∑ j ∈ Finset.range 250, Lq761 (4500 + j) = (-68831 / 125000 : ℚ) := by
  decide +kernel
theorem LsP761_19 : ∑ k ∈ Finset.range 4750, Lq761 k = (7180661487 / 1000000 : ℚ) := by
  rw [show (4750 : ℕ) = 4500 + 250 from rfl, Finset.sum_range_add, LsP761_18, LsC761_18]
  norm_num
theorem LsC761_19 : ∑ j ∈ Finset.range 250, Lq761 (4750 + j) = (-32531 / 50000 : ℚ) := by
  decide +kernel
theorem LsP761_20 : ∑ k ∈ Finset.range 5000, Lq761 k = (7180010867 / 1000000 : ℚ) := by
  rw [show (5000 : ℕ) = 4750 + 250 from rfl, Finset.sum_range_add, LsP761_19, LsC761_19]
  norm_num
theorem LsC761_20 : ∑ j ∈ Finset.range 250, Lq761 (5000 + j) = (-107883 / 500000 : ℚ) := by
  decide +kernel
theorem LsP761_21 : ∑ k ∈ Finset.range 5250, Lq761 k = (7179795101 / 1000000 : ℚ) := by
  rw [show (5250 : ℕ) = 5000 + 250 from rfl, Finset.sum_range_add, LsP761_20, LsC761_20]
  norm_num
theorem LsC761_21 : ∑ j ∈ Finset.range 250, Lq761 (5250 + j) = (-27407 / 125000 : ℚ) := by
  decide +kernel
theorem LsP761_22 : ∑ k ∈ Finset.range 5500, Lq761 k = (1435915169 / 200000 : ℚ) := by
  rw [show (5500 : ℕ) = 5250 + 250 from rfl, Finset.sum_range_add, LsP761_21, LsC761_21]
  norm_num
theorem LsC761_22 : ∑ j ∈ Finset.range 250, Lq761 (5500 + j) = (-37541 / 125000 : ℚ) := by
  decide +kernel
theorem LsP761_23 : ∑ k ∈ Finset.range 5750, Lq761 k = (7179275517 / 1000000 : ℚ) := by
  rw [show (5750 : ℕ) = 5500 + 250 from rfl, Finset.sum_range_add, LsP761_22, LsC761_22]
  norm_num
theorem LsC761_23 : ∑ j ∈ Finset.range 250, Lq761 (5750 + j) = (-1141 / 6250 : ℚ) := by
  decide +kernel
theorem LsP761_24 : ∑ k ∈ Finset.range 6000, Lq761 k = (7179092957 / 1000000 : ℚ) := by
  rw [show (6000 : ℕ) = 5750 + 250 from rfl, Finset.sum_range_add, LsP761_23, LsC761_23]
  norm_num
theorem LsC761_24 : ∑ j ∈ Finset.range 250, Lq761 (6000 + j) = (-223569 / 1000000 : ℚ) := by
  decide +kernel
theorem LsP761_25 : ∑ k ∈ Finset.range 6250, Lq761 k = (1794717347 / 250000 : ℚ) := by
  rw [show (6250 : ℕ) = 6000 + 250 from rfl, Finset.sum_range_add, LsP761_24, LsC761_24]
  norm_num
theorem LsC761_25 : ∑ j ∈ Finset.range 250, Lq761 (6250 + j) = (-76907 / 500000 : ℚ) := by
  decide +kernel
theorem LsP761_26 : ∑ k ∈ Finset.range 6500, Lq761 k = (3589357787 / 500000 : ℚ) := by
  rw [show (6500 : ℕ) = 6250 + 250 from rfl, Finset.sum_range_add, LsP761_25, LsC761_25]
  norm_num
theorem LsC761_26 : ∑ j ∈ Finset.range 250, Lq761 (6500 + j) = (-9167 / 125000 : ℚ) := by
  decide +kernel
theorem LsP761_27 : ∑ k ∈ Finset.range 6750, Lq761 k = (3589321119 / 500000 : ℚ) := by
  rw [show (6750 : ℕ) = 6500 + 250 from rfl, Finset.sum_range_add, LsP761_26, LsC761_26]
  norm_num
theorem LsC761_27 : ∑ j ∈ Finset.range 250, Lq761 (6750 + j) = (-15197 / 125000 : ℚ) := by
  decide +kernel
theorem LsP761_28 : ∑ k ∈ Finset.range 7000, Lq761 k = (3589260331 / 500000 : ℚ) := by
  rw [show (7000 : ℕ) = 6750 + 250 from rfl, Finset.sum_range_add, LsP761_27, LsC761_27]
  norm_num
theorem LsC761_28 : ∑ j ∈ Finset.range 250, Lq761 (7000 + j) = (-12451 / 125000 : ℚ) := by
  decide +kernel
theorem LsP761_29 : ∑ k ∈ Finset.range 7250, Lq761 k = (3589210527 / 500000 : ℚ) := by
  rw [show (7250 : ℕ) = 7000 + 250 from rfl, Finset.sum_range_add, LsP761_28, LsC761_28]
  norm_num
theorem LsC761_29 : ∑ j ∈ Finset.range 250, Lq761 (7250 + j) = (-4297 / 62500 : ℚ) := by
  decide +kernel
theorem LsP761_30 : ∑ k ∈ Finset.range 7500, Lq761 k = (3589176151 / 500000 : ℚ) := by
  rw [show (7500 : ℕ) = 7250 + 250 from rfl, Finset.sum_range_add, LsP761_29, LsC761_29]
  norm_num
theorem LsC761_30 : ∑ j ∈ Finset.range 250, Lq761 (7500 + j) = (-69081 / 1000000 : ℚ) := by
  decide +kernel
theorem LsP761_31 : ∑ k ∈ Finset.range 7750, Lq761 k = (7178283221 / 1000000 : ℚ) := by
  rw [show (7750 : ℕ) = 7500 + 250 from rfl, Finset.sum_range_add, LsP761_30, LsC761_30]
  norm_num
theorem LsC761_31 : ∑ j ∈ Finset.range 49, Lq761 (7750 + j) = (-1361 / 250000 : ℚ) := by
  decide +kernel
theorem LsP761_32 : ∑ k ∈ Finset.range 7799, Lq761 k = (7178277777 / 1000000 : ℚ) := by
  rw [show (7799 : ℕ) = 7750 + 49 from rfl, Finset.sum_range_add, LsP761_31, LsC761_31]
  norm_num
theorem Lsum761 : ∑ k ∈ Finset.range 7799, Lq761 k = (7178277777 / 1000000 : ℚ) := LsP761_32
set_option maxHeartbeats 0 in
theorem head761 (c : ℝ) (hc1 : (1459553 / 1000000000 : ℝ) ≤ c) (hc2 : c ≤ (291911 / 200000000 : ℝ)) :
    (3000 : ℝ) ≤ ∑ k ∈ Finset.range 7799, (((EnT41.EnQ 761).LFunction (k + 1) : ℤ) : ℝ) *
      ∫ t in Ioi (1 : ℝ), Real.log t ^ 2 * Real.exp (-(c * (k + 1) * t)) := by
  have hc : 0 < c := by linarith
  set w : ℕ → ℝ := fun k => ∫ t in Ioi (1 : ℝ), Real.log t ^ 2 * Real.exp (-(c * (k + 1) * t)) with hwdef
  set a : ℕ → ℝ := fun k => (((EnT41.EnQ 761).LFunction (k + 1) : ℤ) : ℝ) with hadef
  have hw0 : ∀ k, 0 ≤ w k := fun k =>
    setIntegral_nonneg measurableSet_Ioi fun t _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have ha : ∀ k, a k = (cF761 (k + 1) : ℝ) := fun k => by
    simp only [hadef]; rw [aval761 (k + 1) (Nat.succ_ne_zero k)]
  obtain ⟨v1, v5, v9, v13, v17, v25, v29, v37, v41, v45, v49, v53, v61, v65, v73, v81, v85, v89, v97, v101, v109, v113, v117, v121, v125, v137, v145, v149, v153, v157, v169, v173, v181, v185, v193, v197, v205, v221, v225, v229, v233, v241, v245, v257, v261, v265, v269, v277, v281, v289, v293, v305, v313, v317, v337, v353, v361, v365, v369, v373, v389, v405, v425, v445, v449, v461, v493, v529, v533, v549, v557, v569, v585, v593, v613, v617, v625, v629, v641, v657, v661, v677, v709, v729, v733, v745, v757, v793, v801, v809, v833, v845, v857, v865, v877, v881, v901, v929, v941, v949, v953, v961, v965, v985, v1013, v1021, v1025, v1033, v1053, v1061, v1069, v1117, v1125, v1129, v1157, v1165, v1181, v1189, v1193, v1201, v1205, v1229, v1289, v1305, v1321, v1341, v1345, v1369, v1373, v1381, v1453, v1465, v1481, v1517, v1521, v1525, v1549, v1557, v1613, v1621, v1625, v1649, v1665, v1669, v1693, v1697, v1709, v1717, v1737, v1741, v1745, v1769, v1773, v1825, v1849, v1853, v1861, v1885, v1889, v1901, v1913, v1921, v1937, v1973, v1985, v1993, v1997, v2005, v2009, v2017, v2025, v2045, v2053, v2057, v2069, v2089, v2097, v2105, v2117, v2129, v2137, v2153, v2165, v2169, v2173, v2197, v2205, v2209, v2213, v2225, v2249, v2257, v2273, v2285, v2309, v2329, v2349, v2357, v2385, v2393, v2405, v2421, v2437, v2477, v2509, v2545, v2549, v2557, v2561, v2581, v2593, v2605, v2617, v2637, v2657, v2669, v2677, v2689, v2701, v2705, v2729, v2753, v2777, v2797, v2801, v2837, v2885, v2925, v2969, v2989, v2997, v3005, v3029, v3037, v3077, v3089, v3109, v3121, v3125, v3133, v3141, v3169, v3181, v3185, v3217, v3221, v3233, v3257, v3265, v3293, v3313, v3329, v3365, v3373, v3393, v3433, v3445, v3449, v3461, v3469, v3481, v3485, v3497, v3505, v3533, v3541, v3573, v3577, v3581, v3593, v3609, v3613, v3625, v3681, v3697, v3701, v3725, v3733, v3761, v3789, v3793, v3797, v3809, v3821, v3833, v3845, v3853, v3865, v3869, v3881, v3893, v3897, v3969, v3977, v3985, v3989, v4021, v4105, v4113, v4129, v4133, v4141, v4145, v4157, v4205, v4225, v4241, v4265, v4273, v4293, v4297, v4321, v4325, v4329, v4337, v4361, v4365, v4369, v4373, v4397, v4409, v4421, v4469, v4489, v4493, v4517, v4537, v4545, v4549, v4561, v4581, v4625, v4633, v4637, v4649, v4657, v4673, v4685, v4689, v4709, v4717, v4721, v4729, v4733, v4777, v4789, v4793, v4813, v4817, v4825, v4861, v4869, v4877, v4885, v4889, v4901, v4905, v4909, v4913, v4925, v4957, v4961, v4973, v4985, v4993, v5017, v5041, v5045, v5085, v5161, v5185, v5193, v5213, v5233, v5245, v5309, v5317, v5321, v5329, v5365, v5389, v5409, v5413, v5417, v5445, v5465, v5473, v5485, v5513, v5521, v5545, v5557, v5569, v5573, v5581, v5597, v5617, v5629, v5669, v5689, v5701, v5713, v5729, v5733, v5737, v5741, v5765, v5801, v5821, v5825, v5849, v5857, v5861, v5869, v5877, v5881, v5917, v5941, v5953, v6001, v6025, v6029, v6053, v6057, v6065, v6073, v6085, v6089, v6125, v6137, v6161, v6165, v6173, v6185, v6197, v6201, v6205, v6241, v6245, v6253, v6257, v6269, v6273, v6305, v6309, v6329, v6337, v6341, v6353, v6361, v6385, v6401, v6437, v6449, v6473, v6485, v6505, v6521, v6525, v6565, v6569, v6581, v6613, v6617, v6625, v6649, v6653, v6661, v6725, v6757, v6773, v6805, v6829, v6833, v6885, v6889, v6893, v6921, v6957, v6961, v6977, v6989, v7001, v7013, v7033, v7045, v7057, v7065, v7069, v7081, v7085, v7105, v7109, v7121, v7141, v7145, v7165, v7173, v7177, v7229, v7289, v7301, v7325, v7345, v7349, v7369, v7373, v7381, v7389, v7393, v7421, v7433, v7445, v7461, v7465, v7501, v7541, v7561, v7565, v7569, v7577, v7589, v7621, v7633, v7649, v7677, v7681, v7685, v7717, v7741, v7753, v7757, v7765, v7793⟩ := cv761
  have Wb : ∀ k j : ℕ, w k ≤ (1 / (1 + ((k : ℝ) + 1) * (1459553 / 1000000000 : ℝ) + (((k : ℝ) + 1) * (1459553 / 1000000000 : ℝ)) ^ 2 / 2)) *
      ((((j : ℝ) * (6931471808 / 10 ^ 10) - 1 + 1 / 2 ^ j)) ^ 2 / (((k : ℝ) + 1) * (1459553 / 1000000000 : ℝ)) +
        3 * ((j : ℝ) * (6931471808 / 10 ^ 10) - 1 + 1 / 2 ^ j) / (2 ^ j * (((k : ℝ) + 1) * (1459553 / 1000000000 : ℝ)) ^ 2) +
        4 / ((2 ^ j) ^ 2 * (((k : ℝ) + 1) * (1459553 / 1000000000 : ℝ)) ^ 3)) := by
    intro k j
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    exact w2_U (c * (k + 1)) (((k : ℝ) + 1) * (1459553 / 1000000000 : ℝ)) j (by positivity) (by nlinarith)
  have Lw : ∀ k J : ℕ, ((k : ℝ) + 1) * (291911 / 200000000 : ℝ) * 2 ^ J ≤ 8 →
      (∑ j ∈ Finset.range J, (6931471803 / 10 ^ 10 : ℝ) ^ 2 * (2 * (j : ℝ) + 1) *
        (1 - ((k : ℝ) + 1) * (291911 / 200000000 : ℝ) * 2 ^ (j + 1) / 8) ^ 8) / (((k : ℝ) + 1) * (291911 / 200000000 : ℝ)) ≤ w k := by
    intro k J hJ
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    exact w2_L (c * (k + 1)) (((k : ℝ) + 1) * (291911 / 200000000 : ℝ)) J (by positivity) (by nlinarith) hJ

  have FUw : ∀ k I : ℕ, w k ≤ (∑ j ∈ Finset.range I, (1825 / 10000 : ℝ) ^ 2 * (2 * (j : ℝ) + 1) *
      (1 / (1 + ((k : ℝ) + 1) * (1459553 / 1000000000 : ℝ) * (6 / 5 : ℝ) ^ j / ((32 : ℕ) : ℝ)) ^ (32 : ℕ))) / (((k : ℝ) + 1) * (1459553 / 1000000000 : ℝ)) +
        (1 / (1 + ((k : ℝ) + 1) * (1459553 / 1000000000 : ℝ) * (6 / 5 : ℝ) ^ I / 2 / ((32 : ℕ) : ℝ)) ^ (32 : ℕ)) *
          (32 / (((k : ℝ) + 1) * (1459553 / 1000000000 : ℝ)) ^ 3) := by
    intro k I
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    exact FW.w2_FUn (c * (k + 1)) (((k : ℝ) + 1) * (1459553 / 1000000000 : ℝ)) (1825 / 10000) (6 / 5) I 32 (by positivity)
      (by nlinarith) (by norm_num) FW.log65_hi (by norm_num)
  have FLw : ∀ k J : ℕ, ((k : ℝ) + 1) * (291911 / 200000000 : ℝ) * (6 / 5 : ℝ) ^ J ≤ 8 →
      (∑ j ∈ Finset.range J, (1822 / 10000 : ℝ) ^ 2 * (2 * (j : ℝ) + 1) *
        (1 - ((k : ℝ) + 1) * (291911 / 200000000 : ℝ) * (6 / 5 : ℝ) ^ (j + 1) / 8) ^ 8) / (((k : ℝ) + 1) * (291911 / 200000000 : ℝ)) ≤ w k := by
    intro k J hJ
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    exact FW.w2_FL (c * (k + 1)) (((k : ℝ) + 1) * (291911 / 200000000 : ℝ)) (1822 / 10000) (6 / 5) J (by positivity)
      (by nlinarith) (by norm_num) (by norm_num) FW.log65_lo hJ
  have W0 : (24062 : ℝ) ≤ w 0 :=
    le_trans (by norm_num [Finset.sum_range_succ]) (FLw 0 47 (by norm_num))
  have W4 : w 4 ≤ (1473685589 / 500000 : ℝ) := le_trans (FUw 4 54) (by norm_num [Finset.sum_range_succ])
  have W8 : w 8 ≤ (1263961317 / 1000000 : ℝ) := le_trans (FUw 8 51) (by norm_num [Finset.sum_range_succ])
  have W12 : w 12 ≤ (91455107 / 125000 : ℝ) := le_trans (FUw 12 49) (by norm_num [Finset.sum_range_succ])
  have W24 : w 24 ≤ (6645773 / 25000 : ℝ) := le_trans (FUw 24 45) (by norm_num [Finset.sum_range_succ])
  have W28 : w 28 ≤ (209476931 / 1000000 : ℝ) := le_trans (FUw 28 44) (by norm_num [Finset.sum_range_succ])
  have W36 : w 36 ≤ (140558337 / 1000000 : ℝ) := le_trans (FUw 36 43) (by norm_num [Finset.sum_range_succ])
  have W48 : w 48 ≤ (17505749 / 200000 : ℝ) := le_trans (FUw 48 41) (by norm_num [Finset.sum_range_succ])
  have W52 : w 52 ≤ (38230339 / 500000 : ℝ) := le_trans (FUw 52 41) (by norm_num [Finset.sum_range_succ])
  have W84 : w 84 ≤ (32865361 / 1000000 : ℝ) := le_trans (FUw 84 38) (by norm_num [Finset.sum_range_succ])
  have W96 : w 96 ≤ (5136289 / 200000 : ℝ) := le_trans (FUw 96 37) (by norm_num [Finset.sum_range_succ])
  have W100 : w 100 ≤ (4757963 / 200000 : ℝ) := le_trans (FUw 100 37) (by norm_num [Finset.sum_range_succ])
  have W108 : w 108 ≤ (2056401 / 100000 : ℝ) := le_trans (FUw 108 37) (by norm_num [Finset.sum_range_succ])
  have W112 : w 112 ≤ (19182523 / 1000000 : ℝ) := le_trans (FUw 112 37) (by norm_num [Finset.sum_range_succ])
  have W120 : w 120 ≤ (335813 / 20000 : ℝ) := le_trans (FUw 120 36) (by norm_num [Finset.sum_range_succ])
  have W136 : w 136 ≤ (13129661 / 1000000 : ℝ) := le_trans (FUw 136 36) (by norm_num [Finset.sum_range_succ])
  have W152 : w 152 ≤ (1312461 / 125000 : ℝ) := le_trans (FUw 152 35) (by norm_num [Finset.sum_range_succ])
  have W156 : w 156 ≤ (49793 / 5000 : ℝ) := le_trans (FUw 156 35) (by norm_num [Finset.sum_range_succ])
  have W180 : w 180 ≤ (3701549 / 500000 : ℝ) := le_trans (FUw 180 34) (by norm_num [Finset.sum_range_succ])
  have W204 : w 204 ≤ (5669483 / 1000000 : ℝ) := le_trans (FUw 204 33) (by norm_num [Finset.sum_range_succ])
  have W220 : w 220 ≤ (4809313 / 1000000 : ℝ) := le_trans (FUw 220 33) (by norm_num [Finset.sum_range_succ])
  have W228 : w 228 ≤ (888957 / 200000 : ℝ) := le_trans (FUw 228 33) (by norm_num [Finset.sum_range_succ])
  have W256 : w 256 ≤ (3426513 / 1000000 : ℝ) := le_trans (FUw 256 32) (by norm_num [Finset.sum_range_succ])
  have W276 : w 276 ≤ (1441237 / 500000 : ℝ) := le_trans (FUw 276 32) (by norm_num [Finset.sum_range_succ])
  have W280 : w 280 ≤ (2787681 / 1000000 : ℝ) := le_trans (FUw 280 32) (by norm_num [Finset.sum_range_succ])
  have W288 : w 288 ≤ (2610109 / 1000000 : ℝ) := le_trans (FUw 288 31) (by norm_num [Finset.sum_range_succ])
  have W304 : w 304 ≤ (1991743 / 500000 : ℝ) := le_trans (Wb 304 2) (by norm_num)
  have W312 : w 312 ≤ (3711867 / 1000000 : ℝ) := le_trans (Wb 312 2) (by norm_num)
  have W316 : w 316 ≤ (179281 / 50000 : ℝ) := le_trans (Wb 316 2) (by norm_num)
  have W336 : w 336 ≤ (607187 / 200000 : ℝ) := le_trans (Wb 336 2) (by norm_num)
  have W352 : w 352 ≤ (669239 / 250000 : ℝ) := le_trans (Wb 352 2) (by norm_num)
  have W360 : w 360 ≤ (2519303 / 1000000 : ℝ) := le_trans (Wb 360 2) (by norm_num)
  have W364 : w 364 ≤ (1222639 / 500000 : ℝ) := le_trans (Wb 364 2) (by norm_num)
  have W368 : w 368 ≤ (1187117 / 500000 : ℝ) := le_trans (Wb 368 2) (by norm_num)
  have W372 : w 372 ≤ (2306019 / 1000000 : ℝ) := le_trans (Wb 372 2) (by norm_num)
  have W388 : w 388 ≤ (1029367 / 500000 : ℝ) := le_trans (Wb 388 2) (by norm_num)
  have W404 : w 404 ≤ (1846741 / 1000000 : ℝ) := le_trans (Wb 404 2) (by norm_num)
  have W424 : w 424 ≤ (811033 / 500000 : ℝ) := le_trans (Wb 424 2) (by norm_num)
  have W444 : w 444 ≤ (358391 / 250000 : ℝ) := le_trans (Wb 444 2) (by norm_num)
  have W448 : w 448 ≤ (279909 / 200000 : ℝ) := le_trans (Wb 448 2) (by norm_num)
  have W460 : w 460 ≤ (325989 / 250000 : ℝ) := le_trans (Wb 460 2) (by norm_num)
  have W492 : w 492 ≤ (544717 / 500000 : ℝ) := le_trans (Wb 492 2) (by norm_num)
  have W528 : w 528 ≤ (902353 / 1000000 : ℝ) := le_trans (Wb 528 2) (by norm_num)
  have W532 : w 532 ≤ (44219 / 50000 : ℝ) := le_trans (Wb 532 2) (by norm_num)
  have W548 : w 548 ≤ (817233 / 1000000 : ℝ) := le_trans (Wb 548 2) (by norm_num)
  have W556 : w 556 ≤ (157257 / 200000 : ℝ) := le_trans (Wb 556 2) (by norm_num)
  have W568 : w 568 ≤ (371411 / 500000 : ℝ) := le_trans (Wb 568 2) (by norm_num)
  have W584 : w 584 ≤ (43117 / 62500 : ℝ) := le_trans (Wb 584 2) (by norm_num)
  have W592 : w 592 ≤ (665339 / 1000000 : ℝ) := le_trans (Wb 592 2) (by norm_num)
  have W612 : w 612 ≤ (304523 / 500000 : ℝ) := le_trans (Wb 612 2) (by norm_num)
  have W616 : w 616 ≤ (598581 / 1000000 : ℝ) := le_trans (Wb 616 2) (by norm_num)
  have W624 : w 624 ≤ (115677 / 200000 : ℝ) := le_trans (Wb 624 2) (by norm_num)
  have W628 : w 628 ≤ (568637 / 1000000 : ℝ) := le_trans (Wb 628 2) (by norm_num)
  have W640 : w 640 ≤ (6759 / 12500 : ℝ) := le_trans (Wb 640 2) (by norm_num)
  have W656 : w 656 ≤ (31647 / 62500 : ℝ) := le_trans (Wb 656 2) (by norm_num)
  have W660 : w 660 ≤ (62279 / 125000 : ℝ) := le_trans (Wb 660 2) (by norm_num)
  have W676 : w 676 ≤ (93497 / 200000 : ℝ) := le_trans (Wb 676 2) (by norm_num)
  have W708 : w 708 ≤ (20669 / 50000 : ℝ) := le_trans (Wb 708 2) (by norm_num)
  have W728 : w 728 ≤ (383859 / 1000000 : ℝ) := le_trans (Wb 728 2) (by norm_num)
  have W732 : w 732 ≤ (5911 / 15625 : ℝ) := le_trans (Wb 732 2) (by norm_num)
  have W744 : w 744 ≤ (22643 / 62500 : ℝ) := le_trans (Wb 744 2) (by norm_num)
  have W756 : w 756 ≤ (347189 / 1000000 : ℝ) := le_trans (Wb 756 2) (by norm_num)
  have W792 : w 792 ≤ (61351 / 200000 : ℝ) := le_trans (Wb 792 2) (by norm_num)
  have W800 : w 800 ≤ (59731 / 200000 : ℝ) := le_trans (Wb 800 2) (by norm_num)
  have W808 : w 808 ≤ (145423 / 500000 : ℝ) := le_trans (Wb 808 2) (by norm_num)
  have W832 : w 832 ≤ (265019 / 1000000 : ℝ) := le_trans (Wb 832 1) (by norm_num)
  have W844 : w 844 ≤ (62943 / 250000 : ℝ) := le_trans (Wb 844 1) (by norm_num)
  have W856 : w 856 ≤ (239347 / 1000000 : ℝ) := le_trans (Wb 856 1) (by norm_num)
  have W864 : w 864 ≤ (23149 / 100000 : ℝ) := le_trans (Wb 864 1) (by norm_num)
  have W876 : w 876 ≤ (220303 / 1000000 : ℝ) := le_trans (Wb 876 1) (by norm_num)
  have W880 : w 880 ≤ (8669 / 40000 : ℝ) := le_trans (Wb 880 1) (by norm_num)
  have W900 : w 900 ≤ (199893 / 1000000 : ℝ) := le_trans (Wb 900 1) (by norm_num)
  have W928 : w 928 ≤ (178993 / 1000000 : ℝ) := le_trans (Wb 928 1) (by norm_num)
  have W940 : w 940 ≤ (170879 / 1000000 : ℝ) := le_trans (Wb 940 1) (by norm_num)
  have W948 : w 948 ≤ (82863 / 500000 : ℝ) := le_trans (Wb 948 1) (by norm_num)
  have W952 : w 952 ≤ (163223 / 1000000 : ℝ) := le_trans (Wb 952 1) (by norm_num)
  have W960 : w 960 ≤ (158357 / 1000000 : ℝ) := le_trans (Wb 960 1) (by norm_num)
  have W964 : w 964 ≤ (19499 / 125000 : ℝ) := le_trans (Wb 964 1) (by norm_num)
  have W984 : w 984 ≤ (144813 / 1000000 : ℝ) := le_trans (Wb 984 1) (by norm_num)
  have W1012 : w 1012 ≤ (327 / 2500 : ℝ) := le_trans (Wb 1012 1) (by norm_num)
  have W1020 : w 1020 ≤ (127113 / 1000000 : ℝ) := le_trans (Wb 1020 1) (by norm_num)
  have W1024 : w 1024 ≤ (62659 / 500000 : ℝ) := le_trans (Wb 1024 1) (by norm_num)
  have W1032 : w 1032 ≤ (121823 / 1000000 : ℝ) := le_trans (Wb 1032 1) (by norm_num)
  have W1052 : w 1052 ≤ (113607 / 1000000 : ℝ) := le_trans (Wb 1052 1) (by norm_num)
  have W1060 : w 1060 ≤ (110517 / 1000000 : ℝ) := le_trans (Wb 1060 1) (by norm_num)
  have W1068 : w 1068 ≤ (107531 / 1000000 : ℝ) := le_trans (Wb 1068 1) (by norm_num)
  have W1116 : w 1116 ≤ (22899 / 250000 : ℝ) := le_trans (Wb 1116 1) (by norm_num)
  have W1124 : w 1124 ≤ (89237 / 1000000 : ℝ) := le_trans (Wb 1124 1) (by norm_num)
  have W1128 : w 1128 ≤ (44043 / 500000 : ℝ) := le_trans (Wb 1128 1) (by norm_num)
  have W1156 : w 1156 ≤ (80529 / 1000000 : ℝ) := le_trans (Wb 1156 1) (by norm_num)
  have W1164 : w 1164 ≤ (78521 / 1000000 : ℝ) := le_trans (Wb 1164 1) (by norm_num)
  have W1180 : w 1180 ≤ (74691 / 1000000 : ℝ) := le_trans (Wb 1180 1) (by norm_num)
  have W1188 : w 1188 ≤ (2277 / 31250 : ℝ) := le_trans (Wb 1188 1) (by norm_num)
  have W1192 : w 1192 ≤ (17993 / 250000 : ℝ) := le_trans (Wb 1192 1) (by norm_num)
  have W1200 : w 1200 ≤ (17557 / 250000 : ℝ) := le_trans (Wb 1200 1) (by norm_num)
  have W1204 : w 1204 ≤ (1084 / 15625 : ℝ) := le_trans (Wb 1204 1) (by norm_num)
  have W1228 : w 1228 ≤ (4033 / 62500 : ℝ) := le_trans (Wb 1228 1) (by norm_num)
  have W1288 : w 1288 ≤ (54149 / 1000000 : ℝ) := le_trans (Wb 1288 1) (by norm_num)
  have W1304 : w 1304 ≤ (51743 / 1000000 : ℝ) := le_trans (Wb 1304 1) (by norm_num)
  have W1320 : w 1320 ≤ (4947 / 100000 : ℝ) := le_trans (Wb 1320 1) (by norm_num)
  have W1340 : w 1340 ≤ (11701 / 250000 : ℝ) := le_trans (Wb 1340 1) (by norm_num)
  have W1344 : w 1344 ≤ (11573 / 250000 : ℝ) := le_trans (Wb 1344 1) (by norm_num)
  have W1368 : w 1368 ≤ (43367 / 1000000 : ℝ) := le_trans (Wb 1368 1) (by norm_num)
  have W1372 : w 1372 ≤ (21451 / 500000 : ℝ) := le_trans (Wb 1372 1) (by norm_num)
  have W1380 : w 1380 ≤ (5249 / 125000 : ℝ) := le_trans (Wb 1380 1) (by norm_num)
  have W1452 : w 1452 ≤ (87 / 2500 : ℝ) := le_trans (Wb 1452 1) (by norm_num)
  have W1464 : w 1464 ≤ (33757 / 1000000 : ℝ) := le_trans (Wb 1464 1) (by norm_num)
  have W1480 : w 1480 ≤ (16213 / 500000 : ℝ) := le_trans (Wb 1480 1) (by norm_num)
  have W1516 : w 1516 ≤ (29667 / 1000000 : ℝ) := le_trans (Wb 1516 1) (by norm_num)
  have W1520 : w 1520 ≤ (29379 / 1000000 : ℝ) := le_trans (Wb 1520 1) (by norm_num)
  have W1524 : w 1524 ≤ (5819 / 200000 : ℝ) := le_trans (Wb 1524 1) (by norm_num)
  have W1548 : w 1548 ≤ (27459 / 1000000 : ℝ) := le_trans (Wb 1548 1) (by norm_num)
  have W1556 : w 1556 ≤ (1347 / 50000 : ℝ) := le_trans (Wb 1556 1) (by norm_num)
  have W1612 : w 1612 ≤ (1477 / 62500 : ℝ) := le_trans (Wb 1612 1) (by norm_num)
  have W1620 : w 1620 ≤ (11601 / 500000 : ℝ) := le_trans (Wb 1620 1) (by norm_num)
  have W1624 : w 1624 ≤ (22991 / 1000000 : ℝ) := le_trans (Wb 1624 1) (by norm_num)
  have W1648 : w 1648 ≤ (10887 / 500000 : ℝ) := le_trans (Wb 1648 1) (by norm_num)
  have W1664 : w 1664 ≤ (1313 / 62500 : ℝ) := le_trans (Wb 1664 1) (by norm_num)
  have W1668 : w 1668 ≤ (20821 / 1000000 : ℝ) := le_trans (Wb 1668 1) (by norm_num)
  have W1692 : w 1692 ≤ (19747 / 1000000 : ℝ) := le_trans (Wb 1692 1) (by norm_num)
  have W1696 : w 1696 ≤ (9787 / 500000 : ℝ) := le_trans (Wb 1696 1) (by norm_num)
  have W1708 : w 1708 ≤ (19069 / 1000000 : ℝ) := le_trans (Wb 1708 1) (by norm_num)
  have W1716 : w 1716 ≤ (18741 / 1000000 : ℝ) := le_trans (Wb 1716 1) (by norm_num)
  have W1736 : w 1736 ≤ (17953 / 1000000 : ℝ) := le_trans (Wb 1736 1) (by norm_num)
  have W1740 : w 1740 ≤ (89 / 5000 : ℝ) := le_trans (Wb 1740 1) (by norm_num)
  have W1744 : w 1744 ≤ (17649 / 1000000 : ℝ) := le_trans (Wb 1744 1) (by norm_num)
  have W1768 : w 1768 ≤ (2097 / 125000 : ℝ) := le_trans (Wb 1768 1) (by norm_num)
  have W1772 : w 1772 ≤ (4159 / 250000 : ℝ) := le_trans (Wb 1772 1) (by norm_num)
  have W1824 : w 1824 ≤ (7471 / 500000 : ℝ) := le_trans (Wb 1824 1) (by norm_num)
  have W1848 : w 1848 ≤ (2847 / 200000 : ℝ) := le_trans (Wb 1848 1) (by norm_num)
  have W1852 : w 1852 ≤ (14121 / 1000000 : ℝ) := le_trans (Wb 1852 1) (by norm_num)
  have W1860 : w 1860 ≤ (13897 / 1000000 : ℝ) := le_trans (Wb 1860 1) (by norm_num)
  have W1884 : w 1884 ≤ (13251 / 1000000 : ℝ) := le_trans (Wb 1884 1) (by norm_num)
  have W1888 : w 1888 ≤ (13147 / 1000000 : ℝ) := le_trans (Wb 1888 1) (by norm_num)
  have W1900 : w 1900 ≤ (12841 / 1000000 : ℝ) := le_trans (Wb 1900 1) (by norm_num)
  have W1912 : w 1912 ≤ (196 / 15625 : ℝ) := le_trans (Wb 1912 1) (by norm_num)
  have W1920 : w 1920 ≤ (193 / 15625 : ℝ) := le_trans (Wb 1920 1) (by norm_num)
  have W1936 : w 1936 ≤ (11977 / 1000000 : ℝ) := le_trans (Wb 1936 1) (by norm_num)
  have W1972 : w 1972 ≤ (2237 / 200000 : ℝ) := le_trans (Wb 1972 1) (by norm_num)
  have W1984 : w 1984 ≤ (1367 / 125000 : ℝ) := le_trans (Wb 1984 1) (by norm_num)
  have W1992 : w 1992 ≤ (5387 / 500000 : ℝ) := le_trans (Wb 1992 1) (by norm_num)
  have W1996 : w 1996 ≤ (5347 / 500000 : ℝ) := le_trans (Wb 1996 1) (by norm_num)
  have W2004 : w 2004 ≤ (1317 / 125000 : ℝ) := le_trans (Wb 2004 1) (by norm_num)
  have W2008 : w 2008 ≤ (10459 / 1000000 : ℝ) := le_trans (Wb 2008 1) (by norm_num)
  have W2016 : w 2016 ≤ (2061 / 200000 : ℝ) := le_trans (Wb 2016 1) (by norm_num)
  have W2024 : w 2024 ≤ (2031 / 200000 : ℝ) := le_trans (Wb 2024 1) (by norm_num)
  have W2044 : w 2044 ≤ (9791 / 1000000 : ℝ) := le_trans (Wb 2044 1) (by norm_num)
  have W2052 : w 2052 ≤ (193 / 20000 : ℝ) := le_trans (Wb 2052 1) (by norm_num)
  have W2056 : w 2056 ≤ (9581 / 1000000 : ℝ) := le_trans (Wb 2056 1) (by norm_num)
  have W2068 : w 2068 ≤ (293 / 31250 : ℝ) := le_trans (Wb 2068 1) (by norm_num)
  have W2088 : w 2088 ≤ (9047 / 1000000 : ℝ) := le_trans (Wb 2088 1) (by norm_num)
  have W2096 : w 2096 ≤ (223 / 25000 : ℝ) := le_trans (Wb 2096 1) (by norm_num)
  have W2104 : w 2104 ≤ (4397 / 500000 : ℝ) := le_trans (Wb 2104 1) (by norm_num)
  have W2116 : w 2116 ≤ (8611 / 1000000 : ℝ) := le_trans (Wb 2116 1) (by norm_num)
  have W2128 : w 2128 ≤ (527 / 62500 : ℝ) := le_trans (Wb 2128 1) (by norm_num)
  have W2136 : w 2136 ≤ (1663 / 200000 : ℝ) := le_trans (Wb 2136 1) (by norm_num)
  have W2152 : w 2152 ≤ (1011 / 125000 : ℝ) := le_trans (Wb 2152 1) (by norm_num)
  have W2164 : w 2164 ≤ (7923 / 1000000 : ℝ) := le_trans (Wb 2164 1) (by norm_num)
  have W2168 : w 2168 ≤ (7869 / 1000000 : ℝ) := le_trans (Wb 2168 1) (by norm_num)
  have W2172 : w 2172 ≤ (977 / 125000 : ℝ) := le_trans (Wb 2172 1) (by norm_num)
  have W2196 : w 2196 ≤ (469 / 62500 : ℝ) := le_trans (Wb 2196 1) (by norm_num)
  have W2204 : w 2204 ≤ (7403 / 1000000 : ℝ) := le_trans (Wb 2204 1) (by norm_num)
  have W2208 : w 2208 ≤ (3677 / 500000 : ℝ) := le_trans (Wb 2208 1) (by norm_num)
  have W2212 : w 2212 ≤ (913 / 125000 : ℝ) := le_trans (Wb 2212 1) (by norm_num)
  have W2224 : w 2224 ≤ (7159 / 1000000 : ℝ) := le_trans (Wb 2224 1) (by norm_num)
  have W2248 : w 2248 ≤ (43 / 6250 : ℝ) := le_trans (Wb 2248 1) (by norm_num)
  have W2256 : w 2256 ≤ (679 / 100000 : ℝ) := le_trans (Wb 2256 1) (by norm_num)
  have W2272 : w 2272 ≤ (1323 / 200000 : ℝ) := le_trans (Wb 2272 1) (by norm_num)
  have W2284 : w 2284 ≤ (6487 / 1000000 : ℝ) := le_trans (Wb 2284 1) (by norm_num)
  have W2308 : w 2308 ≤ (39 / 6250 : ℝ) := le_trans (Wb 2308 1) (by norm_num)
  have W2328 : w 2328 ≤ (1511 / 250000 : ℝ) := le_trans (Wb 2328 1) (by norm_num)
  have W2348 : w 2348 ≤ (183 / 31250 : ℝ) := le_trans (Wb 2348 1) (by norm_num)
  have W2356 : w 2356 ≤ (2891 / 500000 : ℝ) := le_trans (Wb 2356 1) (by norm_num)
  have W2384 : w 2384 ≤ (1107 / 200000 : ℝ) := le_trans (Wb 2384 1) (by norm_num)
  have W2392 : w 2392 ≤ (5467 / 1000000 : ℝ) := le_trans (Wb 2392 1) (by norm_num)
  have W2404 : w 2404 ≤ (5367 / 1000000 : ℝ) := le_trans (Wb 2404 1) (by norm_num)
  have W2420 : w 2420 ≤ (1309 / 250000 : ℝ) := le_trans (Wb 2420 1) (by norm_num)
  have W2436 : w 2436 ≤ (511 / 100000 : ℝ) := le_trans (Wb 2436 1) (by norm_num)
  have W2476 : w 2476 ≤ (1203 / 250000 : ℝ) := le_trans (Wb 2476 1) (by norm_num)
  have W2508 : w 2508 ≤ (4589 / 1000000 : ℝ) := le_trans (Wb 2508 1) (by norm_num)
  have W2544 : w 2544 ≤ (4353 / 1000000 : ℝ) := le_trans (Wb 2544 1) (by norm_num)
  have W2548 : w 2548 ≤ (541 / 125000 : ℝ) := le_trans (Wb 2548 1) (by norm_num)
  have W2556 : w 2556 ≤ (2139 / 500000 : ℝ) := le_trans (Wb 2556 1) (by norm_num)
  have W2560 : w 2560 ≤ (2127 / 500000 : ℝ) := le_trans (Wb 2560 1) (by norm_num)
  have W2580 : w 2580 ≤ (4133 / 1000000 : ℝ) := le_trans (Wb 2580 1) (by norm_num)
  have W2592 : w 2592 ≤ (4063 / 1000000 : ℝ) := le_trans (Wb 2592 1) (by norm_num)
  have W2604 : w 2604 ≤ (1997 / 500000 : ℝ) := le_trans (Wb 2604 1) (by norm_num)
  have W2616 : w 2616 ≤ (3927 / 1000000 : ℝ) := le_trans (Wb 2616 1) (by norm_num)
  have W2636 : w 2636 ≤ (1909 / 500000 : ℝ) := le_trans (Wb 2636 1) (by norm_num)
  have W2656 : w 2656 ≤ (3713 / 1000000 : ℝ) := le_trans (Wb 2656 1) (by norm_num)
  have W2668 : w 2668 ≤ (913 / 250000 : ℝ) := le_trans (Wb 2668 1) (by norm_num)
  have W2676 : w 2676 ≤ (903 / 250000 : ℝ) := le_trans (Wb 2676 1) (by norm_num)
  have W2688 : w 2688 ≤ (3553 / 1000000 : ℝ) := le_trans (Wb 2688 1) (by norm_num)
  have W2700 : w 2700 ≤ (699 / 200000 : ℝ) := le_trans (Wb 2700 1) (by norm_num)
  have W2704 : w 2704 ≤ (869 / 250000 : ℝ) := le_trans (Wb 2704 1) (by norm_num)
  have W2728 : w 2728 ≤ (673 / 200000 : ℝ) := le_trans (Wb 2728 1) (by norm_num)
  have W2752 : w 2752 ≤ (1629 / 500000 : ℝ) := le_trans (Wb 2752 1) (by norm_num)
  have W2776 : w 2776 ≤ (631 / 200000 : ℝ) := le_trans (Wb 2776 1) (by norm_num)
  have W2796 : w 2796 ≤ (3073 / 1000000 : ℝ) := le_trans (Wb 2796 1) (by norm_num)
  have W2800 : w 2800 ≤ (3057 / 1000000 : ℝ) := le_trans (Wb 2800 1) (by norm_num)
  have W2836 : w 2836 ≤ (2917 / 1000000 : ℝ) := le_trans (Wb 2836 1) (by norm_num)
  have W2884 : w 2884 ≤ (1371 / 500000 : ℝ) := le_trans (Wb 2884 1) (by norm_num)
  have W2924 : w 2924 ≤ (2607 / 1000000 : ℝ) := le_trans (Wb 2924 1) (by norm_num)
  have W2968 : w 2968 ≤ (617 / 250000 : ℝ) := le_trans (Wb 2968 1) (by norm_num)
  have W2988 : w 2988 ≤ (301 / 125000 : ℝ) := le_trans (Wb 2988 1) (by norm_num)
  have W2996 : w 2996 ≤ (149 / 62500 : ℝ) := le_trans (Wb 2996 1) (by norm_num)
  have W3004 : w 3004 ≤ (2361 / 1000000 : ℝ) := le_trans (Wb 3004 1) (by norm_num)
  have W3028 : w 3028 ≤ (2293 / 1000000 : ℝ) := le_trans (Wb 3028 1) (by norm_num)
  have W3036 : w 3036 ≤ (2271 / 1000000 : ℝ) := le_trans (Wb 3036 1) (by norm_num)
  have W3076 : w 3076 ≤ (433 / 200000 : ℝ) := le_trans (Wb 3076 1) (by norm_num)
  have W3088 : w 3088 ≤ (1067 / 500000 : ℝ) := le_trans (Wb 3088 1) (by norm_num)
  have W3108 : w 3108 ≤ (521 / 250000 : ℝ) := le_trans (Wb 3108 1) (by norm_num)
  have W3120 : w 3120 ≤ (411 / 200000 : ℝ) := le_trans (Wb 3120 1) (by norm_num)
  have W3124 : w 3124 ≤ (1023 / 500000 : ℝ) := le_trans (Wb 3124 1) (by norm_num)
  have W3132 : w 3132 ≤ (1013 / 500000 : ℝ) := le_trans (Wb 3132 1) (by norm_num)
  have W3140 : w 3140 ≤ (251 / 125000 : ℝ) := le_trans (Wb 3140 1) (by norm_num)
  have W3168 : w 3168 ≤ (1943 / 1000000 : ℝ) := le_trans (Wb 3168 1) (by norm_num)
  have W3180 : w 3180 ≤ (1917 / 1000000 : ℝ) := le_trans (Wb 3180 1) (by norm_num)
  have W3184 : w 3184 ≤ (477 / 250000 : ℝ) := le_trans (Wb 3184 1) (by norm_num)
  have W3216 : w 3216 ≤ (23 / 12500 : ℝ) := le_trans (Wb 3216 1) (by norm_num)
  have W3220 : w 3220 ≤ (1831 / 1000000 : ℝ) := le_trans (Wb 3220 1) (by norm_num)
  have W3232 : w 3232 ≤ (1807 / 1000000 : ℝ) := le_trans (Wb 3232 1) (by norm_num)
  have W3256 : w 3256 ≤ (879 / 500000 : ℝ) := le_trans (Wb 3256 1) (by norm_num)
  have W3264 : w 3264 ≤ (1743 / 1000000 : ℝ) := le_trans (Wb 3264 1) (by norm_num)
  have W3292 : w 3292 ≤ (1689 / 1000000 : ℝ) := le_trans (Wb 3292 1) (by norm_num)
  have W3312 : w 3312 ≤ (413 / 250000 : ℝ) := le_trans (Wb 3312 1) (by norm_num)
  have W3328 : w 3328 ≤ (203 / 125000 : ℝ) := le_trans (Wb 3328 1) (by norm_num)
  have W3364 : w 3364 ≤ (1561 / 1000000 : ℝ) := le_trans (Wb 3364 1) (by norm_num)
  have W3372 : w 3372 ≤ (387 / 250000 : ℝ) := le_trans (Wb 3372 1) (by norm_num)
  have W3392 : w 3392 ≤ (303 / 200000 : ℝ) := le_trans (Wb 3392 1) (by norm_num)
  have W3432 : w 3432 ≤ (1451 / 1000000 : ℝ) := le_trans (Wb 3432 1) (by norm_num)
  have W3444 : w 3444 ≤ (1433 / 1000000 : ℝ) := le_trans (Wb 3444 1) (by norm_num)
  have W3448 : w 3448 ≤ (1427 / 1000000 : ℝ) := le_trans (Wb 3448 1) (by norm_num)
  have W3460 : w 3460 ≤ (1409 / 1000000 : ℝ) := le_trans (Wb 3460 1) (by norm_num)
  have W3468 : w 3468 ≤ (1397 / 1000000 : ℝ) := le_trans (Wb 3468 1) (by norm_num)
  have W3480 : w 3480 ≤ (69 / 50000 : ℝ) := le_trans (Wb 3480 1) (by norm_num)
  have W3484 : w 3484 ≤ (687 / 500000 : ℝ) := le_trans (Wb 3484 1) (by norm_num)
  have W3496 : w 3496 ≤ (1357 / 1000000 : ℝ) := le_trans (Wb 3496 1) (by norm_num)
  have W3504 : w 3504 ≤ (673 / 500000 : ℝ) := le_trans (Wb 3504 1) (by norm_num)
  have W3532 : w 3532 ≤ (1307 / 1000000 : ℝ) := le_trans (Wb 3532 1) (by norm_num)
  have W3540 : w 3540 ≤ (1297 / 1000000 : ℝ) := le_trans (Wb 3540 1) (by norm_num)
  have W3572 : w 3572 ≤ (251 / 200000 : ℝ) := le_trans (Wb 3572 1) (by norm_num)
  have W3576 : w 3576 ≤ (1 / 800 : ℝ) := le_trans (Wb 3576 1) (by norm_num)
  have W3580 : w 3580 ≤ (249 / 200000 : ℝ) := le_trans (Wb 3580 1) (by norm_num)
  have W3592 : w 3592 ≤ (123 / 100000 : ℝ) := le_trans (Wb 3592 1) (by norm_num)
  have W3608 : w 3608 ≤ (121 / 100000 : ℝ) := le_trans (Wb 3608 1) (by norm_num)
  have W3612 : w 3612 ≤ (241 / 200000 : ℝ) := le_trans (Wb 3612 1) (by norm_num)
  have W3624 : w 3624 ≤ (1191 / 1000000 : ℝ) := le_trans (Wb 3624 1) (by norm_num)
  have W3680 : w 3680 ≤ (1127 / 1000000 : ℝ) := le_trans (Wb 3680 1) (by norm_num)
  have W3696 : w 3696 ≤ (1109 / 1000000 : ℝ) := le_trans (Wb 3696 1) (by norm_num)
  have W3700 : w 3700 ≤ (221 / 200000 : ℝ) := le_trans (Wb 3700 1) (by norm_num)
  have W3724 : w 3724 ≤ (1079 / 1000000 : ℝ) := le_trans (Wb 3724 1) (by norm_num)
  have W3732 : w 3732 ≤ (1071 / 1000000 : ℝ) := le_trans (Wb 3732 1) (by norm_num)
  have W3760 : w 3760 ≤ (521 / 500000 : ℝ) := le_trans (Wb 3760 1) (by norm_num)
  have W3788 : w 3788 ≤ (203 / 200000 : ℝ) := le_trans (Wb 3788 1) (by norm_num)
  have W3792 : w 3792 ≤ (1011 / 1000000 : ℝ) := le_trans (Wb 3792 1) (by norm_num)
  have W3796 : w 3796 ≤ (1007 / 1000000 : ℝ) := le_trans (Wb 3796 1) (by norm_num)
  have W3808 : w 3808 ≤ (249 / 250000 : ℝ) := le_trans (Wb 3808 1) (by norm_num)
  have W3820 : w 3820 ≤ (123 / 125000 : ℝ) := le_trans (Wb 3820 1) (by norm_num)
  have W3832 : w 3832 ≤ (973 / 1000000 : ℝ) := le_trans (Wb 3832 1) (by norm_num)
  have W3844 : w 3844 ≤ (481 / 500000 : ℝ) := le_trans (Wb 3844 1) (by norm_num)
  have W3852 : w 3852 ≤ (191 / 200000 : ℝ) := le_trans (Wb 3852 1) (by norm_num)
  have W3864 : w 3864 ≤ (59 / 62500 : ℝ) := le_trans (Wb 3864 1) (by norm_num)
  have W3868 : w 3868 ≤ (941 / 1000000 : ℝ) := le_trans (Wb 3868 1) (by norm_num)
  have W3880 : w 3880 ≤ (93 / 100000 : ℝ) := le_trans (Wb 3880 1) (by norm_num)
  have W3892 : w 3892 ≤ (23 / 25000 : ℝ) := le_trans (Wb 3892 1) (by norm_num)
  have W3896 : w 3896 ≤ (917 / 1000000 : ℝ) := le_trans (Wb 3896 1) (by norm_num)
  have W3968 : w 3968 ≤ (429 / 500000 : ℝ) := le_trans (Wb 3968 1) (by norm_num)
  have W3976 : w 3976 ≤ (213 / 250000 : ℝ) := le_trans (Wb 3976 1) (by norm_num)
  have W3984 : w 3984 ≤ (423 / 500000 : ℝ) := le_trans (Wb 3984 1) (by norm_num)
  have W3988 : w 3988 ≤ (843 / 1000000 : ℝ) := le_trans (Wb 3988 1) (by norm_num)
  have W4020 : w 4020 ≤ (819 / 1000000 : ℝ) := le_trans (Wb 4020 1) (by norm_num)
  have W4104 : w 4104 ≤ (373 / 500000 : ℝ) := le_trans (Wb 4104 0) (by norm_num)
  have W4112 : w 4112 ≤ (739 / 1000000 : ℝ) := le_trans (Wb 4112 0) (by norm_num)
  have W4128 : w 4128 ≤ (363 / 500000 : ℝ) := le_trans (Wb 4128 0) (by norm_num)
  have W4132 : w 4132 ≤ (723 / 1000000 : ℝ) := le_trans (Wb 4132 0) (by norm_num)
  have W4140 : w 4140 ≤ (179 / 250000 : ℝ) := le_trans (Wb 4140 0) (by norm_num)
  have W4144 : w 4144 ≤ (713 / 1000000 : ℝ) := le_trans (Wb 4144 0) (by norm_num)
  have W4156 : w 4156 ≤ (11 / 15625 : ℝ) := le_trans (Wb 4156 0) (by norm_num)
  have W4204 : w 4204 ≤ (667 / 1000000 : ℝ) := le_trans (Wb 4204 0) (by norm_num)
  have W4224 : w 4224 ≤ (163 / 250000 : ℝ) := le_trans (Wb 4224 0) (by norm_num)
  have W4240 : w 4240 ≤ (641 / 1000000 : ℝ) := le_trans (Wb 4240 0) (by norm_num)
  have W4264 : w 4264 ≤ (39 / 62500 : ℝ) := le_trans (Wb 4264 0) (by norm_num)
  have W4272 : w 4272 ≤ (309 / 500000 : ℝ) := le_trans (Wb 4272 0) (by norm_num)
  have W4292 : w 4292 ≤ (121 / 200000 : ℝ) := le_trans (Wb 4292 0) (by norm_num)
  have W4296 : w 4296 ≤ (301 / 500000 : ℝ) := le_trans (Wb 4296 0) (by norm_num)
  have W4320 : w 4320 ≤ (587 / 1000000 : ℝ) := le_trans (Wb 4320 0) (by norm_num)
  have W4324 : w 4324 ≤ (73 / 125000 : ℝ) := le_trans (Wb 4324 0) (by norm_num)
  have W4328 : w 4328 ≤ (291 / 500000 : ℝ) := le_trans (Wb 4328 0) (by norm_num)
  have W4336 : w 4336 ≤ (577 / 1000000 : ℝ) := le_trans (Wb 4336 0) (by norm_num)
  have W4360 : w 4360 ≤ (281 / 500000 : ℝ) := le_trans (Wb 4360 0) (by norm_num)
  have W4364 : w 4364 ≤ (7 / 12500 : ℝ) := le_trans (Wb 4364 0) (by norm_num)
  have W4368 : w 4368 ≤ (557 / 1000000 : ℝ) := le_trans (Wb 4368 0) (by norm_num)
  have W4372 : w 4372 ≤ (111 / 200000 : ℝ) := le_trans (Wb 4372 0) (by norm_num)
  have W4396 : w 4396 ≤ (541 / 1000000 : ℝ) := le_trans (Wb 4396 0) (by norm_num)
  have W4408 : w 4408 ≤ (267 / 500000 : ℝ) := le_trans (Wb 4408 0) (by norm_num)
  have W4420 : w 4420 ≤ (527 / 1000000 : ℝ) := le_trans (Wb 4420 0) (by norm_num)
  have W4468 : w 4468 ≤ (501 / 1000000 : ℝ) := le_trans (Wb 4468 0) (by norm_num)
  have W4488 : w 4488 ≤ (491 / 1000000 : ℝ) := le_trans (Wb 4488 0) (by norm_num)
  have W4492 : w 4492 ≤ (489 / 1000000 : ℝ) := le_trans (Wb 4492 0) (by norm_num)
  have W4516 : w 4516 ≤ (477 / 1000000 : ℝ) := le_trans (Wb 4516 0) (by norm_num)
  have W4536 : w 4536 ≤ (467 / 1000000 : ℝ) := le_trans (Wb 4536 0) (by norm_num)
  have W4544 : w 4544 ≤ (463 / 1000000 : ℝ) := le_trans (Wb 4544 0) (by norm_num)
  have W4548 : w 4548 ≤ (461 / 1000000 : ℝ) := le_trans (Wb 4548 0) (by norm_num)
  have W4560 : w 4560 ≤ (91 / 200000 : ℝ) := le_trans (Wb 4560 0) (by norm_num)
  have W4580 : w 4580 ≤ (223 / 500000 : ℝ) := le_trans (Wb 4580 0) (by norm_num)
  have W4624 : w 4624 ≤ (213 / 500000 : ℝ) := le_trans (Wb 4624 0) (by norm_num)
  have W4632 : w 4632 ≤ (423 / 1000000 : ℝ) := le_trans (Wb 4632 0) (by norm_num)
  have W4636 : w 4636 ≤ (421 / 1000000 : ℝ) := le_trans (Wb 4636 0) (by norm_num)
  have W4648 : w 4648 ≤ (13 / 31250 : ℝ) := le_trans (Wb 4648 0) (by norm_num)
  have W4656 : w 4656 ≤ (413 / 1000000 : ℝ) := le_trans (Wb 4656 0) (by norm_num)
  have W4672 : w 4672 ≤ (203 / 500000 : ℝ) := le_trans (Wb 4672 0) (by norm_num)
  have W4684 : w 4684 ≤ (401 / 1000000 : ℝ) := le_trans (Wb 4684 0) (by norm_num)
  have W4688 : w 4688 ≤ (1 / 2500 : ℝ) := le_trans (Wb 4688 0) (by norm_num)
  have W4708 : w 4708 ≤ (49 / 125000 : ℝ) := le_trans (Wb 4708 0) (by norm_num)
  have W4716 : w 4716 ≤ (389 / 1000000 : ℝ) := le_trans (Wb 4716 0) (by norm_num)
  have W4720 : w 4720 ≤ (387 / 1000000 : ℝ) := le_trans (Wb 4720 0) (by norm_num)
  have W4728 : w 4728 ≤ (6 / 15625 : ℝ) := le_trans (Wb 4728 0) (by norm_num)
  have W4732 : w 4732 ≤ (191 / 500000 : ℝ) := le_trans (Wb 4732 0) (by norm_num)
  have W4776 : w 4776 ≤ (183 / 500000 : ℝ) := le_trans (Wb 4776 0) (by norm_num)
  have W4788 : w 4788 ≤ (181 / 500000 : ℝ) := le_trans (Wb 4788 0) (by norm_num)
  have W4792 : w 4792 ≤ (9 / 25000 : ℝ) := le_trans (Wb 4792 0) (by norm_num)
  have W4812 : w 4812 ≤ (353 / 1000000 : ℝ) := le_trans (Wb 4812 0) (by norm_num)
  have W4816 : w 4816 ≤ (11 / 31250 : ℝ) := le_trans (Wb 4816 0) (by norm_num)
  have W4824 : w 4824 ≤ (349 / 1000000 : ℝ) := le_trans (Wb 4824 0) (by norm_num)
  have W4860 : w 4860 ≤ (337 / 1000000 : ℝ) := le_trans (Wb 4860 0) (by norm_num)
  have W4868 : w 4868 ≤ (67 / 200000 : ℝ) := le_trans (Wb 4868 0) (by norm_num)
  have W4876 : w 4876 ≤ (83 / 250000 : ℝ) := le_trans (Wb 4876 0) (by norm_num)
  have W4884 : w 4884 ≤ (329 / 1000000 : ℝ) := le_trans (Wb 4884 0) (by norm_num)
  have W4888 : w 4888 ≤ (41 / 125000 : ℝ) := le_trans (Wb 4888 0) (by norm_num)
  have W4900 : w 4900 ≤ (81 / 250000 : ℝ) := le_trans (Wb 4900 0) (by norm_num)
  have W4904 : w 4904 ≤ (323 / 1000000 : ℝ) := le_trans (Wb 4904 0) (by norm_num)
  have W4908 : w 4908 ≤ (161 / 500000 : ℝ) := le_trans (Wb 4908 0) (by norm_num)
  have W4912 : w 4912 ≤ (321 / 1000000 : ℝ) := le_trans (Wb 4912 0) (by norm_num)
  have W4924 : w 4924 ≤ (317 / 1000000 : ℝ) := le_trans (Wb 4924 0) (by norm_num)
  have W4956 : w 4956 ≤ (307 / 1000000 : ℝ) := le_trans (Wb 4956 0) (by norm_num)
  have W4960 : w 4960 ≤ (153 / 500000 : ℝ) := le_trans (Wb 4960 0) (by norm_num)
  have W4972 : w 4972 ≤ (303 / 1000000 : ℝ) := le_trans (Wb 4972 0) (by norm_num)
  have W4984 : w 4984 ≤ (299 / 1000000 : ℝ) := le_trans (Wb 4984 0) (by norm_num)
  have W4992 : w 4992 ≤ (297 / 1000000 : ℝ) := le_trans (Wb 4992 0) (by norm_num)
  have W5016 : w 5016 ≤ (29 / 100000 : ℝ) := le_trans (Wb 5016 0) (by norm_num)
  have W5040 : w 5040 ≤ (71 / 250000 : ℝ) := le_trans (Wb 5040 0) (by norm_num)
  have W5044 : w 5044 ≤ (283 / 1000000 : ℝ) := le_trans (Wb 5044 0) (by norm_num)
  have W5084 : w 5084 ≤ (273 / 1000000 : ℝ) := le_trans (Wb 5084 0) (by norm_num)
  have W5160 : w 5160 ≤ (127 / 500000 : ℝ) := le_trans (Wb 5160 0) (by norm_num)
  have W5184 : w 5184 ≤ (249 / 1000000 : ℝ) := le_trans (Wb 5184 0) (by norm_num)
  have W5192 : w 5192 ≤ (247 / 1000000 : ℝ) := le_trans (Wb 5192 0) (by norm_num)
  have W5212 : w 5212 ≤ (121 / 500000 : ℝ) := le_trans (Wb 5212 0) (by norm_num)
  have W5232 : w 5232 ≤ (119 / 500000 : ℝ) := le_trans (Wb 5232 0) (by norm_num)
  have W5244 : w 5244 ≤ (47 / 200000 : ℝ) := le_trans (Wb 5244 0) (by norm_num)
  have W5308 : w 5308 ≤ (111 / 500000 : ℝ) := le_trans (Wb 5308 0) (by norm_num)
  have W5316 : w 5316 ≤ (221 / 1000000 : ℝ) := le_trans (Wb 5316 0) (by norm_num)
  have W5320 : w 5320 ≤ (11 / 50000 : ℝ) := le_trans (Wb 5320 0) (by norm_num)
  have W5328 : w 5328 ≤ (109 / 500000 : ℝ) := le_trans (Wb 5328 0) (by norm_num)
  have W5364 : w 5364 ≤ (211 / 1000000 : ℝ) := le_trans (Wb 5364 0) (by norm_num)
  have W5388 : w 5388 ≤ (207 / 1000000 : ℝ) := le_trans (Wb 5388 0) (by norm_num)
  have W5408 : w 5408 ≤ (203 / 1000000 : ℝ) := le_trans (Wb 5408 0) (by norm_num)
  have W5412 : w 5412 ≤ (203 / 1000000 : ℝ) := le_trans (Wb 5412 0) (by norm_num)
  have W5416 : w 5416 ≤ (101 / 500000 : ℝ) := le_trans (Wb 5416 0) (by norm_num)
  have W5444 : w 5444 ≤ (197 / 1000000 : ℝ) := le_trans (Wb 5444 0) (by norm_num)
  have W5464 : w 5464 ≤ (97 / 500000 : ℝ) := le_trans (Wb 5464 0) (by norm_num)
  have W5472 : w 5472 ≤ (3 / 15625 : ℝ) := le_trans (Wb 5472 0) (by norm_num)
  have W5484 : w 5484 ≤ (19 / 100000 : ℝ) := le_trans (Wb 5484 0) (by norm_num)
  have W5512 : w 5512 ≤ (93 / 500000 : ℝ) := le_trans (Wb 5512 0) (by norm_num)
  have W5520 : w 5520 ≤ (37 / 200000 : ℝ) := le_trans (Wb 5520 0) (by norm_num)
  have W5544 : w 5544 ≤ (181 / 1000000 : ℝ) := le_trans (Wb 5544 0) (by norm_num)
  have W5556 : w 5556 ≤ (179 / 1000000 : ℝ) := le_trans (Wb 5556 0) (by norm_num)
  have W5568 : w 5568 ≤ (177 / 1000000 : ℝ) := le_trans (Wb 5568 0) (by norm_num)
  have W5572 : w 5572 ≤ (177 / 1000000 : ℝ) := le_trans (Wb 5572 0) (by norm_num)
  have W5580 : w 5580 ≤ (7 / 40000 : ℝ) := le_trans (Wb 5580 0) (by norm_num)
  have W5596 : w 5596 ≤ (173 / 1000000 : ℝ) := le_trans (Wb 5596 0) (by norm_num)
  have W5616 : w 5616 ≤ (17 / 100000 : ℝ) := le_trans (Wb 5616 0) (by norm_num)
  have W5628 : w 5628 ≤ (21 / 125000 : ℝ) := le_trans (Wb 5628 0) (by norm_num)
  have W5668 : w 5668 ≤ (163 / 1000000 : ℝ) := le_trans (Wb 5668 0) (by norm_num)
  have W5688 : w 5688 ≤ (1 / 6250 : ℝ) := le_trans (Wb 5688 0) (by norm_num)
  have W5700 : w 5700 ≤ (159 / 1000000 : ℝ) := le_trans (Wb 5700 0) (by norm_num)
  have W5712 : w 5712 ≤ (157 / 1000000 : ℝ) := le_trans (Wb 5712 0) (by norm_num)
  have W5728 : w 5728 ≤ (31 / 200000 : ℝ) := le_trans (Wb 5728 0) (by norm_num)
  have W5732 : w 5732 ≤ (77 / 500000 : ℝ) := le_trans (Wb 5732 0) (by norm_num)
  have W5736 : w 5736 ≤ (77 / 500000 : ℝ) := le_trans (Wb 5736 0) (by norm_num)
  have W5740 : w 5740 ≤ (153 / 1000000 : ℝ) := le_trans (Wb 5740 0) (by norm_num)
  have W5764 : w 5764 ≤ (3 / 20000 : ℝ) := le_trans (Wb 5764 0) (by norm_num)
  have W5800 : w 5800 ≤ (73 / 500000 : ℝ) := le_trans (Wb 5800 0) (by norm_num)
  have W5820 : w 5820 ≤ (9 / 62500 : ℝ) := le_trans (Wb 5820 0) (by norm_num)
  have W5824 : w 5824 ≤ (143 / 1000000 : ℝ) := le_trans (Wb 5824 0) (by norm_num)
  have W5848 : w 5848 ≤ (7 / 50000 : ℝ) := le_trans (Wb 5848 0) (by norm_num)
  have W5856 : w 5856 ≤ (139 / 1000000 : ℝ) := le_trans (Wb 5856 0) (by norm_num)
  have W5860 : w 5860 ≤ (139 / 1000000 : ℝ) := le_trans (Wb 5860 0) (by norm_num)
  have W5868 : w 5868 ≤ (69 / 500000 : ℝ) := le_trans (Wb 5868 0) (by norm_num)
  have W5876 : w 5876 ≤ (137 / 1000000 : ℝ) := le_trans (Wb 5876 0) (by norm_num)
  have W5880 : w 5880 ≤ (137 / 1000000 : ℝ) := le_trans (Wb 5880 0) (by norm_num)
  have W5916 : w 5916 ≤ (133 / 1000000 : ℝ) := le_trans (Wb 5916 0) (by norm_num)
  have W5940 : w 5940 ≤ (13 / 100000 : ℝ) := le_trans (Wb 5940 0) (by norm_num)
  have W5952 : w 5952 ≤ (129 / 1000000 : ℝ) := le_trans (Wb 5952 0) (by norm_num)
  have W6000 : w 6000 ≤ (31 / 250000 : ℝ) := le_trans (Wb 6000 0) (by norm_num)
  have W6024 : w 6024 ≤ (61 / 500000 : ℝ) := le_trans (Wb 6024 0) (by norm_num)
  have W6028 : w 6028 ≤ (121 / 1000000 : ℝ) := le_trans (Wb 6028 0) (by norm_num)
  have W6052 : w 6052 ≤ (119 / 1000000 : ℝ) := le_trans (Wb 6052 0) (by norm_num)
  have W6056 : w 6056 ≤ (119 / 1000000 : ℝ) := le_trans (Wb 6056 0) (by norm_num)
  have W6064 : w 6064 ≤ (59 / 500000 : ℝ) := le_trans (Wb 6064 0) (by norm_num)
  have W6072 : w 6072 ≤ (117 / 1000000 : ℝ) := le_trans (Wb 6072 0) (by norm_num)
  have W6084 : w 6084 ≤ (29 / 250000 : ℝ) := le_trans (Wb 6084 0) (by norm_num)
  have W6088 : w 6088 ≤ (29 / 250000 : ℝ) := le_trans (Wb 6088 0) (by norm_num)
  have W6124 : w 6124 ≤ (113 / 1000000 : ℝ) := le_trans (Wb 6124 0) (by norm_num)
  have W6136 : w 6136 ≤ (7 / 62500 : ℝ) := le_trans (Wb 6136 0) (by norm_num)
  have W6160 : w 6160 ≤ (11 / 100000 : ℝ) := le_trans (Wb 6160 0) (by norm_num)
  have W6164 : w 6164 ≤ (109 / 1000000 : ℝ) := le_trans (Wb 6164 0) (by norm_num)
  have W6172 : w 6172 ≤ (109 / 1000000 : ℝ) := le_trans (Wb 6172 0) (by norm_num)
  have W6184 : w 6184 ≤ (27 / 250000 : ℝ) := le_trans (Wb 6184 0) (by norm_num)
  have W6196 : w 6196 ≤ (107 / 1000000 : ℝ) := le_trans (Wb 6196 0) (by norm_num)
  have W6200 : w 6200 ≤ (53 / 500000 : ℝ) := le_trans (Wb 6200 0) (by norm_num)
  have W6204 : w 6204 ≤ (53 / 500000 : ℝ) := le_trans (Wb 6204 0) (by norm_num)
  have W6240 : w 6240 ≤ (103 / 1000000 : ℝ) := le_trans (Wb 6240 0) (by norm_num)
  have W6244 : w 6244 ≤ (103 / 1000000 : ℝ) := le_trans (Wb 6244 0) (by norm_num)
  have W6252 : w 6252 ≤ (51 / 500000 : ℝ) := le_trans (Wb 6252 0) (by norm_num)
  have W6256 : w 6256 ≤ (51 / 500000 : ℝ) := le_trans (Wb 6256 0) (by norm_num)
  have W6268 : w 6268 ≤ (101 / 1000000 : ℝ) := le_trans (Wb 6268 0) (by norm_num)
  have W6272 : w 6272 ≤ (101 / 1000000 : ℝ) := le_trans (Wb 6272 0) (by norm_num)
  have W6304 : w 6304 ≤ (49 / 500000 : ℝ) := le_trans (Wb 6304 0) (by norm_num)
  have W6308 : w 6308 ≤ (49 / 500000 : ℝ) := le_trans (Wb 6308 0) (by norm_num)
  have W6328 : w 6328 ≤ (3 / 31250 : ℝ) := le_trans (Wb 6328 0) (by norm_num)
  have W6336 : w 6336 ≤ (3 / 31250 : ℝ) := le_trans (Wb 6336 0) (by norm_num)
  have W6340 : w 6340 ≤ (3 / 31250 : ℝ) := le_trans (Wb 6340 0) (by norm_num)
  have W6352 : w 6352 ≤ (19 / 200000 : ℝ) := le_trans (Wb 6352 0) (by norm_num)
  have W6360 : w 6360 ≤ (47 / 500000 : ℝ) := le_trans (Wb 6360 0) (by norm_num)
  have W6384 : w 6384 ≤ (23 / 250000 : ℝ) := le_trans (Wb 6384 0) (by norm_num)
  have W6400 : w 6400 ≤ (91 / 1000000 : ℝ) := le_trans (Wb 6400 0) (by norm_num)
  have W6436 : w 6436 ≤ (89 / 1000000 : ℝ) := le_trans (Wb 6436 0) (by norm_num)
  have W6448 : w 6448 ≤ (11 / 125000 : ℝ) := le_trans (Wb 6448 0) (by norm_num)
  have W6472 : w 6472 ≤ (87 / 1000000 : ℝ) := le_trans (Wb 6472 0) (by norm_num)
  have W6484 : w 6484 ≤ (43 / 500000 : ℝ) := le_trans (Wb 6484 0) (by norm_num)
  have W6504 : w 6504 ≤ (17 / 200000 : ℝ) := le_trans (Wb 6504 0) (by norm_num)
  have W6520 : w 6520 ≤ (21 / 250000 : ℝ) := le_trans (Wb 6520 0) (by norm_num)
  have W6524 : w 6524 ≤ (83 / 1000000 : ℝ) := le_trans (Wb 6524 0) (by norm_num)
  have W6564 : w 6564 ≤ (81 / 1000000 : ℝ) := le_trans (Wb 6564 0) (by norm_num)
  have W6568 : w 6568 ≤ (81 / 1000000 : ℝ) := le_trans (Wb 6568 0) (by norm_num)
  have W6580 : w 6580 ≤ (1 / 12500 : ℝ) := le_trans (Wb 6580 0) (by norm_num)
  have W6612 : w 6612 ≤ (39 / 500000 : ℝ) := le_trans (Wb 6612 0) (by norm_num)
  have W6616 : w 6616 ≤ (39 / 500000 : ℝ) := le_trans (Wb 6616 0) (by norm_num)
  have W6624 : w 6624 ≤ (39 / 500000 : ℝ) := le_trans (Wb 6624 0) (by norm_num)
  have W6648 : w 6648 ≤ (19 / 250000 : ℝ) := le_trans (Wb 6648 0) (by norm_num)
  have W6652 : w 6652 ≤ (19 / 250000 : ℝ) := le_trans (Wb 6652 0) (by norm_num)
  have W6660 : w 6660 ≤ (19 / 250000 : ℝ) := le_trans (Wb 6660 0) (by norm_num)
  have W6724 : w 6724 ≤ (9 / 125000 : ℝ) := le_trans (Wb 6724 0) (by norm_num)
  have W6756 : w 6756 ≤ (71 / 1000000 : ℝ) := le_trans (Wb 6756 0) (by norm_num)
  have W6772 : w 6772 ≤ (7 / 100000 : ℝ) := le_trans (Wb 6772 0) (by norm_num)
  have W6804 : w 6804 ≤ (17 / 250000 : ℝ) := le_trans (Wb 6804 0) (by norm_num)
  have W6828 : w 6828 ≤ (67 / 1000000 : ℝ) := le_trans (Wb 6828 0) (by norm_num)
  have W6832 : w 6832 ≤ (67 / 1000000 : ℝ) := le_trans (Wb 6832 0) (by norm_num)
  have W6884 : w 6884 ≤ (13 / 200000 : ℝ) := le_trans (Wb 6884 0) (by norm_num)
  have W6888 : w 6888 ≤ (1 / 15625 : ℝ) := le_trans (Wb 6888 0) (by norm_num)
  have W6892 : w 6892 ≤ (1 / 15625 : ℝ) := le_trans (Wb 6892 0) (by norm_num)
  have W6920 : w 6920 ≤ (63 / 1000000 : ℝ) := le_trans (Wb 6920 0) (by norm_num)
  have W6956 : w 6956 ≤ (61 / 1000000 : ℝ) := le_trans (Wb 6956 0) (by norm_num)
  have W6960 : w 6960 ≤ (61 / 1000000 : ℝ) := le_trans (Wb 6960 0) (by norm_num)
  have W6976 : w 6976 ≤ (61 / 1000000 : ℝ) := le_trans (Wb 6976 0) (by norm_num)
  have W6988 : w 6988 ≤ (3 / 50000 : ℝ) := le_trans (Wb 6988 0) (by norm_num)
  have W7000 : w 7000 ≤ (3 / 50000 : ℝ) := le_trans (Wb 7000 0) (by norm_num)
  have W7012 : w 7012 ≤ (59 / 1000000 : ℝ) := le_trans (Wb 7012 0) (by norm_num)
  have W7032 : w 7032 ≤ (29 / 500000 : ℝ) := le_trans (Wb 7032 0) (by norm_num)
  have W7044 : w 7044 ≤ (29 / 500000 : ℝ) := le_trans (Wb 7044 0) (by norm_num)
  have W7056 : w 7056 ≤ (57 / 1000000 : ℝ) := le_trans (Wb 7056 0) (by norm_num)
  have W7064 : w 7064 ≤ (57 / 1000000 : ℝ) := le_trans (Wb 7064 0) (by norm_num)
  have W7068 : w 7068 ≤ (57 / 1000000 : ℝ) := le_trans (Wb 7068 0) (by norm_num)
  have W7080 : w 7080 ≤ (7 / 125000 : ℝ) := le_trans (Wb 7080 0) (by norm_num)
  have W7084 : w 7084 ≤ (7 / 125000 : ℝ) := le_trans (Wb 7084 0) (by norm_num)
  have W7104 : w 7104 ≤ (7 / 125000 : ℝ) := le_trans (Wb 7104 0) (by norm_num)
  have W7108 : w 7108 ≤ (11 / 200000 : ℝ) := le_trans (Wb 7108 0) (by norm_num)
  have W7120 : w 7120 ≤ (11 / 200000 : ℝ) := le_trans (Wb 7120 0) (by norm_num)
  have W7140 : w 7140 ≤ (27 / 500000 : ℝ) := le_trans (Wb 7140 0) (by norm_num)
  have W7144 : w 7144 ≤ (27 / 500000 : ℝ) := le_trans (Wb 7144 0) (by norm_num)
  have W7164 : w 7164 ≤ (53 / 1000000 : ℝ) := le_trans (Wb 7164 0) (by norm_num)
  have W7172 : w 7172 ≤ (53 / 1000000 : ℝ) := le_trans (Wb 7172 0) (by norm_num)
  have W7176 : w 7176 ≤ (53 / 1000000 : ℝ) := le_trans (Wb 7176 0) (by norm_num)
  have W7228 : w 7228 ≤ (51 / 1000000 : ℝ) := le_trans (Wb 7228 0) (by norm_num)
  have W7288 : w 7288 ≤ (49 / 1000000 : ℝ) := le_trans (Wb 7288 0) (by norm_num)
  have W7300 : w 7300 ≤ (49 / 1000000 : ℝ) := le_trans (Wb 7300 0) (by norm_num)
  have W7324 : w 7324 ≤ (3 / 62500 : ℝ) := le_trans (Wb 7324 0) (by norm_num)
  have W7344 : w 7344 ≤ (47 / 1000000 : ℝ) := le_trans (Wb 7344 0) (by norm_num)
  have W7348 : w 7348 ≤ (47 / 1000000 : ℝ) := le_trans (Wb 7348 0) (by norm_num)
  have W7368 : w 7368 ≤ (47 / 1000000 : ℝ) := le_trans (Wb 7368 0) (by norm_num)
  have W7372 : w 7372 ≤ (47 / 1000000 : ℝ) := le_trans (Wb 7372 0) (by norm_num)
  have W7380 : w 7380 ≤ (23 / 500000 : ℝ) := le_trans (Wb 7380 0) (by norm_num)
  have W7388 : w 7388 ≤ (23 / 500000 : ℝ) := le_trans (Wb 7388 0) (by norm_num)
  have W7392 : w 7392 ≤ (23 / 500000 : ℝ) := le_trans (Wb 7392 0) (by norm_num)
  have W7420 : w 7420 ≤ (9 / 200000 : ℝ) := le_trans (Wb 7420 0) (by norm_num)
  have W7432 : w 7432 ≤ (9 / 200000 : ℝ) := le_trans (Wb 7432 0) (by norm_num)
  have W7444 : w 7444 ≤ (11 / 250000 : ℝ) := le_trans (Wb 7444 0) (by norm_num)
  have W7460 : w 7460 ≤ (11 / 250000 : ℝ) := le_trans (Wb 7460 0) (by norm_num)
  have W7464 : w 7464 ≤ (11 / 250000 : ℝ) := le_trans (Wb 7464 0) (by norm_num)
  have W7500 : w 7500 ≤ (43 / 1000000 : ℝ) := le_trans (Wb 7500 0) (by norm_num)
  have W7540 : w 7540 ≤ (21 / 500000 : ℝ) := le_trans (Wb 7540 0) (by norm_num)
  have W7560 : w 7560 ≤ (41 / 1000000 : ℝ) := le_trans (Wb 7560 0) (by norm_num)
  have W7564 : w 7564 ≤ (41 / 1000000 : ℝ) := le_trans (Wb 7564 0) (by norm_num)
  have W7568 : w 7568 ≤ (41 / 1000000 : ℝ) := le_trans (Wb 7568 0) (by norm_num)
  have W7576 : w 7576 ≤ (41 / 1000000 : ℝ) := le_trans (Wb 7576 0) (by norm_num)
  have W7588 : w 7588 ≤ (41 / 1000000 : ℝ) := le_trans (Wb 7588 0) (by norm_num)
  have W7620 : w 7620 ≤ (1 / 25000 : ℝ) := le_trans (Wb 7620 0) (by norm_num)
  have W7632 : w 7632 ≤ (39 / 1000000 : ℝ) := le_trans (Wb 7632 0) (by norm_num)
  have W7648 : w 7648 ≤ (39 / 1000000 : ℝ) := le_trans (Wb 7648 0) (by norm_num)
  have W7676 : w 7676 ≤ (19 / 500000 : ℝ) := le_trans (Wb 7676 0) (by norm_num)
  have W7680 : w 7680 ≤ (19 / 500000 : ℝ) := le_trans (Wb 7680 0) (by norm_num)
  have W7684 : w 7684 ≤ (19 / 500000 : ℝ) := le_trans (Wb 7684 0) (by norm_num)
  have W7716 : w 7716 ≤ (37 / 1000000 : ℝ) := le_trans (Wb 7716 0) (by norm_num)
  have W7740 : w 7740 ≤ (37 / 1000000 : ℝ) := le_trans (Wb 7740 0) (by norm_num)
  have W7752 : w 7752 ≤ (37 / 1000000 : ℝ) := le_trans (Wb 7752 0) (by norm_num)
  have W7756 : w 7756 ≤ (37 / 1000000 : ℝ) := le_trans (Wb 7756 0) (by norm_num)
  have W7764 : w 7764 ≤ (9 / 250000 : ℝ) := le_trans (Wb 7764 0) (by norm_num)
  have W7792 : w 7792 ≤ (9 / 250000 : ℝ) := le_trans (Wb 7792 0) (by norm_num)
  have W16 : (413676489 / 1000000 : ℝ) ≤ w 16 := le_trans (by norm_num [Finset.sum_range_succ]) (FLw 16 31 (by norm_num))
  have W40 : (48006217 / 500000 : ℝ) ≤ w 40 := le_trans (by norm_num [Finset.sum_range_succ]) (FLw 40 26 (by norm_num))
  have W44 : (40755667 / 500000 : ℝ) ≤ w 44 := le_trans (by norm_num [Finset.sum_range_succ]) (FLw 44 26 (by norm_num))
  have W60 : (734394 / 15625 : ℝ) ≤ w 60 := le_trans (by norm_num [Finset.sum_range_succ]) (FLw 60 24 (by norm_num))
  have W64 : (41760711 / 1000000 : ℝ) ≤ w 64 := le_trans (by norm_num [Finset.sum_range_succ]) (FLw 64 24 (by norm_num))
  have W72 : (2096177 / 62500 : ℝ) ≤ w 72 := le_trans (by norm_num [Finset.sum_range_succ]) (FLw 72 23 (by norm_num))
  have W80 : (5490983 / 200000 : ℝ) ≤ w 80 := le_trans (by norm_num [Finset.sum_range_succ]) (FLw 80 23 (by norm_num))
  have W88 : (11414229 / 500000 : ℝ) ≤ w 88 := le_trans (by norm_num [Finset.sum_range_succ]) (FLw 88 22 (by norm_num))
  have W116 : (13101259 / 1000000 : ℝ) ≤ w 116 := le_trans (by norm_num [Finset.sum_range_succ]) (FLw 116 21 (by norm_num))
  have W124 : (2850193 / 250000 : ℝ) ≤ w 124 := le_trans (by norm_num [Finset.sum_range_succ]) (FLw 124 20 (by norm_num))
  have W144 : (4141339 / 500000 : ℝ) ≤ w 144 := le_trans (by norm_num [Finset.sum_range_succ]) (FLw 144 19 (by norm_num))
  have W148 : (7802057 / 1000000 : ℝ) ≤ w 148 := le_trans (by norm_num [Finset.sum_range_succ]) (FLw 148 19 (by norm_num))
  have W168 : (9417 / 1600 : ℝ) ≤ w 168 := le_trans (by norm_num [Finset.sum_range_succ]) (FLw 168 19 (by norm_num))
  have W172 : (5579949 / 1000000 : ℝ) ≤ w 172 := le_trans (by norm_num [Finset.sum_range_succ]) (FLw 172 18 (by norm_num))
  have W184 : (23901 / 5000 : ℝ) ≤ w 184 := le_trans (by norm_num [Finset.sum_range_succ]) (FLw 184 18 (by norm_num))
  have W192 : (108233 / 25000 : ℝ) ≤ w 192 := le_trans (by norm_num [Finset.sum_range_succ]) (FLw 192 18 (by norm_num))
  have W196 : (4124711 / 1000000 : ℝ) ≤ w 196 := le_trans (by norm_num [Finset.sum_range_succ]) (FLw 196 18 (by norm_num))
  have W224 : (1496907 / 500000 : ℝ) ≤ w 224 := le_trans (by norm_num [Finset.sum_range_succ]) (FLw 224 17 (by norm_num))
  have W232 : (2746289 / 1000000 : ℝ) ≤ w 232 := le_trans (by norm_num [Finset.sum_range_succ]) (FLw 232 17 (by norm_num))
  have W240 : (504883 / 200000 : ℝ) ≤ w 240 := le_trans (by norm_num [Finset.sum_range_succ]) (FLw 240 17 (by norm_num))
  have W244 : (2422063 / 1000000 : ℝ) ≤ w 244 := le_trans (by norm_num [Finset.sum_range_succ]) (FLw 244 17 (by norm_num))
  have W260 : (2061817 / 1000000 : ℝ) ≤ w 260 := le_trans (by norm_num [Finset.sum_range_succ]) (FLw 260 16 (by norm_num))
  have W264 : (495643 / 250000 : ℝ) ≤ w 264 := le_trans (by norm_num [Finset.sum_range_succ]) (FLw 264 16 (by norm_num))
  have W268 : (953569 / 500000 : ℝ) ≤ w 268 := le_trans (by norm_num [Finset.sum_range_succ]) (FLw 268 16 (by norm_num))
  have W292 : (761497 / 500000 : ℝ) ≤ w 292 := le_trans (by norm_num [Finset.sum_range_succ]) (FLw 292 16 (by norm_num))
  have hterm : ∀ k ∈ Finset.range 7799, ((Lq761 k : ℚ) : ℝ) ≤ a k * w k := by
    intro k hk
    have hkK : k < 7799 := Finset.mem_range.mp hk
    by_cases e0 : k = 0
    · subst e0; rw [ha, v1]; norm_num [Lq761] <;> linarith [W0]
    by_cases e4 : k = 4
    · subst e4; rw [ha, v5]; norm_num [Lq761] <;> linarith [W4]
    by_cases e8 : k = 8
    · subst e8; rw [ha, v9]; norm_num [Lq761] <;> linarith [W8]
    by_cases e12 : k = 12
    · subst e12; rw [ha, v13]; norm_num [Lq761] <;> linarith [W12]
    by_cases e16 : k = 16
    · subst e16; rw [ha, v17]; norm_num [Lq761] <;> linarith [W16]
    by_cases e24 : k = 24
    · subst e24; rw [ha, v25]; norm_num [Lq761] <;> linarith [W24]
    by_cases e28 : k = 28
    · subst e28; rw [ha, v29]; norm_num [Lq761] <;> linarith [W28]
    by_cases e36 : k = 36
    · subst e36; rw [ha, v37]; norm_num [Lq761] <;> linarith [W36]
    by_cases e40 : k = 40
    · subst e40; rw [ha, v41]; norm_num [Lq761] <;> linarith [W40]
    by_cases e44 : k = 44
    · subst e44; rw [ha, v45]; norm_num [Lq761] <;> linarith [W44]
    by_cases e48 : k = 48
    · subst e48; rw [ha, v49]; norm_num [Lq761] <;> linarith [W48]
    by_cases e52 : k = 52
    · subst e52; rw [ha, v53]; norm_num [Lq761] <;> linarith [W52]
    by_cases e60 : k = 60
    · subst e60; rw [ha, v61]; norm_num [Lq761] <;> linarith [W60]
    by_cases e64 : k = 64
    · subst e64; rw [ha, v65]; norm_num [Lq761] <;> linarith [W64]
    by_cases e72 : k = 72
    · subst e72; rw [ha, v73]; norm_num [Lq761] <;> linarith [W72]
    by_cases e80 : k = 80
    · subst e80; rw [ha, v81]; norm_num [Lq761] <;> linarith [W80]
    by_cases e84 : k = 84
    · subst e84; rw [ha, v85]; norm_num [Lq761] <;> linarith [W84]
    by_cases e88 : k = 88
    · subst e88; rw [ha, v89]; norm_num [Lq761] <;> linarith [W88]
    by_cases e96 : k = 96
    · subst e96; rw [ha, v97]; norm_num [Lq761] <;> linarith [W96]
    by_cases e100 : k = 100
    · subst e100; rw [ha, v101]; norm_num [Lq761] <;> linarith [W100]
    by_cases e108 : k = 108
    · subst e108; rw [ha, v109]; norm_num [Lq761] <;> linarith [W108]
    by_cases e112 : k = 112
    · subst e112; rw [ha, v113]; norm_num [Lq761] <;> linarith [W112]
    by_cases e116 : k = 116
    · subst e116; rw [ha, v117]; norm_num [Lq761] <;> linarith [W116]
    by_cases e120 : k = 120
    · subst e120; rw [ha, v121]; norm_num [Lq761] <;> linarith [W120]
    by_cases e124 : k = 124
    · subst e124; rw [ha, v125]; norm_num [Lq761] <;> linarith [W124]
    by_cases e136 : k = 136
    · subst e136; rw [ha, v137]; norm_num [Lq761] <;> linarith [W136]
    by_cases e144 : k = 144
    · subst e144; rw [ha, v145]; norm_num [Lq761] <;> linarith [W144]
    by_cases e148 : k = 148
    · subst e148; rw [ha, v149]; norm_num [Lq761] <;> linarith [W148]
    by_cases e152 : k = 152
    · subst e152; rw [ha, v153]; norm_num [Lq761] <;> linarith [W152]
    by_cases e156 : k = 156
    · subst e156; rw [ha, v157]; norm_num [Lq761] <;> linarith [W156]
    by_cases e168 : k = 168
    · subst e168; rw [ha, v169]; norm_num [Lq761] <;> linarith [W168]
    by_cases e172 : k = 172
    · subst e172; rw [ha, v173]; norm_num [Lq761] <;> linarith [W172]
    by_cases e180 : k = 180
    · subst e180; rw [ha, v181]; norm_num [Lq761] <;> linarith [W180]
    by_cases e184 : k = 184
    · subst e184; rw [ha, v185]; norm_num [Lq761] <;> linarith [W184]
    by_cases e192 : k = 192
    · subst e192; rw [ha, v193]; norm_num [Lq761] <;> linarith [W192]
    by_cases e196 : k = 196
    · subst e196; rw [ha, v197]; norm_num [Lq761] <;> linarith [W196]
    by_cases e204 : k = 204
    · subst e204; rw [ha, v205]; norm_num [Lq761] <;> linarith [W204]
    by_cases e220 : k = 220
    · subst e220; rw [ha, v221]; norm_num [Lq761] <;> linarith [W220]
    by_cases e224 : k = 224
    · subst e224; rw [ha, v225]; norm_num [Lq761] <;> linarith [W224]
    by_cases e228 : k = 228
    · subst e228; rw [ha, v229]; norm_num [Lq761] <;> linarith [W228]
    by_cases e232 : k = 232
    · subst e232; rw [ha, v233]; norm_num [Lq761] <;> linarith [W232]
    by_cases e240 : k = 240
    · subst e240; rw [ha, v241]; norm_num [Lq761] <;> linarith [W240]
    by_cases e244 : k = 244
    · subst e244; rw [ha, v245]; norm_num [Lq761] <;> linarith [W244]
    by_cases e256 : k = 256
    · subst e256; rw [ha, v257]; norm_num [Lq761] <;> linarith [W256]
    by_cases e260 : k = 260
    · subst e260; rw [ha, v261]; norm_num [Lq761] <;> linarith [W260]
    by_cases e264 : k = 264
    · subst e264; rw [ha, v265]; norm_num [Lq761] <;> linarith [W264]
    by_cases e268 : k = 268
    · subst e268; rw [ha, v269]; norm_num [Lq761] <;> linarith [W268]
    by_cases e276 : k = 276
    · subst e276; rw [ha, v277]; norm_num [Lq761] <;> linarith [W276]
    by_cases e280 : k = 280
    · subst e280; rw [ha, v281]; norm_num [Lq761] <;> linarith [W280]
    by_cases e288 : k = 288
    · subst e288; rw [ha, v289]; norm_num [Lq761] <;> linarith [W288]
    by_cases e292 : k = 292
    · subst e292; rw [ha, v293]; norm_num [Lq761] <;> linarith [W292]
    by_cases e304 : k = 304
    · subst e304; rw [ha, v305]; norm_num [Lq761] <;> linarith [W304]
    by_cases e312 : k = 312
    · subst e312; rw [ha, v313]; norm_num [Lq761] <;> linarith [W312]
    by_cases e316 : k = 316
    · subst e316; rw [ha, v317]; norm_num [Lq761] <;> linarith [W316]
    by_cases e336 : k = 336
    · subst e336; rw [ha, v337]; norm_num [Lq761] <;> linarith [W336]
    by_cases e352 : k = 352
    · subst e352; rw [ha, v353]; norm_num [Lq761] <;> linarith [W352]
    by_cases e360 : k = 360
    · subst e360; rw [ha, v361]; norm_num [Lq761] <;> linarith [W360]
    by_cases e364 : k = 364
    · subst e364; rw [ha, v365]; norm_num [Lq761] <;> linarith [W364]
    by_cases e368 : k = 368
    · subst e368; rw [ha, v369]; norm_num [Lq761] <;> linarith [W368]
    by_cases e372 : k = 372
    · subst e372; rw [ha, v373]; norm_num [Lq761] <;> linarith [W372]
    by_cases e388 : k = 388
    · subst e388; rw [ha, v389]; norm_num [Lq761] <;> linarith [W388]
    by_cases e404 : k = 404
    · subst e404; rw [ha, v405]; norm_num [Lq761] <;> linarith [W404]
    by_cases e424 : k = 424
    · subst e424; rw [ha, v425]; norm_num [Lq761] <;> linarith [W424]
    by_cases e444 : k = 444
    · subst e444; rw [ha, v445]; norm_num [Lq761] <;> linarith [W444]
    by_cases e448 : k = 448
    · subst e448; rw [ha, v449]; norm_num [Lq761] <;> linarith [W448]
    by_cases e460 : k = 460
    · subst e460; rw [ha, v461]; norm_num [Lq761] <;> linarith [W460]
    by_cases e492 : k = 492
    · subst e492; rw [ha, v493]; norm_num [Lq761] <;> linarith [W492]
    by_cases e528 : k = 528
    · subst e528; rw [ha, v529]; norm_num [Lq761] <;> linarith [W528]
    by_cases e532 : k = 532
    · subst e532; rw [ha, v533]; norm_num [Lq761] <;> linarith [W532]
    by_cases e548 : k = 548
    · subst e548; rw [ha, v549]; norm_num [Lq761] <;> linarith [W548]
    by_cases e556 : k = 556
    · subst e556; rw [ha, v557]; norm_num [Lq761] <;> linarith [W556]
    by_cases e568 : k = 568
    · subst e568; rw [ha, v569]; norm_num [Lq761] <;> linarith [W568]
    by_cases e584 : k = 584
    · subst e584; rw [ha, v585]; norm_num [Lq761] <;> linarith [W584]
    by_cases e592 : k = 592
    · subst e592; rw [ha, v593]; norm_num [Lq761] <;> linarith [W592]
    by_cases e612 : k = 612
    · subst e612; rw [ha, v613]; norm_num [Lq761] <;> linarith [W612]
    by_cases e616 : k = 616
    · subst e616; rw [ha, v617]; norm_num [Lq761] <;> linarith [W616]
    by_cases e624 : k = 624
    · subst e624; rw [ha, v625]; norm_num [Lq761] <;> linarith [W624]
    by_cases e628 : k = 628
    · subst e628; rw [ha, v629]; norm_num [Lq761] <;> linarith [W628]
    by_cases e640 : k = 640
    · subst e640; rw [ha, v641]; norm_num [Lq761] <;> linarith [W640]
    by_cases e656 : k = 656
    · subst e656; rw [ha, v657]; norm_num [Lq761] <;> linarith [W656]
    by_cases e660 : k = 660
    · subst e660; rw [ha, v661]; norm_num [Lq761] <;> linarith [W660]
    by_cases e676 : k = 676
    · subst e676; rw [ha, v677]; norm_num [Lq761] <;> linarith [W676]
    by_cases e708 : k = 708
    · subst e708; rw [ha, v709]; norm_num [Lq761] <;> linarith [W708]
    by_cases e728 : k = 728
    · subst e728; rw [ha, v729]; norm_num [Lq761] <;> linarith [W728]
    by_cases e732 : k = 732
    · subst e732; rw [ha, v733]; norm_num [Lq761] <;> linarith [W732]
    by_cases e744 : k = 744
    · subst e744; rw [ha, v745]; norm_num [Lq761] <;> linarith [W744]
    by_cases e756 : k = 756
    · subst e756; rw [ha, v757]; norm_num [Lq761] <;> linarith [W756]
    by_cases e792 : k = 792
    · subst e792; rw [ha, v793]; norm_num [Lq761] <;> linarith [W792]
    by_cases e800 : k = 800
    · subst e800; rw [ha, v801]; norm_num [Lq761] <;> linarith [W800]
    by_cases e808 : k = 808
    · subst e808; rw [ha, v809]; norm_num [Lq761] <;> linarith [W808]
    by_cases e832 : k = 832
    · subst e832; rw [ha, v833]; norm_num [Lq761] <;> linarith [W832]
    by_cases e844 : k = 844
    · subst e844; rw [ha, v845]; norm_num [Lq761] <;> linarith [W844]
    by_cases e856 : k = 856
    · subst e856; rw [ha, v857]; norm_num [Lq761] <;> linarith [W856]
    by_cases e864 : k = 864
    · subst e864; rw [ha, v865]; norm_num [Lq761] <;> linarith [W864]
    by_cases e876 : k = 876
    · subst e876; rw [ha, v877]; norm_num [Lq761] <;> linarith [W876]
    by_cases e880 : k = 880
    · subst e880; rw [ha, v881]; norm_num [Lq761] <;> linarith [W880]
    by_cases e900 : k = 900
    · subst e900; rw [ha, v901]; norm_num [Lq761] <;> linarith [W900]
    by_cases e928 : k = 928
    · subst e928; rw [ha, v929]; norm_num [Lq761] <;> linarith [W928]
    by_cases e940 : k = 940
    · subst e940; rw [ha, v941]; norm_num [Lq761] <;> linarith [W940]
    by_cases e948 : k = 948
    · subst e948; rw [ha, v949]; norm_num [Lq761] <;> linarith [W948]
    by_cases e952 : k = 952
    · subst e952; rw [ha, v953]; norm_num [Lq761] <;> linarith [W952]
    by_cases e960 : k = 960
    · subst e960; rw [ha, v961]; norm_num [Lq761] <;> linarith [W960]
    by_cases e964 : k = 964
    · subst e964; rw [ha, v965]; norm_num [Lq761] <;> linarith [W964]
    by_cases e984 : k = 984
    · subst e984; rw [ha, v985]; norm_num [Lq761] <;> linarith [W984]
    by_cases e1012 : k = 1012
    · subst e1012; rw [ha, v1013]; norm_num [Lq761] <;> linarith [W1012]
    by_cases e1020 : k = 1020
    · subst e1020; rw [ha, v1021]; norm_num [Lq761] <;> linarith [W1020]
    by_cases e1024 : k = 1024
    · subst e1024; rw [ha, v1025]; norm_num [Lq761] <;> linarith [W1024]
    by_cases e1032 : k = 1032
    · subst e1032; rw [ha, v1033]; norm_num [Lq761] <;> linarith [W1032]
    by_cases e1052 : k = 1052
    · subst e1052; rw [ha, v1053]; norm_num [Lq761] <;> linarith [W1052]
    by_cases e1060 : k = 1060
    · subst e1060; rw [ha, v1061]; norm_num [Lq761] <;> linarith [W1060]
    by_cases e1068 : k = 1068
    · subst e1068; rw [ha, v1069]; norm_num [Lq761] <;> linarith [W1068]
    by_cases e1116 : k = 1116
    · subst e1116; rw [ha, v1117]; norm_num [Lq761] <;> linarith [W1116]
    by_cases e1124 : k = 1124
    · subst e1124; rw [ha, v1125]; norm_num [Lq761] <;> linarith [W1124]
    by_cases e1128 : k = 1128
    · subst e1128; rw [ha, v1129]; norm_num [Lq761] <;> linarith [W1128]
    by_cases e1156 : k = 1156
    · subst e1156; rw [ha, v1157]; norm_num [Lq761] <;> linarith [W1156]
    by_cases e1164 : k = 1164
    · subst e1164; rw [ha, v1165]; norm_num [Lq761] <;> linarith [W1164]
    by_cases e1180 : k = 1180
    · subst e1180; rw [ha, v1181]; norm_num [Lq761] <;> linarith [W1180]
    by_cases e1188 : k = 1188
    · subst e1188; rw [ha, v1189]; norm_num [Lq761] <;> linarith [W1188]
    by_cases e1192 : k = 1192
    · subst e1192; rw [ha, v1193]; norm_num [Lq761] <;> linarith [W1192]
    by_cases e1200 : k = 1200
    · subst e1200; rw [ha, v1201]; norm_num [Lq761] <;> linarith [W1200]
    by_cases e1204 : k = 1204
    · subst e1204; rw [ha, v1205]; norm_num [Lq761] <;> linarith [W1204]
    by_cases e1228 : k = 1228
    · subst e1228; rw [ha, v1229]; norm_num [Lq761] <;> linarith [W1228]
    by_cases e1288 : k = 1288
    · subst e1288; rw [ha, v1289]; norm_num [Lq761] <;> linarith [W1288]
    by_cases e1304 : k = 1304
    · subst e1304; rw [ha, v1305]; norm_num [Lq761] <;> linarith [W1304]
    by_cases e1320 : k = 1320
    · subst e1320; rw [ha, v1321]; norm_num [Lq761] <;> linarith [W1320]
    by_cases e1340 : k = 1340
    · subst e1340; rw [ha, v1341]; norm_num [Lq761] <;> linarith [W1340]
    by_cases e1344 : k = 1344
    · subst e1344; rw [ha, v1345]; norm_num [Lq761] <;> linarith [W1344]
    by_cases e1368 : k = 1368
    · subst e1368; rw [ha, v1369]; norm_num [Lq761] <;> linarith [W1368]
    by_cases e1372 : k = 1372
    · subst e1372; rw [ha, v1373]; norm_num [Lq761] <;> linarith [W1372]
    by_cases e1380 : k = 1380
    · subst e1380; rw [ha, v1381]; norm_num [Lq761] <;> linarith [W1380]
    by_cases e1452 : k = 1452
    · subst e1452; rw [ha, v1453]; norm_num [Lq761] <;> linarith [W1452]
    by_cases e1464 : k = 1464
    · subst e1464; rw [ha, v1465]; norm_num [Lq761] <;> linarith [W1464]
    by_cases e1480 : k = 1480
    · subst e1480; rw [ha, v1481]; norm_num [Lq761] <;> linarith [W1480]
    by_cases e1516 : k = 1516
    · subst e1516; rw [ha, v1517]; norm_num [Lq761] <;> linarith [W1516]
    by_cases e1520 : k = 1520
    · subst e1520; rw [ha, v1521]; norm_num [Lq761] <;> linarith [W1520]
    by_cases e1524 : k = 1524
    · subst e1524; rw [ha, v1525]; norm_num [Lq761] <;> linarith [W1524]
    by_cases e1548 : k = 1548
    · subst e1548; rw [ha, v1549]; norm_num [Lq761] <;> linarith [W1548]
    by_cases e1556 : k = 1556
    · subst e1556; rw [ha, v1557]; norm_num [Lq761] <;> linarith [W1556]
    by_cases e1612 : k = 1612
    · subst e1612; rw [ha, v1613]; norm_num [Lq761] <;> linarith [W1612]
    by_cases e1620 : k = 1620
    · subst e1620; rw [ha, v1621]; norm_num [Lq761] <;> linarith [W1620]
    by_cases e1624 : k = 1624
    · subst e1624; rw [ha, v1625]; norm_num [Lq761] <;> linarith [W1624]
    by_cases e1648 : k = 1648
    · subst e1648; rw [ha, v1649]; norm_num [Lq761] <;> linarith [W1648]
    by_cases e1664 : k = 1664
    · subst e1664; rw [ha, v1665]; norm_num [Lq761] <;> linarith [W1664]
    by_cases e1668 : k = 1668
    · subst e1668; rw [ha, v1669]; norm_num [Lq761] <;> linarith [W1668]
    by_cases e1692 : k = 1692
    · subst e1692; rw [ha, v1693]; norm_num [Lq761] <;> linarith [W1692]
    by_cases e1696 : k = 1696
    · subst e1696; rw [ha, v1697]; norm_num [Lq761] <;> linarith [W1696]
    by_cases e1708 : k = 1708
    · subst e1708; rw [ha, v1709]; norm_num [Lq761] <;> linarith [W1708]
    by_cases e1716 : k = 1716
    · subst e1716; rw [ha, v1717]; norm_num [Lq761] <;> linarith [W1716]
    by_cases e1736 : k = 1736
    · subst e1736; rw [ha, v1737]; norm_num [Lq761] <;> linarith [W1736]
    by_cases e1740 : k = 1740
    · subst e1740; rw [ha, v1741]; norm_num [Lq761] <;> linarith [W1740]
    by_cases e1744 : k = 1744
    · subst e1744; rw [ha, v1745]; norm_num [Lq761] <;> linarith [W1744]
    by_cases e1768 : k = 1768
    · subst e1768; rw [ha, v1769]; norm_num [Lq761] <;> linarith [W1768]
    by_cases e1772 : k = 1772
    · subst e1772; rw [ha, v1773]; norm_num [Lq761] <;> linarith [W1772]
    by_cases e1824 : k = 1824
    · subst e1824; rw [ha, v1825]; norm_num [Lq761] <;> linarith [W1824]
    by_cases e1848 : k = 1848
    · subst e1848; rw [ha, v1849]; norm_num [Lq761] <;> linarith [W1848]
    by_cases e1852 : k = 1852
    · subst e1852; rw [ha, v1853]; norm_num [Lq761] <;> linarith [W1852]
    by_cases e1860 : k = 1860
    · subst e1860; rw [ha, v1861]; norm_num [Lq761] <;> linarith [W1860]
    by_cases e1884 : k = 1884
    · subst e1884; rw [ha, v1885]; norm_num [Lq761] <;> linarith [W1884]
    by_cases e1888 : k = 1888
    · subst e1888; rw [ha, v1889]; norm_num [Lq761] <;> linarith [W1888]
    by_cases e1900 : k = 1900
    · subst e1900; rw [ha, v1901]; norm_num [Lq761] <;> linarith [W1900]
    by_cases e1912 : k = 1912
    · subst e1912; rw [ha, v1913]; norm_num [Lq761] <;> linarith [W1912]
    by_cases e1920 : k = 1920
    · subst e1920; rw [ha, v1921]; norm_num [Lq761] <;> linarith [W1920]
    by_cases e1936 : k = 1936
    · subst e1936; rw [ha, v1937]; norm_num [Lq761] <;> linarith [W1936]
    by_cases e1972 : k = 1972
    · subst e1972; rw [ha, v1973]; norm_num [Lq761] <;> linarith [W1972]
    by_cases e1984 : k = 1984
    · subst e1984; rw [ha, v1985]; norm_num [Lq761] <;> linarith [W1984]
    by_cases e1992 : k = 1992
    · subst e1992; rw [ha, v1993]; norm_num [Lq761] <;> linarith [W1992]
    by_cases e1996 : k = 1996
    · subst e1996; rw [ha, v1997]; norm_num [Lq761] <;> linarith [W1996]
    by_cases e2004 : k = 2004
    · subst e2004; rw [ha, v2005]; norm_num [Lq761] <;> linarith [W2004]
    by_cases e2008 : k = 2008
    · subst e2008; rw [ha, v2009]; norm_num [Lq761] <;> linarith [W2008]
    by_cases e2016 : k = 2016
    · subst e2016; rw [ha, v2017]; norm_num [Lq761] <;> linarith [W2016]
    by_cases e2024 : k = 2024
    · subst e2024; rw [ha, v2025]; norm_num [Lq761] <;> linarith [W2024]
    by_cases e2044 : k = 2044
    · subst e2044; rw [ha, v2045]; norm_num [Lq761] <;> linarith [W2044]
    by_cases e2052 : k = 2052
    · subst e2052; rw [ha, v2053]; norm_num [Lq761] <;> linarith [W2052]
    by_cases e2056 : k = 2056
    · subst e2056; rw [ha, v2057]; norm_num [Lq761] <;> linarith [W2056]
    by_cases e2068 : k = 2068
    · subst e2068; rw [ha, v2069]; norm_num [Lq761] <;> linarith [W2068]
    by_cases e2088 : k = 2088
    · subst e2088; rw [ha, v2089]; norm_num [Lq761] <;> linarith [W2088]
    by_cases e2096 : k = 2096
    · subst e2096; rw [ha, v2097]; norm_num [Lq761] <;> linarith [W2096]
    by_cases e2104 : k = 2104
    · subst e2104; rw [ha, v2105]; norm_num [Lq761] <;> linarith [W2104]
    by_cases e2116 : k = 2116
    · subst e2116; rw [ha, v2117]; norm_num [Lq761] <;> linarith [W2116]
    by_cases e2128 : k = 2128
    · subst e2128; rw [ha, v2129]; norm_num [Lq761] <;> linarith [W2128]
    by_cases e2136 : k = 2136
    · subst e2136; rw [ha, v2137]; norm_num [Lq761] <;> linarith [W2136]
    by_cases e2152 : k = 2152
    · subst e2152; rw [ha, v2153]; norm_num [Lq761] <;> linarith [W2152]
    by_cases e2164 : k = 2164
    · subst e2164; rw [ha, v2165]; norm_num [Lq761] <;> linarith [W2164]
    by_cases e2168 : k = 2168
    · subst e2168; rw [ha, v2169]; norm_num [Lq761] <;> linarith [W2168]
    by_cases e2172 : k = 2172
    · subst e2172; rw [ha, v2173]; norm_num [Lq761] <;> linarith [W2172]
    by_cases e2196 : k = 2196
    · subst e2196; rw [ha, v2197]; norm_num [Lq761] <;> linarith [W2196]
    by_cases e2204 : k = 2204
    · subst e2204; rw [ha, v2205]; norm_num [Lq761] <;> linarith [W2204]
    by_cases e2208 : k = 2208
    · subst e2208; rw [ha, v2209]; norm_num [Lq761] <;> linarith [W2208]
    by_cases e2212 : k = 2212
    · subst e2212; rw [ha, v2213]; norm_num [Lq761] <;> linarith [W2212]
    by_cases e2224 : k = 2224
    · subst e2224; rw [ha, v2225]; norm_num [Lq761] <;> linarith [W2224]
    by_cases e2248 : k = 2248
    · subst e2248; rw [ha, v2249]; norm_num [Lq761] <;> linarith [W2248]
    by_cases e2256 : k = 2256
    · subst e2256; rw [ha, v2257]; norm_num [Lq761] <;> linarith [W2256]
    by_cases e2272 : k = 2272
    · subst e2272; rw [ha, v2273]; norm_num [Lq761] <;> linarith [W2272]
    by_cases e2284 : k = 2284
    · subst e2284; rw [ha, v2285]; norm_num [Lq761] <;> linarith [W2284]
    by_cases e2308 : k = 2308
    · subst e2308; rw [ha, v2309]; norm_num [Lq761] <;> linarith [W2308]
    by_cases e2328 : k = 2328
    · subst e2328; rw [ha, v2329]; norm_num [Lq761] <;> linarith [W2328]
    by_cases e2348 : k = 2348
    · subst e2348; rw [ha, v2349]; norm_num [Lq761] <;> linarith [W2348]
    by_cases e2356 : k = 2356
    · subst e2356; rw [ha, v2357]; norm_num [Lq761] <;> linarith [W2356]
    by_cases e2384 : k = 2384
    · subst e2384; rw [ha, v2385]; norm_num [Lq761] <;> linarith [W2384]
    by_cases e2392 : k = 2392
    · subst e2392; rw [ha, v2393]; norm_num [Lq761] <;> linarith [W2392]
    by_cases e2404 : k = 2404
    · subst e2404; rw [ha, v2405]; norm_num [Lq761] <;> linarith [W2404]
    by_cases e2420 : k = 2420
    · subst e2420; rw [ha, v2421]; norm_num [Lq761] <;> linarith [W2420]
    by_cases e2436 : k = 2436
    · subst e2436; rw [ha, v2437]; norm_num [Lq761] <;> linarith [W2436]
    by_cases e2476 : k = 2476
    · subst e2476; rw [ha, v2477]; norm_num [Lq761] <;> linarith [W2476]
    by_cases e2508 : k = 2508
    · subst e2508; rw [ha, v2509]; norm_num [Lq761] <;> linarith [W2508]
    by_cases e2544 : k = 2544
    · subst e2544; rw [ha, v2545]; norm_num [Lq761] <;> linarith [W2544]
    by_cases e2548 : k = 2548
    · subst e2548; rw [ha, v2549]; norm_num [Lq761] <;> linarith [W2548]
    by_cases e2556 : k = 2556
    · subst e2556; rw [ha, v2557]; norm_num [Lq761] <;> linarith [W2556]
    by_cases e2560 : k = 2560
    · subst e2560; rw [ha, v2561]; norm_num [Lq761] <;> linarith [W2560]
    by_cases e2580 : k = 2580
    · subst e2580; rw [ha, v2581]; norm_num [Lq761] <;> linarith [W2580]
    by_cases e2592 : k = 2592
    · subst e2592; rw [ha, v2593]; norm_num [Lq761] <;> linarith [W2592]
    by_cases e2604 : k = 2604
    · subst e2604; rw [ha, v2605]; norm_num [Lq761] <;> linarith [W2604]
    by_cases e2616 : k = 2616
    · subst e2616; rw [ha, v2617]; norm_num [Lq761] <;> linarith [W2616]
    by_cases e2636 : k = 2636
    · subst e2636; rw [ha, v2637]; norm_num [Lq761] <;> linarith [W2636]
    by_cases e2656 : k = 2656
    · subst e2656; rw [ha, v2657]; norm_num [Lq761] <;> linarith [W2656]
    by_cases e2668 : k = 2668
    · subst e2668; rw [ha, v2669]; norm_num [Lq761] <;> linarith [W2668]
    by_cases e2676 : k = 2676
    · subst e2676; rw [ha, v2677]; norm_num [Lq761] <;> linarith [W2676]
    by_cases e2688 : k = 2688
    · subst e2688; rw [ha, v2689]; norm_num [Lq761] <;> linarith [W2688]
    by_cases e2700 : k = 2700
    · subst e2700; rw [ha, v2701]; norm_num [Lq761] <;> linarith [W2700]
    by_cases e2704 : k = 2704
    · subst e2704; rw [ha, v2705]; norm_num [Lq761] <;> linarith [W2704]
    by_cases e2728 : k = 2728
    · subst e2728; rw [ha, v2729]; norm_num [Lq761] <;> linarith [W2728]
    by_cases e2752 : k = 2752
    · subst e2752; rw [ha, v2753]; norm_num [Lq761] <;> linarith [W2752]
    by_cases e2776 : k = 2776
    · subst e2776; rw [ha, v2777]; norm_num [Lq761] <;> linarith [W2776]
    by_cases e2796 : k = 2796
    · subst e2796; rw [ha, v2797]; norm_num [Lq761] <;> linarith [W2796]
    by_cases e2800 : k = 2800
    · subst e2800; rw [ha, v2801]; norm_num [Lq761] <;> linarith [W2800]
    by_cases e2836 : k = 2836
    · subst e2836; rw [ha, v2837]; norm_num [Lq761] <;> linarith [W2836]
    by_cases e2884 : k = 2884
    · subst e2884; rw [ha, v2885]; norm_num [Lq761] <;> linarith [W2884]
    by_cases e2924 : k = 2924
    · subst e2924; rw [ha, v2925]; norm_num [Lq761] <;> linarith [W2924]
    by_cases e2968 : k = 2968
    · subst e2968; rw [ha, v2969]; norm_num [Lq761] <;> linarith [W2968]
    by_cases e2988 : k = 2988
    · subst e2988; rw [ha, v2989]; norm_num [Lq761] <;> linarith [W2988]
    by_cases e2996 : k = 2996
    · subst e2996; rw [ha, v2997]; norm_num [Lq761] <;> linarith [W2996]
    by_cases e3004 : k = 3004
    · subst e3004; rw [ha, v3005]; norm_num [Lq761] <;> linarith [W3004]
    by_cases e3028 : k = 3028
    · subst e3028; rw [ha, v3029]; norm_num [Lq761] <;> linarith [W3028]
    by_cases e3036 : k = 3036
    · subst e3036; rw [ha, v3037]; norm_num [Lq761] <;> linarith [W3036]
    by_cases e3076 : k = 3076
    · subst e3076; rw [ha, v3077]; norm_num [Lq761] <;> linarith [W3076]
    by_cases e3088 : k = 3088
    · subst e3088; rw [ha, v3089]; norm_num [Lq761] <;> linarith [W3088]
    by_cases e3108 : k = 3108
    · subst e3108; rw [ha, v3109]; norm_num [Lq761] <;> linarith [W3108]
    by_cases e3120 : k = 3120
    · subst e3120; rw [ha, v3121]; norm_num [Lq761] <;> linarith [W3120]
    by_cases e3124 : k = 3124
    · subst e3124; rw [ha, v3125]; norm_num [Lq761] <;> linarith [W3124]
    by_cases e3132 : k = 3132
    · subst e3132; rw [ha, v3133]; norm_num [Lq761] <;> linarith [W3132]
    by_cases e3140 : k = 3140
    · subst e3140; rw [ha, v3141]; norm_num [Lq761] <;> linarith [W3140]
    by_cases e3168 : k = 3168
    · subst e3168; rw [ha, v3169]; norm_num [Lq761] <;> linarith [W3168]
    by_cases e3180 : k = 3180
    · subst e3180; rw [ha, v3181]; norm_num [Lq761] <;> linarith [W3180]
    by_cases e3184 : k = 3184
    · subst e3184; rw [ha, v3185]; norm_num [Lq761] <;> linarith [W3184]
    by_cases e3216 : k = 3216
    · subst e3216; rw [ha, v3217]; norm_num [Lq761] <;> linarith [W3216]
    by_cases e3220 : k = 3220
    · subst e3220; rw [ha, v3221]; norm_num [Lq761] <;> linarith [W3220]
    by_cases e3232 : k = 3232
    · subst e3232; rw [ha, v3233]; norm_num [Lq761] <;> linarith [W3232]
    by_cases e3256 : k = 3256
    · subst e3256; rw [ha, v3257]; norm_num [Lq761] <;> linarith [W3256]
    by_cases e3264 : k = 3264
    · subst e3264; rw [ha, v3265]; norm_num [Lq761] <;> linarith [W3264]
    by_cases e3292 : k = 3292
    · subst e3292; rw [ha, v3293]; norm_num [Lq761] <;> linarith [W3292]
    by_cases e3312 : k = 3312
    · subst e3312; rw [ha, v3313]; norm_num [Lq761] <;> linarith [W3312]
    by_cases e3328 : k = 3328
    · subst e3328; rw [ha, v3329]; norm_num [Lq761] <;> linarith [W3328]
    by_cases e3364 : k = 3364
    · subst e3364; rw [ha, v3365]; norm_num [Lq761] <;> linarith [W3364]
    by_cases e3372 : k = 3372
    · subst e3372; rw [ha, v3373]; norm_num [Lq761] <;> linarith [W3372]
    by_cases e3392 : k = 3392
    · subst e3392; rw [ha, v3393]; norm_num [Lq761] <;> linarith [W3392]
    by_cases e3432 : k = 3432
    · subst e3432; rw [ha, v3433]; norm_num [Lq761] <;> linarith [W3432]
    by_cases e3444 : k = 3444
    · subst e3444; rw [ha, v3445]; norm_num [Lq761] <;> linarith [W3444]
    by_cases e3448 : k = 3448
    · subst e3448; rw [ha, v3449]; norm_num [Lq761] <;> linarith [W3448]
    by_cases e3460 : k = 3460
    · subst e3460; rw [ha, v3461]; norm_num [Lq761] <;> linarith [W3460]
    by_cases e3468 : k = 3468
    · subst e3468; rw [ha, v3469]; norm_num [Lq761] <;> linarith [W3468]
    by_cases e3480 : k = 3480
    · subst e3480; rw [ha, v3481]; norm_num [Lq761] <;> linarith [W3480]
    by_cases e3484 : k = 3484
    · subst e3484; rw [ha, v3485]; norm_num [Lq761] <;> linarith [W3484]
    by_cases e3496 : k = 3496
    · subst e3496; rw [ha, v3497]; norm_num [Lq761] <;> linarith [W3496]
    by_cases e3504 : k = 3504
    · subst e3504; rw [ha, v3505]; norm_num [Lq761] <;> linarith [W3504]
    by_cases e3532 : k = 3532
    · subst e3532; rw [ha, v3533]; norm_num [Lq761] <;> linarith [W3532]
    by_cases e3540 : k = 3540
    · subst e3540; rw [ha, v3541]; norm_num [Lq761] <;> linarith [W3540]
    by_cases e3572 : k = 3572
    · subst e3572; rw [ha, v3573]; norm_num [Lq761] <;> linarith [W3572]
    by_cases e3576 : k = 3576
    · subst e3576; rw [ha, v3577]; norm_num [Lq761] <;> linarith [W3576]
    by_cases e3580 : k = 3580
    · subst e3580; rw [ha, v3581]; norm_num [Lq761] <;> linarith [W3580]
    by_cases e3592 : k = 3592
    · subst e3592; rw [ha, v3593]; norm_num [Lq761] <;> linarith [W3592]
    by_cases e3608 : k = 3608
    · subst e3608; rw [ha, v3609]; norm_num [Lq761] <;> linarith [W3608]
    by_cases e3612 : k = 3612
    · subst e3612; rw [ha, v3613]; norm_num [Lq761] <;> linarith [W3612]
    by_cases e3624 : k = 3624
    · subst e3624; rw [ha, v3625]; norm_num [Lq761] <;> linarith [W3624]
    by_cases e3680 : k = 3680
    · subst e3680; rw [ha, v3681]; norm_num [Lq761] <;> linarith [W3680]
    by_cases e3696 : k = 3696
    · subst e3696; rw [ha, v3697]; norm_num [Lq761] <;> linarith [W3696]
    by_cases e3700 : k = 3700
    · subst e3700; rw [ha, v3701]; norm_num [Lq761] <;> linarith [W3700]
    by_cases e3724 : k = 3724
    · subst e3724; rw [ha, v3725]; norm_num [Lq761] <;> linarith [W3724]
    by_cases e3732 : k = 3732
    · subst e3732; rw [ha, v3733]; norm_num [Lq761] <;> linarith [W3732]
    by_cases e3760 : k = 3760
    · subst e3760; rw [ha, v3761]; norm_num [Lq761] <;> linarith [W3760]
    by_cases e3788 : k = 3788
    · subst e3788; rw [ha, v3789]; norm_num [Lq761] <;> linarith [W3788]
    by_cases e3792 : k = 3792
    · subst e3792; rw [ha, v3793]; norm_num [Lq761] <;> linarith [W3792]
    by_cases e3796 : k = 3796
    · subst e3796; rw [ha, v3797]; norm_num [Lq761] <;> linarith [W3796]
    by_cases e3808 : k = 3808
    · subst e3808; rw [ha, v3809]; norm_num [Lq761] <;> linarith [W3808]
    by_cases e3820 : k = 3820
    · subst e3820; rw [ha, v3821]; norm_num [Lq761] <;> linarith [W3820]
    by_cases e3832 : k = 3832
    · subst e3832; rw [ha, v3833]; norm_num [Lq761] <;> linarith [W3832]
    by_cases e3844 : k = 3844
    · subst e3844; rw [ha, v3845]; norm_num [Lq761] <;> linarith [W3844]
    by_cases e3852 : k = 3852
    · subst e3852; rw [ha, v3853]; norm_num [Lq761] <;> linarith [W3852]
    by_cases e3864 : k = 3864
    · subst e3864; rw [ha, v3865]; norm_num [Lq761] <;> linarith [W3864]
    by_cases e3868 : k = 3868
    · subst e3868; rw [ha, v3869]; norm_num [Lq761] <;> linarith [W3868]
    by_cases e3880 : k = 3880
    · subst e3880; rw [ha, v3881]; norm_num [Lq761] <;> linarith [W3880]
    by_cases e3892 : k = 3892
    · subst e3892; rw [ha, v3893]; norm_num [Lq761] <;> linarith [W3892]
    by_cases e3896 : k = 3896
    · subst e3896; rw [ha, v3897]; norm_num [Lq761] <;> linarith [W3896]
    by_cases e3968 : k = 3968
    · subst e3968; rw [ha, v3969]; norm_num [Lq761] <;> linarith [W3968]
    by_cases e3976 : k = 3976
    · subst e3976; rw [ha, v3977]; norm_num [Lq761] <;> linarith [W3976]
    by_cases e3984 : k = 3984
    · subst e3984; rw [ha, v3985]; norm_num [Lq761] <;> linarith [W3984]
    by_cases e3988 : k = 3988
    · subst e3988; rw [ha, v3989]; norm_num [Lq761] <;> linarith [W3988]
    by_cases e4020 : k = 4020
    · subst e4020; rw [ha, v4021]; norm_num [Lq761] <;> linarith [W4020]
    by_cases e4104 : k = 4104
    · subst e4104; rw [ha, v4105]; norm_num [Lq761] <;> linarith [W4104]
    by_cases e4112 : k = 4112
    · subst e4112; rw [ha, v4113]; norm_num [Lq761] <;> linarith [W4112]
    by_cases e4128 : k = 4128
    · subst e4128; rw [ha, v4129]; norm_num [Lq761] <;> linarith [W4128]
    by_cases e4132 : k = 4132
    · subst e4132; rw [ha, v4133]; norm_num [Lq761] <;> linarith [W4132]
    by_cases e4140 : k = 4140
    · subst e4140; rw [ha, v4141]; norm_num [Lq761] <;> linarith [W4140]
    by_cases e4144 : k = 4144
    · subst e4144; rw [ha, v4145]; norm_num [Lq761] <;> linarith [W4144]
    by_cases e4156 : k = 4156
    · subst e4156; rw [ha, v4157]; norm_num [Lq761] <;> linarith [W4156]
    by_cases e4204 : k = 4204
    · subst e4204; rw [ha, v4205]; norm_num [Lq761] <;> linarith [W4204]
    by_cases e4224 : k = 4224
    · subst e4224; rw [ha, v4225]; norm_num [Lq761] <;> linarith [W4224]
    by_cases e4240 : k = 4240
    · subst e4240; rw [ha, v4241]; norm_num [Lq761] <;> linarith [W4240]
    by_cases e4264 : k = 4264
    · subst e4264; rw [ha, v4265]; norm_num [Lq761] <;> linarith [W4264]
    by_cases e4272 : k = 4272
    · subst e4272; rw [ha, v4273]; norm_num [Lq761] <;> linarith [W4272]
    by_cases e4292 : k = 4292
    · subst e4292; rw [ha, v4293]; norm_num [Lq761] <;> linarith [W4292]
    by_cases e4296 : k = 4296
    · subst e4296; rw [ha, v4297]; norm_num [Lq761] <;> linarith [W4296]
    by_cases e4320 : k = 4320
    · subst e4320; rw [ha, v4321]; norm_num [Lq761] <;> linarith [W4320]
    by_cases e4324 : k = 4324
    · subst e4324; rw [ha, v4325]; norm_num [Lq761] <;> linarith [W4324]
    by_cases e4328 : k = 4328
    · subst e4328; rw [ha, v4329]; norm_num [Lq761] <;> linarith [W4328]
    by_cases e4336 : k = 4336
    · subst e4336; rw [ha, v4337]; norm_num [Lq761] <;> linarith [W4336]
    by_cases e4360 : k = 4360
    · subst e4360; rw [ha, v4361]; norm_num [Lq761] <;> linarith [W4360]
    by_cases e4364 : k = 4364
    · subst e4364; rw [ha, v4365]; norm_num [Lq761] <;> linarith [W4364]
    by_cases e4368 : k = 4368
    · subst e4368; rw [ha, v4369]; norm_num [Lq761] <;> linarith [W4368]
    by_cases e4372 : k = 4372
    · subst e4372; rw [ha, v4373]; norm_num [Lq761] <;> linarith [W4372]
    by_cases e4396 : k = 4396
    · subst e4396; rw [ha, v4397]; norm_num [Lq761] <;> linarith [W4396]
    by_cases e4408 : k = 4408
    · subst e4408; rw [ha, v4409]; norm_num [Lq761] <;> linarith [W4408]
    by_cases e4420 : k = 4420
    · subst e4420; rw [ha, v4421]; norm_num [Lq761] <;> linarith [W4420]
    by_cases e4468 : k = 4468
    · subst e4468; rw [ha, v4469]; norm_num [Lq761] <;> linarith [W4468]
    by_cases e4488 : k = 4488
    · subst e4488; rw [ha, v4489]; norm_num [Lq761] <;> linarith [W4488]
    by_cases e4492 : k = 4492
    · subst e4492; rw [ha, v4493]; norm_num [Lq761] <;> linarith [W4492]
    by_cases e4516 : k = 4516
    · subst e4516; rw [ha, v4517]; norm_num [Lq761] <;> linarith [W4516]
    by_cases e4536 : k = 4536
    · subst e4536; rw [ha, v4537]; norm_num [Lq761] <;> linarith [W4536]
    by_cases e4544 : k = 4544
    · subst e4544; rw [ha, v4545]; norm_num [Lq761] <;> linarith [W4544]
    by_cases e4548 : k = 4548
    · subst e4548; rw [ha, v4549]; norm_num [Lq761] <;> linarith [W4548]
    by_cases e4560 : k = 4560
    · subst e4560; rw [ha, v4561]; norm_num [Lq761] <;> linarith [W4560]
    by_cases e4580 : k = 4580
    · subst e4580; rw [ha, v4581]; norm_num [Lq761] <;> linarith [W4580]
    by_cases e4624 : k = 4624
    · subst e4624; rw [ha, v4625]; norm_num [Lq761] <;> linarith [W4624]
    by_cases e4632 : k = 4632
    · subst e4632; rw [ha, v4633]; norm_num [Lq761] <;> linarith [W4632]
    by_cases e4636 : k = 4636
    · subst e4636; rw [ha, v4637]; norm_num [Lq761] <;> linarith [W4636]
    by_cases e4648 : k = 4648
    · subst e4648; rw [ha, v4649]; norm_num [Lq761] <;> linarith [W4648]
    by_cases e4656 : k = 4656
    · subst e4656; rw [ha, v4657]; norm_num [Lq761] <;> linarith [W4656]
    by_cases e4672 : k = 4672
    · subst e4672; rw [ha, v4673]; norm_num [Lq761] <;> linarith [W4672]
    by_cases e4684 : k = 4684
    · subst e4684; rw [ha, v4685]; norm_num [Lq761] <;> linarith [W4684]
    by_cases e4688 : k = 4688
    · subst e4688; rw [ha, v4689]; norm_num [Lq761] <;> linarith [W4688]
    by_cases e4708 : k = 4708
    · subst e4708; rw [ha, v4709]; norm_num [Lq761] <;> linarith [W4708]
    by_cases e4716 : k = 4716
    · subst e4716; rw [ha, v4717]; norm_num [Lq761] <;> linarith [W4716]
    by_cases e4720 : k = 4720
    · subst e4720; rw [ha, v4721]; norm_num [Lq761] <;> linarith [W4720]
    by_cases e4728 : k = 4728
    · subst e4728; rw [ha, v4729]; norm_num [Lq761] <;> linarith [W4728]
    by_cases e4732 : k = 4732
    · subst e4732; rw [ha, v4733]; norm_num [Lq761] <;> linarith [W4732]
    by_cases e4776 : k = 4776
    · subst e4776; rw [ha, v4777]; norm_num [Lq761] <;> linarith [W4776]
    by_cases e4788 : k = 4788
    · subst e4788; rw [ha, v4789]; norm_num [Lq761] <;> linarith [W4788]
    by_cases e4792 : k = 4792
    · subst e4792; rw [ha, v4793]; norm_num [Lq761] <;> linarith [W4792]
    by_cases e4812 : k = 4812
    · subst e4812; rw [ha, v4813]; norm_num [Lq761] <;> linarith [W4812]
    by_cases e4816 : k = 4816
    · subst e4816; rw [ha, v4817]; norm_num [Lq761] <;> linarith [W4816]
    by_cases e4824 : k = 4824
    · subst e4824; rw [ha, v4825]; norm_num [Lq761] <;> linarith [W4824]
    by_cases e4860 : k = 4860
    · subst e4860; rw [ha, v4861]; norm_num [Lq761] <;> linarith [W4860]
    by_cases e4868 : k = 4868
    · subst e4868; rw [ha, v4869]; norm_num [Lq761] <;> linarith [W4868]
    by_cases e4876 : k = 4876
    · subst e4876; rw [ha, v4877]; norm_num [Lq761] <;> linarith [W4876]
    by_cases e4884 : k = 4884
    · subst e4884; rw [ha, v4885]; norm_num [Lq761] <;> linarith [W4884]
    by_cases e4888 : k = 4888
    · subst e4888; rw [ha, v4889]; norm_num [Lq761] <;> linarith [W4888]
    by_cases e4900 : k = 4900
    · subst e4900; rw [ha, v4901]; norm_num [Lq761] <;> linarith [W4900]
    by_cases e4904 : k = 4904
    · subst e4904; rw [ha, v4905]; norm_num [Lq761] <;> linarith [W4904]
    by_cases e4908 : k = 4908
    · subst e4908; rw [ha, v4909]; norm_num [Lq761] <;> linarith [W4908]
    by_cases e4912 : k = 4912
    · subst e4912; rw [ha, v4913]; norm_num [Lq761] <;> linarith [W4912]
    by_cases e4924 : k = 4924
    · subst e4924; rw [ha, v4925]; norm_num [Lq761] <;> linarith [W4924]
    by_cases e4956 : k = 4956
    · subst e4956; rw [ha, v4957]; norm_num [Lq761] <;> linarith [W4956]
    by_cases e4960 : k = 4960
    · subst e4960; rw [ha, v4961]; norm_num [Lq761] <;> linarith [W4960]
    by_cases e4972 : k = 4972
    · subst e4972; rw [ha, v4973]; norm_num [Lq761] <;> linarith [W4972]
    by_cases e4984 : k = 4984
    · subst e4984; rw [ha, v4985]; norm_num [Lq761] <;> linarith [W4984]
    by_cases e4992 : k = 4992
    · subst e4992; rw [ha, v4993]; norm_num [Lq761] <;> linarith [W4992]
    by_cases e5016 : k = 5016
    · subst e5016; rw [ha, v5017]; norm_num [Lq761] <;> linarith [W5016]
    by_cases e5040 : k = 5040
    · subst e5040; rw [ha, v5041]; norm_num [Lq761] <;> linarith [W5040]
    by_cases e5044 : k = 5044
    · subst e5044; rw [ha, v5045]; norm_num [Lq761] <;> linarith [W5044]
    by_cases e5084 : k = 5084
    · subst e5084; rw [ha, v5085]; norm_num [Lq761] <;> linarith [W5084]
    by_cases e5160 : k = 5160
    · subst e5160; rw [ha, v5161]; norm_num [Lq761] <;> linarith [W5160]
    by_cases e5184 : k = 5184
    · subst e5184; rw [ha, v5185]; norm_num [Lq761] <;> linarith [W5184]
    by_cases e5192 : k = 5192
    · subst e5192; rw [ha, v5193]; norm_num [Lq761] <;> linarith [W5192]
    by_cases e5212 : k = 5212
    · subst e5212; rw [ha, v5213]; norm_num [Lq761] <;> linarith [W5212]
    by_cases e5232 : k = 5232
    · subst e5232; rw [ha, v5233]; norm_num [Lq761] <;> linarith [W5232]
    by_cases e5244 : k = 5244
    · subst e5244; rw [ha, v5245]; norm_num [Lq761] <;> linarith [W5244]
    by_cases e5308 : k = 5308
    · subst e5308; rw [ha, v5309]; norm_num [Lq761] <;> linarith [W5308]
    by_cases e5316 : k = 5316
    · subst e5316; rw [ha, v5317]; norm_num [Lq761] <;> linarith [W5316]
    by_cases e5320 : k = 5320
    · subst e5320; rw [ha, v5321]; norm_num [Lq761] <;> linarith [W5320]
    by_cases e5328 : k = 5328
    · subst e5328; rw [ha, v5329]; norm_num [Lq761] <;> linarith [W5328]
    by_cases e5364 : k = 5364
    · subst e5364; rw [ha, v5365]; norm_num [Lq761] <;> linarith [W5364]
    by_cases e5388 : k = 5388
    · subst e5388; rw [ha, v5389]; norm_num [Lq761] <;> linarith [W5388]
    by_cases e5408 : k = 5408
    · subst e5408; rw [ha, v5409]; norm_num [Lq761] <;> linarith [W5408]
    by_cases e5412 : k = 5412
    · subst e5412; rw [ha, v5413]; norm_num [Lq761] <;> linarith [W5412]
    by_cases e5416 : k = 5416
    · subst e5416; rw [ha, v5417]; norm_num [Lq761] <;> linarith [W5416]
    by_cases e5444 : k = 5444
    · subst e5444; rw [ha, v5445]; norm_num [Lq761] <;> linarith [W5444]
    by_cases e5464 : k = 5464
    · subst e5464; rw [ha, v5465]; norm_num [Lq761] <;> linarith [W5464]
    by_cases e5472 : k = 5472
    · subst e5472; rw [ha, v5473]; norm_num [Lq761] <;> linarith [W5472]
    by_cases e5484 : k = 5484
    · subst e5484; rw [ha, v5485]; norm_num [Lq761] <;> linarith [W5484]
    by_cases e5512 : k = 5512
    · subst e5512; rw [ha, v5513]; norm_num [Lq761] <;> linarith [W5512]
    by_cases e5520 : k = 5520
    · subst e5520; rw [ha, v5521]; norm_num [Lq761] <;> linarith [W5520]
    by_cases e5544 : k = 5544
    · subst e5544; rw [ha, v5545]; norm_num [Lq761] <;> linarith [W5544]
    by_cases e5556 : k = 5556
    · subst e5556; rw [ha, v5557]; norm_num [Lq761] <;> linarith [W5556]
    by_cases e5568 : k = 5568
    · subst e5568; rw [ha, v5569]; norm_num [Lq761] <;> linarith [W5568]
    by_cases e5572 : k = 5572
    · subst e5572; rw [ha, v5573]; norm_num [Lq761] <;> linarith [W5572]
    by_cases e5580 : k = 5580
    · subst e5580; rw [ha, v5581]; norm_num [Lq761] <;> linarith [W5580]
    by_cases e5596 : k = 5596
    · subst e5596; rw [ha, v5597]; norm_num [Lq761] <;> linarith [W5596]
    by_cases e5616 : k = 5616
    · subst e5616; rw [ha, v5617]; norm_num [Lq761] <;> linarith [W5616]
    by_cases e5628 : k = 5628
    · subst e5628; rw [ha, v5629]; norm_num [Lq761] <;> linarith [W5628]
    by_cases e5668 : k = 5668
    · subst e5668; rw [ha, v5669]; norm_num [Lq761] <;> linarith [W5668]
    by_cases e5688 : k = 5688
    · subst e5688; rw [ha, v5689]; norm_num [Lq761] <;> linarith [W5688]
    by_cases e5700 : k = 5700
    · subst e5700; rw [ha, v5701]; norm_num [Lq761] <;> linarith [W5700]
    by_cases e5712 : k = 5712
    · subst e5712; rw [ha, v5713]; norm_num [Lq761] <;> linarith [W5712]
    by_cases e5728 : k = 5728
    · subst e5728; rw [ha, v5729]; norm_num [Lq761] <;> linarith [W5728]
    by_cases e5732 : k = 5732
    · subst e5732; rw [ha, v5733]; norm_num [Lq761] <;> linarith [W5732]
    by_cases e5736 : k = 5736
    · subst e5736; rw [ha, v5737]; norm_num [Lq761] <;> linarith [W5736]
    by_cases e5740 : k = 5740
    · subst e5740; rw [ha, v5741]; norm_num [Lq761] <;> linarith [W5740]
    by_cases e5764 : k = 5764
    · subst e5764; rw [ha, v5765]; norm_num [Lq761] <;> linarith [W5764]
    by_cases e5800 : k = 5800
    · subst e5800; rw [ha, v5801]; norm_num [Lq761] <;> linarith [W5800]
    by_cases e5820 : k = 5820
    · subst e5820; rw [ha, v5821]; norm_num [Lq761] <;> linarith [W5820]
    by_cases e5824 : k = 5824
    · subst e5824; rw [ha, v5825]; norm_num [Lq761] <;> linarith [W5824]
    by_cases e5848 : k = 5848
    · subst e5848; rw [ha, v5849]; norm_num [Lq761] <;> linarith [W5848]
    by_cases e5856 : k = 5856
    · subst e5856; rw [ha, v5857]; norm_num [Lq761] <;> linarith [W5856]
    by_cases e5860 : k = 5860
    · subst e5860; rw [ha, v5861]; norm_num [Lq761] <;> linarith [W5860]
    by_cases e5868 : k = 5868
    · subst e5868; rw [ha, v5869]; norm_num [Lq761] <;> linarith [W5868]
    by_cases e5876 : k = 5876
    · subst e5876; rw [ha, v5877]; norm_num [Lq761] <;> linarith [W5876]
    by_cases e5880 : k = 5880
    · subst e5880; rw [ha, v5881]; norm_num [Lq761] <;> linarith [W5880]
    by_cases e5916 : k = 5916
    · subst e5916; rw [ha, v5917]; norm_num [Lq761] <;> linarith [W5916]
    by_cases e5940 : k = 5940
    · subst e5940; rw [ha, v5941]; norm_num [Lq761] <;> linarith [W5940]
    by_cases e5952 : k = 5952
    · subst e5952; rw [ha, v5953]; norm_num [Lq761] <;> linarith [W5952]
    by_cases e6000 : k = 6000
    · subst e6000; rw [ha, v6001]; norm_num [Lq761] <;> linarith [W6000]
    by_cases e6024 : k = 6024
    · subst e6024; rw [ha, v6025]; norm_num [Lq761] <;> linarith [W6024]
    by_cases e6028 : k = 6028
    · subst e6028; rw [ha, v6029]; norm_num [Lq761] <;> linarith [W6028]
    by_cases e6052 : k = 6052
    · subst e6052; rw [ha, v6053]; norm_num [Lq761] <;> linarith [W6052]
    by_cases e6056 : k = 6056
    · subst e6056; rw [ha, v6057]; norm_num [Lq761] <;> linarith [W6056]
    by_cases e6064 : k = 6064
    · subst e6064; rw [ha, v6065]; norm_num [Lq761] <;> linarith [W6064]
    by_cases e6072 : k = 6072
    · subst e6072; rw [ha, v6073]; norm_num [Lq761] <;> linarith [W6072]
    by_cases e6084 : k = 6084
    · subst e6084; rw [ha, v6085]; norm_num [Lq761] <;> linarith [W6084]
    by_cases e6088 : k = 6088
    · subst e6088; rw [ha, v6089]; norm_num [Lq761] <;> linarith [W6088]
    by_cases e6124 : k = 6124
    · subst e6124; rw [ha, v6125]; norm_num [Lq761] <;> linarith [W6124]
    by_cases e6136 : k = 6136
    · subst e6136; rw [ha, v6137]; norm_num [Lq761] <;> linarith [W6136]
    by_cases e6160 : k = 6160
    · subst e6160; rw [ha, v6161]; norm_num [Lq761] <;> linarith [W6160]
    by_cases e6164 : k = 6164
    · subst e6164; rw [ha, v6165]; norm_num [Lq761] <;> linarith [W6164]
    by_cases e6172 : k = 6172
    · subst e6172; rw [ha, v6173]; norm_num [Lq761] <;> linarith [W6172]
    by_cases e6184 : k = 6184
    · subst e6184; rw [ha, v6185]; norm_num [Lq761] <;> linarith [W6184]
    by_cases e6196 : k = 6196
    · subst e6196; rw [ha, v6197]; norm_num [Lq761] <;> linarith [W6196]
    by_cases e6200 : k = 6200
    · subst e6200; rw [ha, v6201]; norm_num [Lq761] <;> linarith [W6200]
    by_cases e6204 : k = 6204
    · subst e6204; rw [ha, v6205]; norm_num [Lq761] <;> linarith [W6204]
    by_cases e6240 : k = 6240
    · subst e6240; rw [ha, v6241]; norm_num [Lq761] <;> linarith [W6240]
    by_cases e6244 : k = 6244
    · subst e6244; rw [ha, v6245]; norm_num [Lq761] <;> linarith [W6244]
    by_cases e6252 : k = 6252
    · subst e6252; rw [ha, v6253]; norm_num [Lq761] <;> linarith [W6252]
    by_cases e6256 : k = 6256
    · subst e6256; rw [ha, v6257]; norm_num [Lq761] <;> linarith [W6256]
    by_cases e6268 : k = 6268
    · subst e6268; rw [ha, v6269]; norm_num [Lq761] <;> linarith [W6268]
    by_cases e6272 : k = 6272
    · subst e6272; rw [ha, v6273]; norm_num [Lq761] <;> linarith [W6272]
    by_cases e6304 : k = 6304
    · subst e6304; rw [ha, v6305]; norm_num [Lq761] <;> linarith [W6304]
    by_cases e6308 : k = 6308
    · subst e6308; rw [ha, v6309]; norm_num [Lq761] <;> linarith [W6308]
    by_cases e6328 : k = 6328
    · subst e6328; rw [ha, v6329]; norm_num [Lq761] <;> linarith [W6328]
    by_cases e6336 : k = 6336
    · subst e6336; rw [ha, v6337]; norm_num [Lq761] <;> linarith [W6336]
    by_cases e6340 : k = 6340
    · subst e6340; rw [ha, v6341]; norm_num [Lq761] <;> linarith [W6340]
    by_cases e6352 : k = 6352
    · subst e6352; rw [ha, v6353]; norm_num [Lq761] <;> linarith [W6352]
    by_cases e6360 : k = 6360
    · subst e6360; rw [ha, v6361]; norm_num [Lq761] <;> linarith [W6360]
    by_cases e6384 : k = 6384
    · subst e6384; rw [ha, v6385]; norm_num [Lq761] <;> linarith [W6384]
    by_cases e6400 : k = 6400
    · subst e6400; rw [ha, v6401]; norm_num [Lq761] <;> linarith [W6400]
    by_cases e6436 : k = 6436
    · subst e6436; rw [ha, v6437]; norm_num [Lq761] <;> linarith [W6436]
    by_cases e6448 : k = 6448
    · subst e6448; rw [ha, v6449]; norm_num [Lq761] <;> linarith [W6448]
    by_cases e6472 : k = 6472
    · subst e6472; rw [ha, v6473]; norm_num [Lq761] <;> linarith [W6472]
    by_cases e6484 : k = 6484
    · subst e6484; rw [ha, v6485]; norm_num [Lq761] <;> linarith [W6484]
    by_cases e6504 : k = 6504
    · subst e6504; rw [ha, v6505]; norm_num [Lq761] <;> linarith [W6504]
    by_cases e6520 : k = 6520
    · subst e6520; rw [ha, v6521]; norm_num [Lq761] <;> linarith [W6520]
    by_cases e6524 : k = 6524
    · subst e6524; rw [ha, v6525]; norm_num [Lq761] <;> linarith [W6524]
    by_cases e6564 : k = 6564
    · subst e6564; rw [ha, v6565]; norm_num [Lq761] <;> linarith [W6564]
    by_cases e6568 : k = 6568
    · subst e6568; rw [ha, v6569]; norm_num [Lq761] <;> linarith [W6568]
    by_cases e6580 : k = 6580
    · subst e6580; rw [ha, v6581]; norm_num [Lq761] <;> linarith [W6580]
    by_cases e6612 : k = 6612
    · subst e6612; rw [ha, v6613]; norm_num [Lq761] <;> linarith [W6612]
    by_cases e6616 : k = 6616
    · subst e6616; rw [ha, v6617]; norm_num [Lq761] <;> linarith [W6616]
    by_cases e6624 : k = 6624
    · subst e6624; rw [ha, v6625]; norm_num [Lq761] <;> linarith [W6624]
    by_cases e6648 : k = 6648
    · subst e6648; rw [ha, v6649]; norm_num [Lq761] <;> linarith [W6648]
    by_cases e6652 : k = 6652
    · subst e6652; rw [ha, v6653]; norm_num [Lq761] <;> linarith [W6652]
    by_cases e6660 : k = 6660
    · subst e6660; rw [ha, v6661]; norm_num [Lq761] <;> linarith [W6660]
    by_cases e6724 : k = 6724
    · subst e6724; rw [ha, v6725]; norm_num [Lq761] <;> linarith [W6724]
    by_cases e6756 : k = 6756
    · subst e6756; rw [ha, v6757]; norm_num [Lq761] <;> linarith [W6756]
    by_cases e6772 : k = 6772
    · subst e6772; rw [ha, v6773]; norm_num [Lq761] <;> linarith [W6772]
    by_cases e6804 : k = 6804
    · subst e6804; rw [ha, v6805]; norm_num [Lq761] <;> linarith [W6804]
    by_cases e6828 : k = 6828
    · subst e6828; rw [ha, v6829]; norm_num [Lq761] <;> linarith [W6828]
    by_cases e6832 : k = 6832
    · subst e6832; rw [ha, v6833]; norm_num [Lq761] <;> linarith [W6832]
    by_cases e6884 : k = 6884
    · subst e6884; rw [ha, v6885]; norm_num [Lq761] <;> linarith [W6884]
    by_cases e6888 : k = 6888
    · subst e6888; rw [ha, v6889]; norm_num [Lq761] <;> linarith [W6888]
    by_cases e6892 : k = 6892
    · subst e6892; rw [ha, v6893]; norm_num [Lq761] <;> linarith [W6892]
    by_cases e6920 : k = 6920
    · subst e6920; rw [ha, v6921]; norm_num [Lq761] <;> linarith [W6920]
    by_cases e6956 : k = 6956
    · subst e6956; rw [ha, v6957]; norm_num [Lq761] <;> linarith [W6956]
    by_cases e6960 : k = 6960
    · subst e6960; rw [ha, v6961]; norm_num [Lq761] <;> linarith [W6960]
    by_cases e6976 : k = 6976
    · subst e6976; rw [ha, v6977]; norm_num [Lq761] <;> linarith [W6976]
    by_cases e6988 : k = 6988
    · subst e6988; rw [ha, v6989]; norm_num [Lq761] <;> linarith [W6988]
    by_cases e7000 : k = 7000
    · subst e7000; rw [ha, v7001]; norm_num [Lq761] <;> linarith [W7000]
    by_cases e7012 : k = 7012
    · subst e7012; rw [ha, v7013]; norm_num [Lq761] <;> linarith [W7012]
    by_cases e7032 : k = 7032
    · subst e7032; rw [ha, v7033]; norm_num [Lq761] <;> linarith [W7032]
    by_cases e7044 : k = 7044
    · subst e7044; rw [ha, v7045]; norm_num [Lq761] <;> linarith [W7044]
    by_cases e7056 : k = 7056
    · subst e7056; rw [ha, v7057]; norm_num [Lq761] <;> linarith [W7056]
    by_cases e7064 : k = 7064
    · subst e7064; rw [ha, v7065]; norm_num [Lq761] <;> linarith [W7064]
    by_cases e7068 : k = 7068
    · subst e7068; rw [ha, v7069]; norm_num [Lq761] <;> linarith [W7068]
    by_cases e7080 : k = 7080
    · subst e7080; rw [ha, v7081]; norm_num [Lq761] <;> linarith [W7080]
    by_cases e7084 : k = 7084
    · subst e7084; rw [ha, v7085]; norm_num [Lq761] <;> linarith [W7084]
    by_cases e7104 : k = 7104
    · subst e7104; rw [ha, v7105]; norm_num [Lq761] <;> linarith [W7104]
    by_cases e7108 : k = 7108
    · subst e7108; rw [ha, v7109]; norm_num [Lq761] <;> linarith [W7108]
    by_cases e7120 : k = 7120
    · subst e7120; rw [ha, v7121]; norm_num [Lq761] <;> linarith [W7120]
    by_cases e7140 : k = 7140
    · subst e7140; rw [ha, v7141]; norm_num [Lq761] <;> linarith [W7140]
    by_cases e7144 : k = 7144
    · subst e7144; rw [ha, v7145]; norm_num [Lq761] <;> linarith [W7144]
    by_cases e7164 : k = 7164
    · subst e7164; rw [ha, v7165]; norm_num [Lq761] <;> linarith [W7164]
    by_cases e7172 : k = 7172
    · subst e7172; rw [ha, v7173]; norm_num [Lq761] <;> linarith [W7172]
    by_cases e7176 : k = 7176
    · subst e7176; rw [ha, v7177]; norm_num [Lq761] <;> linarith [W7176]
    by_cases e7228 : k = 7228
    · subst e7228; rw [ha, v7229]; norm_num [Lq761] <;> linarith [W7228]
    by_cases e7288 : k = 7288
    · subst e7288; rw [ha, v7289]; norm_num [Lq761] <;> linarith [W7288]
    by_cases e7300 : k = 7300
    · subst e7300; rw [ha, v7301]; norm_num [Lq761] <;> linarith [W7300]
    by_cases e7324 : k = 7324
    · subst e7324; rw [ha, v7325]; norm_num [Lq761] <;> linarith [W7324]
    by_cases e7344 : k = 7344
    · subst e7344; rw [ha, v7345]; norm_num [Lq761] <;> linarith [W7344]
    by_cases e7348 : k = 7348
    · subst e7348; rw [ha, v7349]; norm_num [Lq761] <;> linarith [W7348]
    by_cases e7368 : k = 7368
    · subst e7368; rw [ha, v7369]; norm_num [Lq761] <;> linarith [W7368]
    by_cases e7372 : k = 7372
    · subst e7372; rw [ha, v7373]; norm_num [Lq761] <;> linarith [W7372]
    by_cases e7380 : k = 7380
    · subst e7380; rw [ha, v7381]; norm_num [Lq761] <;> linarith [W7380]
    by_cases e7388 : k = 7388
    · subst e7388; rw [ha, v7389]; norm_num [Lq761] <;> linarith [W7388]
    by_cases e7392 : k = 7392
    · subst e7392; rw [ha, v7393]; norm_num [Lq761] <;> linarith [W7392]
    by_cases e7420 : k = 7420
    · subst e7420; rw [ha, v7421]; norm_num [Lq761] <;> linarith [W7420]
    by_cases e7432 : k = 7432
    · subst e7432; rw [ha, v7433]; norm_num [Lq761] <;> linarith [W7432]
    by_cases e7444 : k = 7444
    · subst e7444; rw [ha, v7445]; norm_num [Lq761] <;> linarith [W7444]
    by_cases e7460 : k = 7460
    · subst e7460; rw [ha, v7461]; norm_num [Lq761] <;> linarith [W7460]
    by_cases e7464 : k = 7464
    · subst e7464; rw [ha, v7465]; norm_num [Lq761] <;> linarith [W7464]
    by_cases e7500 : k = 7500
    · subst e7500; rw [ha, v7501]; norm_num [Lq761] <;> linarith [W7500]
    by_cases e7540 : k = 7540
    · subst e7540; rw [ha, v7541]; norm_num [Lq761] <;> linarith [W7540]
    by_cases e7560 : k = 7560
    · subst e7560; rw [ha, v7561]; norm_num [Lq761] <;> linarith [W7560]
    by_cases e7564 : k = 7564
    · subst e7564; rw [ha, v7565]; norm_num [Lq761] <;> linarith [W7564]
    by_cases e7568 : k = 7568
    · subst e7568; rw [ha, v7569]; norm_num [Lq761] <;> linarith [W7568]
    by_cases e7576 : k = 7576
    · subst e7576; rw [ha, v7577]; norm_num [Lq761] <;> linarith [W7576]
    by_cases e7588 : k = 7588
    · subst e7588; rw [ha, v7589]; norm_num [Lq761] <;> linarith [W7588]
    by_cases e7620 : k = 7620
    · subst e7620; rw [ha, v7621]; norm_num [Lq761] <;> linarith [W7620]
    by_cases e7632 : k = 7632
    · subst e7632; rw [ha, v7633]; norm_num [Lq761] <;> linarith [W7632]
    by_cases e7648 : k = 7648
    · subst e7648; rw [ha, v7649]; norm_num [Lq761] <;> linarith [W7648]
    by_cases e7676 : k = 7676
    · subst e7676; rw [ha, v7677]; norm_num [Lq761] <;> linarith [W7676]
    by_cases e7680 : k = 7680
    · subst e7680; rw [ha, v7681]; norm_num [Lq761] <;> linarith [W7680]
    by_cases e7684 : k = 7684
    · subst e7684; rw [ha, v7685]; norm_num [Lq761] <;> linarith [W7684]
    by_cases e7716 : k = 7716
    · subst e7716; rw [ha, v7717]; norm_num [Lq761] <;> linarith [W7716]
    by_cases e7740 : k = 7740
    · subst e7740; rw [ha, v7741]; norm_num [Lq761] <;> linarith [W7740]
    by_cases e7752 : k = 7752
    · subst e7752; rw [ha, v7753]; norm_num [Lq761] <;> linarith [W7752]
    by_cases e7756 : k = 7756
    · subst e7756; rw [ha, v7757]; norm_num [Lq761] <;> linarith [W7756]
    by_cases e7764 : k = 7764
    · subst e7764; rw [ha, v7765]; norm_num [Lq761] <;> linarith [W7764]
    by_cases e7792 : k = 7792
    · subst e7792; rw [ha, v7793]; norm_num [Lq761] <;> linarith [W7792]
    have eL : Lq761 k = 0 := by simp [Lq761, e0, e4, e8, e12, e16, e24, e28, e36, e40, e44, e48, e52, e60, e64, e72, e80, e84, e88, e96, e100, e108, e112, e116, e120, e124, e136, e144, e148, e152, e156, e168, e172, e180, e184, e192, e196, e204, e220, e224, e228, e232, e240, e244, e256, e260, e264, e268, e276, e280, e288, e292, e304, e312, e316, e336, e352, e360, e364, e368, e372, e388, e404, e424, e444, e448, e460, e492, e528, e532, e548, e556, e568, e584, e592, e612, e616, e624, e628, e640, e656, e660, e676, e708, e728, e732, e744, e756, e792, e800, e808, e832, e844, e856, e864, e876, e880, e900, e928, e940, e948, e952, e960, e964, e984, e1012, e1020, e1024, e1032, e1052, e1060, e1068, e1116, e1124, e1128, e1156, e1164, e1180, e1188, e1192, e1200, e1204, e1228, e1288, e1304, e1320, e1340, e1344, e1368, e1372, e1380, e1452, e1464, e1480, e1516, e1520, e1524, e1548, e1556, e1612, e1620, e1624, e1648, e1664, e1668, e1692, e1696, e1708, e1716, e1736, e1740, e1744, e1768, e1772, e1824, e1848, e1852, e1860, e1884, e1888, e1900, e1912, e1920, e1936, e1972, e1984, e1992, e1996, e2004, e2008, e2016, e2024, e2044, e2052, e2056, e2068, e2088, e2096, e2104, e2116, e2128, e2136, e2152, e2164, e2168, e2172, e2196, e2204, e2208, e2212, e2224, e2248, e2256, e2272, e2284, e2308, e2328, e2348, e2356, e2384, e2392, e2404, e2420, e2436, e2476, e2508, e2544, e2548, e2556, e2560, e2580, e2592, e2604, e2616, e2636, e2656, e2668, e2676, e2688, e2700, e2704, e2728, e2752, e2776, e2796, e2800, e2836, e2884, e2924, e2968, e2988, e2996, e3004, e3028, e3036, e3076, e3088, e3108, e3120, e3124, e3132, e3140, e3168, e3180, e3184, e3216, e3220, e3232, e3256, e3264, e3292, e3312, e3328, e3364, e3372, e3392, e3432, e3444, e3448, e3460, e3468, e3480, e3484, e3496, e3504, e3532, e3540, e3572, e3576, e3580, e3592, e3608, e3612, e3624, e3680, e3696, e3700, e3724, e3732, e3760, e3788, e3792, e3796, e3808, e3820, e3832, e3844, e3852, e3864, e3868, e3880, e3892, e3896, e3968, e3976, e3984, e3988, e4020, e4104, e4112, e4128, e4132, e4140, e4144, e4156, e4204, e4224, e4240, e4264, e4272, e4292, e4296, e4320, e4324, e4328, e4336, e4360, e4364, e4368, e4372, e4396, e4408, e4420, e4468, e4488, e4492, e4516, e4536, e4544, e4548, e4560, e4580, e4624, e4632, e4636, e4648, e4656, e4672, e4684, e4688, e4708, e4716, e4720, e4728, e4732, e4776, e4788, e4792, e4812, e4816, e4824, e4860, e4868, e4876, e4884, e4888, e4900, e4904, e4908, e4912, e4924, e4956, e4960, e4972, e4984, e4992, e5016, e5040, e5044, e5084, e5160, e5184, e5192, e5212, e5232, e5244, e5308, e5316, e5320, e5328, e5364, e5388, e5408, e5412, e5416, e5444, e5464, e5472, e5484, e5512, e5520, e5544, e5556, e5568, e5572, e5580, e5596, e5616, e5628, e5668, e5688, e5700, e5712, e5728, e5732, e5736, e5740, e5764, e5800, e5820, e5824, e5848, e5856, e5860, e5868, e5876, e5880, e5916, e5940, e5952, e6000, e6024, e6028, e6052, e6056, e6064, e6072, e6084, e6088, e6124, e6136, e6160, e6164, e6172, e6184, e6196, e6200, e6204, e6240, e6244, e6252, e6256, e6268, e6272, e6304, e6308, e6328, e6336, e6340, e6352, e6360, e6384, e6400, e6436, e6448, e6472, e6484, e6504, e6520, e6524, e6564, e6568, e6580, e6612, e6616, e6624, e6648, e6652, e6660, e6724, e6756, e6772, e6804, e6828, e6832, e6884, e6888, e6892, e6920, e6956, e6960, e6976, e6988, e7000, e7012, e7032, e7044, e7056, e7064, e7068, e7080, e7084, e7104, e7108, e7120, e7140, e7144, e7164, e7172, e7176, e7228, e7288, e7300, e7324, e7344, e7348, e7368, e7372, e7380, e7388, e7392, e7420, e7432, e7444, e7460, e7464, e7500, e7540, e7560, e7564, e7568, e7576, e7588, e7620, e7632, e7648, e7676, e7680, e7684, e7716, e7740, e7752, e7756, e7764, e7792]
    rw [eL]; push_cast
    refine mul_nonneg ?_ (hw0 k)
    rw [ha]
    exact_mod_cast cn761 (k + 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hs : ∑ k ∈ Finset.range 7799, ((Lq761 k : ℚ) : ℝ) = ((((7178277777 / 1000000 : ℚ) : ℚ) : ℚ) : ℝ) := by
    rw [← Rat.cast_sum, Lsum761]
  have hS : (((((7178277777 / 1000000 : ℚ) : ℚ) : ℚ) : ℝ)) = (7178277777 / 1000000 : ℝ) := by norm_num
  have := Finset.sum_le_sum hterm
  rw [hs, hS] at this
  show (3000 : ℝ) ≤ ∑ k ∈ Finset.range 7799, a k * w k
  linarith

theorem tail761 (c : ℝ) (h : (29 / 20000 : ℝ) ≤ c) :
    (4 / (c ^ 3 * ((((7799 : ℕ) : ℝ)) + 1))) * Real.exp (-c) ^ (7799 + 1) * (1 - Real.exp (-c))⁻¹ < 3000 := by
  have hc0 : (0 : ℝ) < (29 / 20000 : ℝ) := by norm_num
  have hc : 0 < c := lt_of_lt_of_le hc0 h
  have hr : Real.exp (-c) ≤ 1 / (1 + (29 / 20000 : ℝ) + (29 / 20000 : ℝ) ^ 2 / 2) :=
    le_trans (Real.exp_le_exp.2 (by linarith)) (expneg_le_quad _ hc0.le)
  have hpos : (0 : ℝ) < 1 - 1 / (1 + (29 / 20000 : ℝ) + (29 / 20000 : ℝ) ^ 2 / 2) := by norm_num
  have h1 : 1 - 1 / (1 + (29 / 20000 : ℝ) + (29 / 20000 : ℝ) ^ 2 / 2) ≤ 1 - Real.exp (-c) := by linarith
  have hC : 4 / (c ^ 3 * ((((7799 : ℕ) : ℝ)) + 1)) ≤ 4 / ((29 / 20000 : ℝ) ^ 3 * ((((7799 : ℕ) : ℝ)) + 1)) := by
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    gcongr
  have hE : 0 ≤ Real.exp (-c) := (Real.exp_pos _).le
  have hP : Real.exp (-c) ^ (7799 + 1) ≤ (1 / (1 + (29 / 20000 : ℝ) + (29 / 20000 : ℝ) ^ 2 / 2)) ^ (7799 + 1) :=
    pow_le_pow_left₀ hE hr _
  have hI : (1 - Real.exp (-c))⁻¹ ≤ (1 - 1 / (1 + (29 / 20000 : ℝ) + (29 / 20000 : ℝ) ^ 2 / 2))⁻¹ := inv_anti₀ hpos h1
  have hI0 : 0 ≤ (1 - Real.exp (-c))⁻¹ := inv_nonneg.2 (by linarith)
  refine lt_of_le_of_lt (mul_le_mul (mul_le_mul hC hP (by positivity) (by positivity)) hI hI0 (by positivity)) ?_
  rw [show (7799 + 1 : ℕ) = 78 * 100 from rfl, pow_mul]
  norm_num

theorem cb761 : (1459553 / 1000000000 : ℝ) ≤ (2 * Real.pi / Real.sqrt 18531872) ∧ (2 * Real.pi / Real.sqrt 18531872) ≤ (291911 / 200000000 : ℝ) := by
  have hs1 : (2152433 / 500 : ℝ) ≤ Real.sqrt 18531872 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hs2 : Real.sqrt 18531872 ≤ (4304867 / 1000 : ℝ) := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hp1 := Real.pi_gt_d6
  have hp2 := Real.pi_lt_d6
  have hs0 : 0 < Real.sqrt 18531872 := by positivity
  constructor
  · rw [le_div_iff₀ hs0]; nlinarith
  · rw [div_le_iff₀ hs0]; nlinarith

/-- **E761 BRIDGE** (y² = x³ − 761²x, root number +1): a meromorphic continuation L of the Hasse-Weil L-series,
    an entire completed Λ = G · L with G analytic and nonzero at 1, the functional equation Λ(2 − s) = Λ(s),
    and Λ''(1) ≠ 0 (Λ''(1) = 2 ∫_(1,∞) log² t · F t ≥ 6000, kernel-checked head + tail certificate). -/
theorem E761_bridge : ∃ L Λ G : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation (EnT41.EnQ 761).toAffine L ∧
    AnalyticAt ℂ L 1 ∧ AnalyticAt ℂ G 1 ∧ G 1 ≠ 0 ∧ (∀ s, Λ s = G s * L s) ∧ AnalyticAt ℂ Λ 1 ∧
    (∀ s, Λ (2 - s) = Λ s) ∧ iteratedDeriv 2 Λ 1 ≠ 0 := by
  obtain ⟨Fr, M, κ, c, d, Gr, hMv, hcv, hM, hκ, hc, hd, hcont, hFE, hdec, hser, hGr, hGr0, hmatch⟩ :=
    E761_package_c
  obtain ⟨P, Gp, F, hfg, h0, hg, hk, he, hGp, hGp0, hm, hF, hcF, hFEF, hserF⟩ :=
    plus_pair_of_scaled_kernel Fr M κ c hM hκ (fun k => (((EnT41.EnQ 761).LFunction (k + 1) : ℤ) : ℝ))
      (EnT41.EnQ 761).toAffine.LSeries Gr hcont hFE hd hdec hser hGr hGr0 hmatch
  have hΛ : Differentiable ℂ P.Λ := fun s => P.differentiableAt_Λ (Or.inr h0) (Or.inr hg)
  obtain ⟨L, G, hL, hL1, hGa, hG1, hΛGL⟩ := split_LG (EnT41.EnQ 761) P.Λ Gp hΛ hGp (hGp0 1 (by norm_num))
    (fun s hs => hGp0 s (by linarith)) hm
  refine ⟨L, P.Λ, G, hL, hL1, hGa, hG1, hΛGL, hΛ.analyticAt 1, plus_FE P hfg h0 hg hk he, ?_⟩
  obtain ⟨hint, hd2⟩ := iteratedDeriv_two_Λ P h0 hg F hF hcF
  rw [hd2, logsq_half F hFEF hint]
  have hM0 : M = 18531872 := by rw [hMv]; norm_num
  have hcc : c = 2 * Real.pi / Real.sqrt 18531872 := by rw [hcv, hM0]
  obtain ⟨hc1, hc2⟩ := cb761
  rw [← hcc] at hc1 hc2
  have ha : ∀ k : ℕ, |(((EnT41.EnQ 761).LFunction (k + 1) : ℤ) : ℝ)| ≤ ((k : ℝ) + 1) ^ 2 := by
    intro k
    have h := E761_abs_le_sq (k + 1)
    have h' : |(((EnT41.EnQ 761).LFunction (k + 1) : ℤ) : ℝ)| ≤ (((k + 1 : ℕ) : ℤ) : ℝ) ^ 2 := by exact_mod_cast h
    simpa using h'
  have hpos := logsq_pos_of_cert F (fun k => (((EnT41.EnQ 761).LFunction (k + 1) : ℤ) : ℝ)) c hc ha
    (fun t ht => hserF t (by linarith)) 7799 3000 (head761 c hc1 hc2) (tail761 c (by linarith))
  have h2 : (0 : ℝ) < 2 * ∫ t in Ioi (1 : ℝ), Real.log t ^ 2 * F t := by linarith
  exact_mod_cast h2.ne'

end B761

#print axioms B761.head761
#print axioms B761.tail761
#print axioms B761.E761_bridge
