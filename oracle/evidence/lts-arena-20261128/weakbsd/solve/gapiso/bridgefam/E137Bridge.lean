import E41Analytic
/-! E41 BRIDGE, analytic core (sign +1): the E41 analytic package with its constants exposed and its normalizer
nonvanishing on Re s > 0; the sign-PLUS self-dual weight-2 pair; Λ entire with Λ(2 - s) = Λ(s);
Λ''(1) = 2 ∫_(1,∞) log² t · F t; and the meromorphic L / analytic G split Λ = G · L. -/
set_option maxHeartbeats 4000000
open HurwitzZeta Filter Asymptotics MeasureTheory Set
open scoped Topology

namespace B137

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

/-- |a_m(E_137)| ≤ m² (twist of 32a by the Jacobi symbol mod 137); copy of E41_abs_le_sq. -/
theorem E137_abs_le_sq (m : ℕ) : |(EnT41.EnQ 137).LFunction m| ≤ (m : ℤ) ^ 2 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  haveI : Fact (Nat.Prime 137) := ⟨by norm_num⟩
  have h := EnT41.En_coeff_match_chi 137 (by norm_num) m hm.ne'
  rw [EnT41.χn_eq_jacobiSym 137 m] at h
  change |(EnT41.EnQ 137).LFunction m| ≤ (m : ℤ) ^ 2
  rw [h, abs_mul]
  have hχ : |jacobiSym (m : ℤ) 137| ≤ 1 := by
    rcases jacobiSym.trichotomy (m : ℤ) 137 with h | h | h <;> simp [h]
  have := E32_abs_le_sq m
  calc |jacobiSym (m : ℤ) 137| * |E32Q.LFunction m| ≤ 1 * |E32Q.LFunction m| :=
        mul_le_mul_of_nonneg_right hχ (abs_nonneg _)
    _ ≤ (m : ℤ) ^ 2 := by linarith

/-- The E137 package, constants exposed: M = 2·548², c = 2π/√M. -/
theorem E137_package_c : ∃ (Fr : ℝ → ℝ) (M κ c d : ℝ) (Gr : ℂ → ℂ),
      M = 2 * ((4 * 137 : ℕ) : ℝ) ^ 2 ∧ c = 2 * Real.pi / Real.sqrt M ∧
      0 < M ∧ κ ≠ 0 ∧ 0 < c ∧ 0 < d ∧ ContinuousOn Fr (Set.Ioi 0) ∧
      (∀ x : ℝ, 0 < x → Fr (1 / x) = (M * x ^ 2) * Fr (M * x)) ∧
      ((fun x => Fr x) =O[atTop] (fun x => Real.exp (-d * x))) ∧
      (∀ x : ℝ, 0 < x → Fr x = κ * ∑' k : ℕ, (((EnT41.EnQ 137).LFunction (k + 1) : ℤ) : ℝ) *
        Real.exp (-(c / Real.sqrt M * (k + 1) * x))) ∧
      Differentiable ℂ Gr ∧ (∀ s : ℂ, 0 < s.re → Gr s ≠ 0) ∧
      (∀ s : ℂ, 3 / 2 < s.re → mellin (fun x => (Fr x : ℂ)) s * Gr s = (EnT41.EnQ 137).toAffine.LSeries s) := by
  haveI : Fact (Nat.Prime 137) := ⟨by norm_num⟩
  have hW : ∀ m : ℕ, m ≠ 0 → (EnT41.EnQ 137).LFunction m = jacobiSym (m : ℤ) 137 * E32Q.LFunction m := by
    intro m hm
    rw [← EnT41.χn_eq_jacobiSym 137 m]
    exact EnT41.En_coeff_match_chi 137 (by norm_num) m hm
  have hE : ∀ m : ℕ, E32Q.LFunction m = hcE m := fun m => E32_LFunction_eq_hc m
  exact package_c 137 ⟨by norm_num, by norm_num⟩ (EnT41.EnQ 137) E32Q hW hE E137_abs_le_sq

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

end B137

#print axioms B137.E137_package_c
#print axioms B137.plus_pair_of_scaled_kernel
#print axioms B137.iteratedDeriv_two_Λ
#print axioms B137.logsq_half
#print axioms B137.split_LG

/-! ### The second-moment weights w2(b) = ∫_(1,∞) log² t · e^{-bt}: integrability, upper and lower bounds. -/
namespace B137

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

end B137

#print axioms B137.w2_U
#print axioms B137.w2_L
#print axioms B137.logsq_pos_of_cert

/-! ### E137 numeric certificate: Λ''(1)/2 = ∫_(1,∞) log² t · F t ≥ 400 > 0 (head K = 1099, staircase w(0) ≥ 1999,
closed-form tail < 400). Coefficients a_m = (m/137)·a_m(32a) checked by `decide +kernel`. -/
set_option maxRecDepth 400000
set_option synthInstance.maxSize 1000000
set_option synthInstance.maxHeartbeats 0
namespace B137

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

def chiT137 : List ℤ := [0, 1, 1, -1, 1, -1, -1, 1, 1, 1, -1, 1, -1, -1, 1, 1, 1, 1, 1, 1, -1, -1, 1, -1, -1, 1, -1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, 1, 1, 1, -1, -1, -1, -1, 1, -1, -1, -1, -1, 1, 1, -1, -1, -1, -1, -1, 1, -1, -1, 1, 1, 1, -1, 1, 1, 1, -1, -1, 1, 1, -1, -1, 1, 1, 1, -1, 1, 1, 1, -1, -1, 1, -1, -1, -1, -1, -1, 1, 1, -1, -1, -1, -1, 1, -1, -1, -1, -1, 1, 1, 1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, -1, 1, -1, -1, 1, -1, -1, 1, 1, 1, 1, 1, 1, -1, -1, 1, -1, 1, 1, 1, -1, -1, 1, -1, 1, 1]
def chi137 (m : ℕ) : ℤ := chiT137.getD (m % 137) 0
def cF137 (m : ℕ) : ℤ := chi137 m * hcS m (Nat.sqrt m)

theorem jac137 (m : ℕ) : jacobiSym (m : ℤ) 137 = chi137 m := by
  rw [jacobiSym.mod_left]
  have e : ((m : ℤ) % ((137 : ℕ) : ℤ)) = ((m % 137 : ℕ) : ℤ) := by omega
  have e2 : chi137 m = chi137 (m % 137) := by simp only [chi137, Nat.mod_mod]
  rw [e, e2]
  have hr := Nat.mod_lt m (by norm_num : 137 > 0)
  generalize m % 137 = r at hr ⊢
  interval_cases r <;> norm_num [chi137, chiT137]

theorem aval137 (m : ℕ) (hm : m ≠ 0) : (EnT41.EnQ 137).LFunction m = cF137 m := by
  haveI : Fact (Nat.Prime 137) := ⟨by norm_num⟩
  have h : (EnT41.EnQ 137).LFunction m = jacobiSym (m : ℤ) 137 * E32Q.LFunction m := by
    rw [← EnT41.χn_eq_jacobiSym 137 m]
    exact EnT41.En_coeff_match_chi 137 (by norm_num) m hm
  rw [h, E32_LFunction_eq_hc, jac137, hc_fast, hcF_eq_hcS]
  rfl

theorem cv137_1 : cF137 1 = 1 := by decide +kernel
theorem cv137_9 : cF137 9 = -3 := by decide +kernel
theorem cv137_13 : cF137 13 = -6 := by decide +kernel
theorem cv137_25 : cF137 25 = -1 := by decide +kernel
theorem cv137_37 : cF137 37 = -2 := by decide +kernel
theorem cv137_41 : cF137 41 = -10 := by decide +kernel
theorem cv137_45 : cF137 45 = -6 := by decide +kernel
theorem cv137_49 : cF137 49 = -7 := by decide +kernel
theorem cv137_53 : cF137 53 = -14 := by decide +kernel
theorem cv137_61 : cF137 61 = -10 := by decide +kernel
theorem cv137_65 : cF137 65 = -12 := by decide +kernel
theorem cv137_73 : cF137 73 = -6 := by decide +kernel
theorem cv137_89 : cF137 89 = -10 := by decide +kernel
theorem cv137_97 : cF137 97 = -18 := by decide +kernel
theorem cv137_101 : cF137 101 = -2 := by decide +kernel
theorem cv137_121 : cF137 121 = -11 := by decide +kernel
theorem cv137_125 : cF137 125 = -12 := by decide +kernel
theorem cv137_149 : cF137 149 = -14 := by decide +kernel
theorem cv137_153 : cF137 153 = -6 := by decide +kernel
theorem cv137_157 : cF137 157 = -22 := by decide +kernel
theorem cv137_173 : cF137 173 = -26 := by decide +kernel
theorem cv137_181 : cF137 181 = -18 := by decide +kernel
theorem cv137_185 : cF137 185 = -4 := by decide +kernel
theorem cv137_193 : cF137 193 = -14 := by decide +kernel
theorem cv137_197 : cF137 197 = -2 := by decide +kernel
theorem cv137_205 : cF137 205 = -20 := by decide +kernel
theorem cv137_221 : cF137 221 = -12 := by decide +kernel
theorem cv137_229 : cF137 229 = -30 := by decide +kernel
theorem cv137_233 : cF137 233 = -26 := by decide +kernel
theorem cv137_245 : cF137 245 = -14 := by decide +kernel
theorem cv137_261 : cF137 261 = -30 := by decide +kernel
theorem cv137_265 : cF137 265 = -28 := by decide +kernel
theorem cv137_289 : cF137 289 = -13 := by decide +kernel
theorem cv137_293 : cF137 293 = -34 := by decide +kernel
theorem cv137_305 : cF137 305 = -20 := by decide +kernel
theorem cv137_317 : cF137 317 = -22 := by decide +kernel
theorem cv137_353 : cF137 353 = -34 := by decide +kernel
theorem cv137_361 : cF137 361 = -19 := by decide +kernel
theorem cv137_365 : cF137 365 = -12 := by decide +kernel
theorem cv137_377 : cF137 377 = -60 := by decide +kernel
theorem cv137_389 : cF137 389 = -34 := by decide +kernel
theorem cv137_401 : cF137 401 = -2 := by decide +kernel
theorem cv137_409 : cF137 409 = -6 := by decide +kernel
theorem cv137_421 : cF137 421 = -30 := by decide +kernel
theorem cv137_425 : cF137 425 = -2 := by decide +kernel
theorem cv137_445 : cF137 445 = -20 := by decide +kernel
theorem cv137_449 : cF137 449 = -14 := by decide +kernel
theorem cv137_457 : cF137 457 = -42 := by decide +kernel
theorem cv137_485 : cF137 485 = -36 := by decide +kernel
theorem cv137_505 : cF137 505 = -4 := by decide +kernel
theorem cv137_509 : cF137 509 = -10 := by decide +kernel
theorem cv137_529 : cF137 529 = -23 := by decide +kernel
theorem cv137_541 : cF137 541 = -42 := by decide +kernel
theorem cv137_569 : cF137 569 = -26 := by decide +kernel
theorem cv137_577 : cF137 577 = -2 := by decide +kernel
theorem cv137_601 : cF137 601 = -10 := by decide +kernel
theorem cv137_605 : cF137 605 = -22 := by decide +kernel
theorem cv137_613 : cF137 613 = -34 := by decide +kernel
theorem cv137_617 : cF137 617 = -38 := by decide +kernel
theorem cv137_625 : cF137 625 = -19 := by decide +kernel
theorem cv137_629 : cF137 629 = -4 := by decide +kernel
theorem cv137_653 : cF137 653 = -26 := by decide +kernel
theorem cv137_677 : cF137 677 = -2 := by decide +kernel
theorem cv137_697 : cF137 697 = -20 := by decide +kernel
theorem cv137_701 : cF137 701 = -10 := by decide +kernel
theorem cv137_709 : cF137 709 = -30 := by decide +kernel
theorem cv137_725 : cF137 725 = -10 := by decide +kernel
theorem cv137_729 : cF137 729 = -27 := by decide +kernel
theorem cv137_733 : cF137 733 = -54 := by decide +kernel
theorem cv137_745 : cF137 745 = -28 := by decide +kernel
theorem cv137_757 : cF137 757 = -18 := by decide +kernel
theorem cv137_761 : cF137 761 = -38 := by decide +kernel
theorem cv137_765 : cF137 765 = -12 := by decide +kernel
theorem cv137_769 : cF137 769 = -50 := by decide +kernel
theorem cv137_773 : cF137 773 = -34 := by decide +kernel
theorem cv137_785 : cF137 785 = -44 := by decide +kernel
theorem cv137_809 : cF137 809 = -10 := by decide +kernel
theorem cv137_821 : cF137 821 = -50 := by decide +kernel
theorem cv137_833 : cF137 833 = -14 := by decide +kernel
theorem cv137_853 : cF137 853 = -46 := by decide +kernel
theorem cv137_857 : cF137 857 = -58 := by decide +kernel
theorem cv137_865 : cF137 865 = -52 := by decide +kernel
theorem cv137_901 : cF137 901 = -28 := by decide +kernel
theorem cv137_905 : cF137 905 = -36 := by decide +kernel
theorem cv137_929 : cF137 929 = -46 := by decide +kernel
theorem cv137_937 : cF137 937 = -38 := by decide +kernel
theorem cv137_941 : cF137 941 = -58 := by decide +kernel
theorem cv137_953 : cF137 953 = -26 := by decide +kernel
theorem cv137_961 : cF137 961 = -31 := by decide +kernel
theorem cv137_965 : cF137 965 = -28 := by decide +kernel
theorem cv137_977 : cF137 977 = -62 := by decide +kernel
theorem cv137_981 : cF137 981 = -18 := by decide +kernel
theorem cv137_985 : cF137 985 = -4 := by decide +kernel
theorem cv137_1009 : cF137 1009 = -30 := by decide +kernel
theorem cv137_1013 : cF137 1013 = -46 := by decide +kernel
theorem cv137_1017 : cF137 1017 = -42 := by decide +kernel
theorem cv137_1021 : cF137 1021 = -22 := by decide +kernel
theorem cv137_1033 : cF137 1033 = -6 := by decide +kernel
theorem cv137_1037 : cF137 1037 = -20 := by decide +kernel
theorem cv137_1049 : cF137 1049 = -10 := by decide +kernel
theorem cv137_1053 : cF137 1053 = -54 := by decide +kernel
theorem cv137_1061 : cF137 1061 = -62 := by decide +kernel
theorem cv137_1073 : cF137 1073 = -20 := by decide +kernel
theorem cv137 : cF137 1 = 1 ∧ cF137 9 = -3 ∧ cF137 13 = -6 ∧ cF137 25 = -1 ∧ cF137 37 = -2 ∧ cF137 41 = -10 ∧ cF137 45 = -6 ∧ cF137 49 = -7 ∧ cF137 53 = -14 ∧ cF137 61 = -10 ∧ cF137 65 = -12 ∧ cF137 73 = -6 ∧ cF137 89 = -10 ∧ cF137 97 = -18 ∧ cF137 101 = -2 ∧ cF137 121 = -11 ∧ cF137 125 = -12 ∧ cF137 149 = -14 ∧ cF137 153 = -6 ∧ cF137 157 = -22 ∧ cF137 173 = -26 ∧ cF137 181 = -18 ∧ cF137 185 = -4 ∧ cF137 193 = -14 ∧ cF137 197 = -2 ∧ cF137 205 = -20 ∧ cF137 221 = -12 ∧ cF137 229 = -30 ∧ cF137 233 = -26 ∧ cF137 245 = -14 ∧ cF137 261 = -30 ∧ cF137 265 = -28 ∧ cF137 289 = -13 ∧ cF137 293 = -34 ∧ cF137 305 = -20 ∧ cF137 317 = -22 ∧ cF137 353 = -34 ∧ cF137 361 = -19 ∧ cF137 365 = -12 ∧ cF137 377 = -60 ∧ cF137 389 = -34 ∧ cF137 401 = -2 ∧ cF137 409 = -6 ∧ cF137 421 = -30 ∧ cF137 425 = -2 ∧ cF137 445 = -20 ∧ cF137 449 = -14 ∧ cF137 457 = -42 ∧ cF137 485 = -36 ∧ cF137 505 = -4 ∧ cF137 509 = -10 ∧ cF137 529 = -23 ∧ cF137 541 = -42 ∧ cF137 569 = -26 ∧ cF137 577 = -2 ∧ cF137 601 = -10 ∧ cF137 605 = -22 ∧ cF137 613 = -34 ∧ cF137 617 = -38 ∧ cF137 625 = -19 ∧ cF137 629 = -4 ∧ cF137 653 = -26 ∧ cF137 677 = -2 ∧ cF137 697 = -20 ∧ cF137 701 = -10 ∧ cF137 709 = -30 ∧ cF137 725 = -10 ∧ cF137 729 = -27 ∧ cF137 733 = -54 ∧ cF137 745 = -28 ∧ cF137 757 = -18 ∧ cF137 761 = -38 ∧ cF137 765 = -12 ∧ cF137 769 = -50 ∧ cF137 773 = -34 ∧ cF137 785 = -44 ∧ cF137 809 = -10 ∧ cF137 821 = -50 ∧ cF137 833 = -14 ∧ cF137 853 = -46 ∧ cF137 857 = -58 ∧ cF137 865 = -52 ∧ cF137 901 = -28 ∧ cF137 905 = -36 ∧ cF137 929 = -46 ∧ cF137 937 = -38 ∧ cF137 941 = -58 ∧ cF137 953 = -26 ∧ cF137 961 = -31 ∧ cF137 965 = -28 ∧ cF137 977 = -62 ∧ cF137 981 = -18 ∧ cF137 985 = -4 ∧ cF137 1009 = -30 ∧ cF137 1013 = -46 ∧ cF137 1017 = -42 ∧ cF137 1021 = -22 ∧ cF137 1033 = -6 ∧ cF137 1037 = -20 ∧ cF137 1049 = -10 ∧ cF137 1053 = -54 ∧ cF137 1061 = -62 ∧ cF137 1073 = -20 :=
  ⟨cv137_1, cv137_9, cv137_13, cv137_25, cv137_37, cv137_41, cv137_45, cv137_49, cv137_53, cv137_61, cv137_65, cv137_73, cv137_89, cv137_97, cv137_101, cv137_121, cv137_125, cv137_149, cv137_153, cv137_157, cv137_173, cv137_181, cv137_185, cv137_193, cv137_197, cv137_205, cv137_221, cv137_229, cv137_233, cv137_245, cv137_261, cv137_265, cv137_289, cv137_293, cv137_305, cv137_317, cv137_353, cv137_361, cv137_365, cv137_377, cv137_389, cv137_401, cv137_409, cv137_421, cv137_425, cv137_445, cv137_449, cv137_457, cv137_485, cv137_505, cv137_509, cv137_529, cv137_541, cv137_569, cv137_577, cv137_601, cv137_605, cv137_613, cv137_617, cv137_625, cv137_629, cv137_653, cv137_677, cv137_697, cv137_701, cv137_709, cv137_725, cv137_729, cv137_733, cv137_745, cv137_757, cv137_761, cv137_765, cv137_769, cv137_773, cv137_785, cv137_809, cv137_821, cv137_833, cv137_853, cv137_857, cv137_865, cv137_901, cv137_905, cv137_929, cv137_937, cv137_941, cv137_953, cv137_961, cv137_965, cv137_977, cv137_981, cv137_985, cv137_1009, cv137_1013, cv137_1017, cv137_1021, cv137_1033, cv137_1037, cv137_1049, cv137_1053, cv137_1061, cv137_1073⟩
def spec137 : List ℕ := [9, 13, 25, 37, 41, 45, 49, 53, 61, 65, 73, 89, 97, 101, 121, 125, 149, 153, 157, 173, 181, 185, 193, 197, 205, 221, 229, 233, 245, 261, 265, 289, 293, 305, 317, 353, 361, 365, 377, 389, 401, 409, 421, 425, 445, 449, 457, 485, 505, 509, 529, 541, 569, 577, 601, 605, 613, 617, 625, 629, 653, 677, 697, 701, 709, 725, 729, 733, 745, 757, 761, 765, 769, 773, 785, 809, 821, 833, 853, 857, 865, 901, 905, 929, 937, 941, 953, 961, 965, 977, 981, 985, 1009, 1013, 1017, 1021, 1033, 1037, 1049, 1053, 1061, 1073]
theorem cnC137_0 : (List.range' 0 25).all (fun m => spec137.contains m || decide (0 ≤ cF137 m)) = true := by
  decide +kernel
theorem cnC137_1 : (List.range' 25 25).all (fun m => spec137.contains m || decide (0 ≤ cF137 m)) = true := by
  decide +kernel
theorem cnC137_2 : (List.range' 50 25).all (fun m => spec137.contains m || decide (0 ≤ cF137 m)) = true := by
  decide +kernel
theorem cnC137_3 : (List.range' 75 25).all (fun m => spec137.contains m || decide (0 ≤ cF137 m)) = true := by
  decide +kernel
theorem cnC137_4 : (List.range' 100 25).all (fun m => spec137.contains m || decide (0 ≤ cF137 m)) = true := by
  decide +kernel
theorem cnC137_5 : (List.range' 125 25).all (fun m => spec137.contains m || decide (0 ≤ cF137 m)) = true := by
  decide +kernel
theorem cnC137_6 : (List.range' 150 25).all (fun m => spec137.contains m || decide (0 ≤ cF137 m)) = true := by
  decide +kernel
theorem cnC137_7 : (List.range' 175 25).all (fun m => spec137.contains m || decide (0 ≤ cF137 m)) = true := by
  decide +kernel
theorem cnC137_8 : (List.range' 200 25).all (fun m => spec137.contains m || decide (0 ≤ cF137 m)) = true := by
  decide +kernel
theorem cnC137_9 : (List.range' 225 25).all (fun m => spec137.contains m || decide (0 ≤ cF137 m)) = true := by
  decide +kernel
theorem cnC137_10 : (List.range' 250 25).all (fun m => spec137.contains m || decide (0 ≤ cF137 m)) = true := by
  decide +kernel
theorem cnC137_11 : (List.range' 275 25).all (fun m => spec137.contains m || decide (0 ≤ cF137 m)) = true := by
  decide +kernel
theorem cnC137_12 : (List.range' 300 25).all (fun m => spec137.contains m || decide (0 ≤ cF137 m)) = true := by
  decide +kernel
theorem cnC137_13 : (List.range' 325 25).all (fun m => spec137.contains m || decide (0 ≤ cF137 m)) = true := by
  decide +kernel
theorem cnC137_14 : (List.range' 350 25).all (fun m => spec137.contains m || decide (0 ≤ cF137 m)) = true := by
  decide +kernel
theorem cnC137_15 : (List.range' 375 25).all (fun m => spec137.contains m || decide (0 ≤ cF137 m)) = true := by
  decide +kernel
theorem cnC137_16 : (List.range' 400 25).all (fun m => spec137.contains m || decide (0 ≤ cF137 m)) = true := by
  decide +kernel
theorem cnC137_17 : (List.range' 425 25).all (fun m => spec137.contains m || decide (0 ≤ cF137 m)) = true := by
  decide +kernel
theorem cnC137_18 : (List.range' 450 25).all (fun m => spec137.contains m || decide (0 ≤ cF137 m)) = true := by
  decide +kernel
theorem cnC137_19 : (List.range' 475 25).all (fun m => spec137.contains m || decide (0 ≤ cF137 m)) = true := by
  decide +kernel
theorem cnC137_20 : (List.range' 500 25).all (fun m => spec137.contains m || decide (0 ≤ cF137 m)) = true := by
  decide +kernel
theorem cnC137_21 : (List.range' 525 25).all (fun m => spec137.contains m || decide (0 ≤ cF137 m)) = true := by
  decide +kernel
theorem cnC137_22 : (List.range' 550 25).all (fun m => spec137.contains m || decide (0 ≤ cF137 m)) = true := by
  decide +kernel
theorem cnC137_23 : (List.range' 575 25).all (fun m => spec137.contains m || decide (0 ≤ cF137 m)) = true := by
  decide +kernel
theorem cnC137_24 : (List.range' 600 25).all (fun m => spec137.contains m || decide (0 ≤ cF137 m)) = true := by
  decide +kernel
theorem cnC137_25 : (List.range' 625 25).all (fun m => spec137.contains m || decide (0 ≤ cF137 m)) = true := by
  decide +kernel
theorem cnC137_26 : (List.range' 650 25).all (fun m => spec137.contains m || decide (0 ≤ cF137 m)) = true := by
  decide +kernel
theorem cnC137_27 : (List.range' 675 25).all (fun m => spec137.contains m || decide (0 ≤ cF137 m)) = true := by
  decide +kernel
theorem cnC137_28 : (List.range' 700 25).all (fun m => spec137.contains m || decide (0 ≤ cF137 m)) = true := by
  decide +kernel
theorem cnC137_29 : (List.range' 725 25).all (fun m => spec137.contains m || decide (0 ≤ cF137 m)) = true := by
  decide +kernel
theorem cnC137_30 : (List.range' 750 25).all (fun m => spec137.contains m || decide (0 ≤ cF137 m)) = true := by
  decide +kernel
theorem cnC137_31 : (List.range' 775 25).all (fun m => spec137.contains m || decide (0 ≤ cF137 m)) = true := by
  decide +kernel
theorem cnC137_32 : (List.range' 800 25).all (fun m => spec137.contains m || decide (0 ≤ cF137 m)) = true := by
  decide +kernel
theorem cnC137_33 : (List.range' 825 25).all (fun m => spec137.contains m || decide (0 ≤ cF137 m)) = true := by
  decide +kernel
theorem cnC137_34 : (List.range' 850 25).all (fun m => spec137.contains m || decide (0 ≤ cF137 m)) = true := by
  decide +kernel
theorem cnC137_35 : (List.range' 875 25).all (fun m => spec137.contains m || decide (0 ≤ cF137 m)) = true := by
  decide +kernel
theorem cnC137_36 : (List.range' 900 25).all (fun m => spec137.contains m || decide (0 ≤ cF137 m)) = true := by
  decide +kernel
theorem cnC137_37 : (List.range' 925 25).all (fun m => spec137.contains m || decide (0 ≤ cF137 m)) = true := by
  decide +kernel
theorem cnC137_38 : (List.range' 950 25).all (fun m => spec137.contains m || decide (0 ≤ cF137 m)) = true := by
  decide +kernel
theorem cnC137_39 : (List.range' 975 25).all (fun m => spec137.contains m || decide (0 ≤ cF137 m)) = true := by
  decide +kernel
theorem cnC137_40 : (List.range' 1000 25).all (fun m => spec137.contains m || decide (0 ≤ cF137 m)) = true := by
  decide +kernel
theorem cnC137_41 : (List.range' 1025 25).all (fun m => spec137.contains m || decide (0 ≤ cF137 m)) = true := by
  decide +kernel
theorem cnC137_42 : (List.range' 1050 25).all (fun m => spec137.contains m || decide (0 ≤ cF137 m)) = true := by
  decide +kernel
theorem cnC137_43 : (List.range' 1075 25).all (fun m => spec137.contains m || decide (0 ≤ cF137 m)) = true := by
  decide +kernel
theorem cn1370 : ∀ m < 1100, m ∈ spec137 ∨ 0 ≤ cF137 m := by
  intro m hm
  have h1 : m / 25 * 25 ≤ m := by omega
  have h2 : m < m / 25 * 25 + 25 := by omega
  have hi : m / 25 < 44 := by omega
  generalize m / 25 = i at h1 h2 hi
  interval_cases i
  · exact of_chunk spec137 cF137 0 25 m cnC137_0 (by omega) (by omega)
  · exact of_chunk spec137 cF137 25 25 m cnC137_1 (by omega) (by omega)
  · exact of_chunk spec137 cF137 50 25 m cnC137_2 (by omega) (by omega)
  · exact of_chunk spec137 cF137 75 25 m cnC137_3 (by omega) (by omega)
  · exact of_chunk spec137 cF137 100 25 m cnC137_4 (by omega) (by omega)
  · exact of_chunk spec137 cF137 125 25 m cnC137_5 (by omega) (by omega)
  · exact of_chunk spec137 cF137 150 25 m cnC137_6 (by omega) (by omega)
  · exact of_chunk spec137 cF137 175 25 m cnC137_7 (by omega) (by omega)
  · exact of_chunk spec137 cF137 200 25 m cnC137_8 (by omega) (by omega)
  · exact of_chunk spec137 cF137 225 25 m cnC137_9 (by omega) (by omega)
  · exact of_chunk spec137 cF137 250 25 m cnC137_10 (by omega) (by omega)
  · exact of_chunk spec137 cF137 275 25 m cnC137_11 (by omega) (by omega)
  · exact of_chunk spec137 cF137 300 25 m cnC137_12 (by omega) (by omega)
  · exact of_chunk spec137 cF137 325 25 m cnC137_13 (by omega) (by omega)
  · exact of_chunk spec137 cF137 350 25 m cnC137_14 (by omega) (by omega)
  · exact of_chunk spec137 cF137 375 25 m cnC137_15 (by omega) (by omega)
  · exact of_chunk spec137 cF137 400 25 m cnC137_16 (by omega) (by omega)
  · exact of_chunk spec137 cF137 425 25 m cnC137_17 (by omega) (by omega)
  · exact of_chunk spec137 cF137 450 25 m cnC137_18 (by omega) (by omega)
  · exact of_chunk spec137 cF137 475 25 m cnC137_19 (by omega) (by omega)
  · exact of_chunk spec137 cF137 500 25 m cnC137_20 (by omega) (by omega)
  · exact of_chunk spec137 cF137 525 25 m cnC137_21 (by omega) (by omega)
  · exact of_chunk spec137 cF137 550 25 m cnC137_22 (by omega) (by omega)
  · exact of_chunk spec137 cF137 575 25 m cnC137_23 (by omega) (by omega)
  · exact of_chunk spec137 cF137 600 25 m cnC137_24 (by omega) (by omega)
  · exact of_chunk spec137 cF137 625 25 m cnC137_25 (by omega) (by omega)
  · exact of_chunk spec137 cF137 650 25 m cnC137_26 (by omega) (by omega)
  · exact of_chunk spec137 cF137 675 25 m cnC137_27 (by omega) (by omega)
  · exact of_chunk spec137 cF137 700 25 m cnC137_28 (by omega) (by omega)
  · exact of_chunk spec137 cF137 725 25 m cnC137_29 (by omega) (by omega)
  · exact of_chunk spec137 cF137 750 25 m cnC137_30 (by omega) (by omega)
  · exact of_chunk spec137 cF137 775 25 m cnC137_31 (by omega) (by omega)
  · exact of_chunk spec137 cF137 800 25 m cnC137_32 (by omega) (by omega)
  · exact of_chunk spec137 cF137 825 25 m cnC137_33 (by omega) (by omega)
  · exact of_chunk spec137 cF137 850 25 m cnC137_34 (by omega) (by omega)
  · exact of_chunk spec137 cF137 875 25 m cnC137_35 (by omega) (by omega)
  · exact of_chunk spec137 cF137 900 25 m cnC137_36 (by omega) (by omega)
  · exact of_chunk spec137 cF137 925 25 m cnC137_37 (by omega) (by omega)
  · exact of_chunk spec137 cF137 950 25 m cnC137_38 (by omega) (by omega)
  · exact of_chunk spec137 cF137 975 25 m cnC137_39 (by omega) (by omega)
  · exact of_chunk spec137 cF137 1000 25 m cnC137_40 (by omega) (by omega)
  · exact of_chunk spec137 cF137 1025 25 m cnC137_41 (by omega) (by omega)
  · exact of_chunk spec137 cF137 1050 25 m cnC137_42 (by omega) (by omega)
  · exact of_chunk spec137 cF137 1075 25 m cnC137_43 (by omega) (by omega)
theorem cn137 : ∀ m < 1100, m ≠ 9 → m ≠ 13 → m ≠ 25 → m ≠ 37 → m ≠ 41 → m ≠ 45 → m ≠ 49 → m ≠ 53 → m ≠ 61 → m ≠ 65 → m ≠ 73 → m ≠ 89 → m ≠ 97 → m ≠ 101 → m ≠ 121 → m ≠ 125 → m ≠ 149 → m ≠ 153 → m ≠ 157 → m ≠ 173 → m ≠ 181 → m ≠ 185 → m ≠ 193 → m ≠ 197 → m ≠ 205 → m ≠ 221 → m ≠ 229 → m ≠ 233 → m ≠ 245 → m ≠ 261 → m ≠ 265 → m ≠ 289 → m ≠ 293 → m ≠ 305 → m ≠ 317 → m ≠ 353 → m ≠ 361 → m ≠ 365 → m ≠ 377 → m ≠ 389 → m ≠ 401 → m ≠ 409 → m ≠ 421 → m ≠ 425 → m ≠ 445 → m ≠ 449 → m ≠ 457 → m ≠ 485 → m ≠ 505 → m ≠ 509 → m ≠ 529 → m ≠ 541 → m ≠ 569 → m ≠ 577 → m ≠ 601 → m ≠ 605 → m ≠ 613 → m ≠ 617 → m ≠ 625 → m ≠ 629 → m ≠ 653 → m ≠ 677 → m ≠ 697 → m ≠ 701 → m ≠ 709 → m ≠ 725 → m ≠ 729 → m ≠ 733 → m ≠ 745 → m ≠ 757 → m ≠ 761 → m ≠ 765 → m ≠ 769 → m ≠ 773 → m ≠ 785 → m ≠ 809 → m ≠ 821 → m ≠ 833 → m ≠ 853 → m ≠ 857 → m ≠ 865 → m ≠ 901 → m ≠ 905 → m ≠ 929 → m ≠ 937 → m ≠ 941 → m ≠ 953 → m ≠ 961 → m ≠ 965 → m ≠ 977 → m ≠ 981 → m ≠ 985 → m ≠ 1009 → m ≠ 1013 → m ≠ 1017 → m ≠ 1021 → m ≠ 1033 → m ≠ 1037 → m ≠ 1049 → m ≠ 1053 → m ≠ 1061 → m ≠ 1073 → 0 ≤ cF137 m := by
  intro m hm h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35 h36 h37 h38 h39 h40 h41 h42 h43 h44 h45 h46 h47 h48 h49 h50 h51 h52 h53 h54 h55 h56 h57 h58 h59 h60 h61 h62 h63 h64 h65 h66 h67 h68 h69 h70 h71 h72 h73 h74 h75 h76 h77 h78 h79 h80 h81 h82 h83 h84 h85 h86 h87 h88 h89 h90 h91 h92 h93 h94 h95 h96 h97 h98 h99 h100 h101
  rcases cn1370 m hm with h | h
  · simp only [spec137, List.mem_cons, List.not_mem_nil, or_false] at h
    omega
  · exact h
def Lq137 (k : ℕ) : ℚ := if k = 0 then (1999 : ℚ) else if k = 8 then (-77799111 / 200000 : ℚ) else if k = 12 then (-12872643 / 31250 : ℚ) else if k = 24 then (-167803 / 8000 : ℚ) else if k = 36 then (-4524541 / 250000 : ℚ) else if k = 40 then (-7317111 / 100000 : ℚ) else if k = 44 then (-18143151 / 500000 : ℚ) else if k = 48 then (-35614551 / 1000000 : ℚ) else if k = 52 then (-30400909 / 500000 : ℚ) else if k = 60 then (-1495697 / 50000 : ℚ) else if k = 64 then (-1510923 / 50000 : ℚ) else if k = 72 then (-2760993 / 250000 : ℚ) else if k = 88 then (-270341 / 25000 : ℚ) else if k = 96 then (-3866157 / 250000 : ℚ) else if k = 100 then (-77131 / 50000 : ℚ) else if k = 120 then (-5242303 / 1000000 : ℚ) else if k = 124 then (-1311093 / 250000 : ℚ) else if k = 148 then (-2373 / 625 : ℚ) else if k = 152 then (-739887 / 500000 : ℚ) else if k = 156 then (-309089 / 62500 : ℚ) else if k = 172 then (-16471 / 4000 : ℚ) else if k = 180 then (-48393 / 20000 : ℚ) else if k = 184 then (-124157 / 250000 : ℚ) else if k = 192 then (-372449 / 250000 : ℚ) else if k = 196 then (-49369 / 250000 : ℚ) else if k = 204 then (-17073 / 10000 : ℚ) else if k = 220 then (-486 / 625 : ℚ) else if k = 228 then (-21321 / 12500 : ℚ) else if k = 232 then (-21671 / 15625 : ℚ) else if k = 244 then (-155141 / 250000 : ℚ) else if k = 260 then (-52629 / 50000 : ℚ) else if k = 264 then (-116081 / 125000 : ℚ) else if k = 288 then (-156351 / 500000 : ℚ) else if k = 292 then (-194293 / 250000 : ℚ) else if k = 304 then (-3939 / 10000 : ℚ) else if k = 316 then (-93863 / 250000 : ℚ) else if k = 352 then (-38913 / 100000 : ℚ) else if k = 360 then (-200089 / 1000000 : ℚ) else if k = 364 then (-30327 / 250000 : ℚ) else if k = 376 then (-5379 / 10000 : ℚ) else if k = 388 then (-135677 / 500000 : ℚ) else if k = 400 then (-713 / 50000 : ℚ) else if k = 408 then (-19881 / 500000 : ℚ) else if k = 420 then (-17859 / 100000 : ℚ) else if k = 424 then (-1437 / 125000 : ℚ) else if k = 444 then (-4849 / 50000 : ℚ) else if k = 448 then (-32837 / 500000 : ℚ) else if k = 456 then (-18459 / 100000 : ℚ) else if k = 484 then (-3969 / 31250 : ℚ) else if k = 504 then (-38 / 3125 : ℚ) else if k = 508 then (-2953 / 100000 : ℚ) else if k = 528 then (-58949 / 1000000 : ℚ) else if k = 540 then (-49581 / 500000 : ℚ) else if k = 568 then (-12753 / 250000 : ℚ) else if k = 576 then (-373 / 100000 : ℚ) else if k = 600 then (-1607 / 100000 : ℚ) else if k = 604 then (-17259 / 500000 : ℚ) else if k = 612 then (-5083 / 100000 : ℚ) else if k = 616 then (-1387 / 25000 : ℚ) else if k = 624 then (-26467 / 1000000 : ℚ) else if k = 628 then (-1361 / 250000 : ℚ) else if k = 652 then (-3861 / 125000 : ℚ) else if k = 676 then (-1043 / 500000 : ℚ) else if k = 696 then (-939 / 50000 : ℚ) else if k = 700 then (-919 / 100000 : ℚ) else if k = 708 then (-2649 / 100000 : ℚ) else if k = 724 then (-407 / 50000 : ℚ) else if k = 728 then (-4293 / 200000 : ℚ) else if k = 732 then (-837 / 20000 : ℚ) else if k = 744 then (-5033 / 250000 : ℚ) else if k = 756 then (-6003 / 500000 : ℚ) else if k = 760 then (-247 / 10000 : ℚ) else if k = 764 then (-381 / 50000 : ℚ) else if k = 768 then (-619 / 20000 : ℚ) else if k = 772 then (-2057 / 100000 : ℚ) else if k = 784 then (-3091 / 125000 : ℚ) else if k = 808 then (-61 / 12500 : ℚ) else if k = 820 then (-57 / 2500 : ℚ) else if k = 832 then (-119 / 20000 : ℚ) else if k = 852 then (-437 / 25000 : ℚ) else if k = 856 then (-2697 / 125000 : ℚ) else if k = 864 then (-1157 / 62500 : ℚ) else if k = 900 then (-1029 / 125000 : ℚ) else if k = 904 then (-162 / 15625 : ℚ) else if k = 928 then (-2921 / 250000 : ℚ) else if k = 936 then (-1159 / 125000 : ℚ) else if k = 940 then (-6931 / 500000 : ℚ) else if k = 952 then (-117 / 20000 : ℚ) else if k = 960 then (-6727 / 1000000 : ℚ) else if k = 964 then (-371 / 62500 : ℚ) else if k = 976 then (-31 / 2500 : ℚ) else if k = 980 then (-441 / 125000 : ℚ) else if k = 984 then (-193 / 250000 : ℚ) else if k = 1008 then (-129 / 25000 : ℚ) else if k = 1012 then (-3887 / 500000 : ℚ) else if k = 1016 then (-1743 / 250000 : ℚ) else if k = 1020 then (-891 / 250000 : ℚ) else if k = 1032 then (-231 / 250000 : ℚ) else if k = 1036 then (-151 / 50000 : ℚ) else if k = 1048 then (-143 / 100000 : ℚ) else if k = 1052 then (-189 / 25000 : ℚ) else if k = 1060 then (-837 / 100000 : ℚ) else if k = 1072 then (-8 / 3125 : ℚ) else 0
theorem Lsum137 : ∑ k ∈ Finset.range 1099, Lq137 k = (811458523 / 1000000 : ℚ) := by
  decide +kernel
theorem head137 (c : ℝ) (hc1 : (4053719 / 500000000 : ℝ) ≤ c) (hc2 : c ≤ (2026863 / 250000000 : ℝ)) :
    (400 : ℝ) ≤ ∑ k ∈ Finset.range 1099, (((EnT41.EnQ 137).LFunction (k + 1) : ℤ) : ℝ) *
      ∫ t in Ioi (1 : ℝ), Real.log t ^ 2 * Real.exp (-(c * (k + 1) * t)) := by
  have hc : 0 < c := by linarith
  set w : ℕ → ℝ := fun k => ∫ t in Ioi (1 : ℝ), Real.log t ^ 2 * Real.exp (-(c * (k + 1) * t)) with hwdef
  set a : ℕ → ℝ := fun k => (((EnT41.EnQ 137).LFunction (k + 1) : ℤ) : ℝ) with hadef
  have hw0 : ∀ k, 0 ≤ w k := fun k =>
    setIntegral_nonneg measurableSet_Ioi fun t _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have ha : ∀ k, a k = (cF137 (k + 1) : ℝ) := fun k => by
    simp only [hadef]; rw [aval137 (k + 1) (Nat.succ_ne_zero k)]
  obtain ⟨v1, v9, v13, v25, v37, v41, v45, v49, v53, v61, v65, v73, v89, v97, v101, v121, v125, v149, v153, v157, v173, v181, v185, v193, v197, v205, v221, v229, v233, v245, v261, v265, v289, v293, v305, v317, v353, v361, v365, v377, v389, v401, v409, v421, v425, v445, v449, v457, v485, v505, v509, v529, v541, v569, v577, v601, v605, v613, v617, v625, v629, v653, v677, v697, v701, v709, v725, v729, v733, v745, v757, v761, v765, v769, v773, v785, v809, v821, v833, v853, v857, v865, v901, v905, v929, v937, v941, v953, v961, v965, v977, v981, v985, v1009, v1013, v1017, v1021, v1033, v1037, v1049, v1053, v1061, v1073⟩ := cv137
  have Wb : ∀ k j : ℕ, w k ≤ (1 / (1 + ((k : ℝ) + 1) * (4053719 / 500000000 : ℝ) + (((k : ℝ) + 1) * (4053719 / 500000000 : ℝ)) ^ 2 / 2)) *
      ((((j : ℝ) * (6931471808 / 10 ^ 10) - 1 + 1 / 2 ^ j)) ^ 2 / (((k : ℝ) + 1) * (4053719 / 500000000 : ℝ)) +
        3 * ((j : ℝ) * (6931471808 / 10 ^ 10) - 1 + 1 / 2 ^ j) / (2 ^ j * (((k : ℝ) + 1) * (4053719 / 500000000 : ℝ)) ^ 2) +
        4 / ((2 ^ j) ^ 2 * (((k : ℝ) + 1) * (4053719 / 500000000 : ℝ)) ^ 3)) := by
    intro k j
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    exact w2_U (c * (k + 1)) (((k : ℝ) + 1) * (4053719 / 500000000 : ℝ)) j (by positivity) (by nlinarith)
  have Lw : ∀ k J : ℕ, ((k : ℝ) + 1) * (2026863 / 250000000 : ℝ) * 2 ^ J ≤ 8 →
      (∑ j ∈ Finset.range J, (6931471803 / 10 ^ 10 : ℝ) ^ 2 * (2 * (j : ℝ) + 1) *
        (1 - ((k : ℝ) + 1) * (2026863 / 250000000 : ℝ) * 2 ^ (j + 1) / 8) ^ 8) / (((k : ℝ) + 1) * (2026863 / 250000000 : ℝ)) ≤ w k := by
    intro k J hJ
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    exact w2_L (c * (k + 1)) (((k : ℝ) + 1) * (2026863 / 250000000 : ℝ)) J (by positivity) (by nlinarith) hJ
  have W0 : (1999 : ℝ) ≤ w 0 :=
    le_trans (by norm_num [Finset.sum_range_succ]) (Lw 0 9 (by norm_num))
  have W8 : w 8 ≤ (25933037 / 200000 : ℝ) := le_trans (Wb 8 5) (by norm_num)
  have W12 : w 12 ≤ (4290881 / 62500 : ℝ) := le_trans (Wb 12 4) (by norm_num)
  have W24 : w 24 ≤ (167803 / 8000 : ℝ) := le_trans (Wb 24 3) (by norm_num)
  have W36 : w 36 ≤ (4524541 / 500000 : ℝ) := le_trans (Wb 36 3) (by norm_num)
  have W40 : w 40 ≤ (7317111 / 1000000 : ℝ) := le_trans (Wb 40 3) (by norm_num)
  have W44 : w 44 ≤ (6047717 / 1000000 : ℝ) := le_trans (Wb 44 3) (by norm_num)
  have W48 : w 48 ≤ (5087793 / 1000000 : ℝ) := le_trans (Wb 48 3) (by norm_num)
  have W52 : w 52 ≤ (4342987 / 1000000 : ℝ) := le_trans (Wb 52 3) (by norm_num)
  have W60 : w 60 ≤ (1495697 / 500000 : ℝ) := le_trans (Wb 60 2) (by norm_num)
  have W64 : w 64 ≤ (503641 / 200000 : ℝ) := le_trans (Wb 64 2) (by norm_num)
  have W72 : w 72 ≤ (920331 / 500000 : ℝ) := le_trans (Wb 72 2) (by norm_num)
  have W88 : w 88 ≤ (270341 / 250000 : ℝ) := le_trans (Wb 88 2) (by norm_num)
  have W96 : w 96 ≤ (429573 / 500000 : ℝ) := le_trans (Wb 96 2) (by norm_num)
  have W100 : w 100 ≤ (77131 / 100000 : ℝ) := le_trans (Wb 100 2) (by norm_num)
  have W120 : w 120 ≤ (476573 / 1000000 : ℝ) := le_trans (Wb 120 2) (by norm_num)
  have W124 : w 124 ≤ (437031 / 1000000 : ℝ) := le_trans (Wb 124 2) (by norm_num)
  have W148 : w 148 ≤ (339 / 1250 : ℝ) := le_trans (Wb 148 1) (by norm_num)
  have W152 : w 152 ≤ (246629 / 1000000 : ℝ) := le_trans (Wb 152 1) (by norm_num)
  have W156 : w 156 ≤ (28099 / 125000 : ℝ) := le_trans (Wb 156 1) (by norm_num)
  have W172 : w 172 ≤ (1267 / 8000 : ℝ) := le_trans (Wb 172 1) (by norm_num)
  have W180 : w 180 ≤ (5377 / 40000 : ℝ) := le_trans (Wb 180 1) (by norm_num)
  have W184 : w 184 ≤ (124157 / 1000000 : ℝ) := le_trans (Wb 184 1) (by norm_num)
  have W192 : w 192 ≤ (53207 / 500000 : ℝ) := le_trans (Wb 192 1) (by norm_num)
  have W196 : w 196 ≤ (49369 / 500000 : ℝ) := le_trans (Wb 196 1) (by norm_num)
  have W204 : w 204 ≤ (17073 / 200000 : ℝ) := le_trans (Wb 204 1) (by norm_num)
  have W220 : w 220 ≤ (81 / 1250 : ℝ) := le_trans (Wb 220 1) (by norm_num)
  have W228 : w 228 ≤ (7107 / 125000 : ℝ) := le_trans (Wb 228 1) (by norm_num)
  have W232 : w 232 ≤ (1667 / 31250 : ℝ) := le_trans (Wb 232 1) (by norm_num)
  have W244 : w 244 ≤ (22163 / 500000 : ℝ) := le_trans (Wb 244 1) (by norm_num)
  have W260 : w 260 ≤ (17543 / 500000 : ℝ) := le_trans (Wb 260 1) (by norm_num)
  have W264 : w 264 ≤ (16583 / 500000 : ℝ) := le_trans (Wb 264 1) (by norm_num)
  have W288 : w 288 ≤ (12027 / 500000 : ℝ) := le_trans (Wb 288 1) (by norm_num)
  have W292 : w 292 ≤ (11429 / 500000 : ℝ) := le_trans (Wb 292 1) (by norm_num)
  have W304 : w 304 ≤ (3939 / 200000 : ℝ) := le_trans (Wb 304 1) (by norm_num)
  have W316 : w 316 ≤ (8533 / 500000 : ℝ) := le_trans (Wb 316 1) (by norm_num)
  have W352 : w 352 ≤ (2289 / 200000 : ℝ) := le_trans (Wb 352 1) (by norm_num)
  have W360 : w 360 ≤ (10531 / 1000000 : ℝ) := le_trans (Wb 360 1) (by norm_num)
  have W364 : w 364 ≤ (10109 / 1000000 : ℝ) := le_trans (Wb 364 1) (by norm_num)
  have W376 : w 376 ≤ (1793 / 200000 : ℝ) := le_trans (Wb 376 1) (by norm_num)
  have W388 : w 388 ≤ (7981 / 1000000 : ℝ) := le_trans (Wb 388 1) (by norm_num)
  have W400 : w 400 ≤ (713 / 100000 : ℝ) := le_trans (Wb 400 1) (by norm_num)
  have W408 : w 408 ≤ (6627 / 1000000 : ℝ) := le_trans (Wb 408 1) (by norm_num)
  have W420 : w 420 ≤ (5953 / 1000000 : ℝ) := le_trans (Wb 420 1) (by norm_num)
  have W424 : w 424 ≤ (1437 / 250000 : ℝ) := le_trans (Wb 424 1) (by norm_num)
  have W444 : w 444 ≤ (4849 / 1000000 : ℝ) := le_trans (Wb 444 1) (by norm_num)
  have W448 : w 448 ≤ (4691 / 1000000 : ℝ) := le_trans (Wb 448 1) (by norm_num)
  have W456 : w 456 ≤ (879 / 200000 : ℝ) := le_trans (Wb 456 1) (by norm_num)
  have W484 : w 484 ≤ (441 / 125000 : ℝ) := le_trans (Wb 484 1) (by norm_num)
  have W504 : w 504 ≤ (19 / 6250 : ℝ) := le_trans (Wb 504 1) (by norm_num)
  have W508 : w 508 ≤ (2953 / 1000000 : ℝ) := le_trans (Wb 508 1) (by norm_num)
  have W528 : w 528 ≤ (2563 / 1000000 : ℝ) := le_trans (Wb 528 1) (by norm_num)
  have W540 : w 540 ≤ (2361 / 1000000 : ℝ) := le_trans (Wb 540 1) (by norm_num)
  have W568 : w 568 ≤ (981 / 500000 : ℝ) := le_trans (Wb 568 1) (by norm_num)
  have W576 : w 576 ≤ (373 / 200000 : ℝ) := le_trans (Wb 576 1) (by norm_num)
  have W600 : w 600 ≤ (1607 / 1000000 : ℝ) := le_trans (Wb 600 1) (by norm_num)
  have W604 : w 604 ≤ (1569 / 1000000 : ℝ) := le_trans (Wb 604 1) (by norm_num)
  have W612 : w 612 ≤ (299 / 200000 : ℝ) := le_trans (Wb 612 1) (by norm_num)
  have W616 : w 616 ≤ (73 / 50000 : ℝ) := le_trans (Wb 616 1) (by norm_num)
  have W624 : w 624 ≤ (1393 / 1000000 : ℝ) := le_trans (Wb 624 1) (by norm_num)
  have W628 : w 628 ≤ (1361 / 1000000 : ℝ) := le_trans (Wb 628 1) (by norm_num)
  have W652 : w 652 ≤ (297 / 250000 : ℝ) := le_trans (Wb 652 1) (by norm_num)
  have W676 : w 676 ≤ (1043 / 1000000 : ℝ) := le_trans (Wb 676 1) (by norm_num)
  have W696 : w 696 ≤ (939 / 1000000 : ℝ) := le_trans (Wb 696 1) (by norm_num)
  have W700 : w 700 ≤ (919 / 1000000 : ℝ) := le_trans (Wb 700 1) (by norm_num)
  have W708 : w 708 ≤ (883 / 1000000 : ℝ) := le_trans (Wb 708 1) (by norm_num)
  have W724 : w 724 ≤ (407 / 500000 : ℝ) := le_trans (Wb 724 1) (by norm_num)
  have W728 : w 728 ≤ (159 / 200000 : ℝ) := le_trans (Wb 728 0) (by norm_num)
  have W732 : w 732 ≤ (31 / 40000 : ℝ) := le_trans (Wb 732 0) (by norm_num)
  have W744 : w 744 ≤ (719 / 1000000 : ℝ) := le_trans (Wb 744 0) (by norm_num)
  have W756 : w 756 ≤ (667 / 1000000 : ℝ) := le_trans (Wb 756 0) (by norm_num)
  have W760 : w 760 ≤ (13 / 20000 : ℝ) := le_trans (Wb 760 0) (by norm_num)
  have W764 : w 764 ≤ (127 / 200000 : ℝ) := le_trans (Wb 764 0) (by norm_num)
  have W768 : w 768 ≤ (619 / 1000000 : ℝ) := le_trans (Wb 768 0) (by norm_num)
  have W772 : w 772 ≤ (121 / 200000 : ℝ) := le_trans (Wb 772 0) (by norm_num)
  have W784 : w 784 ≤ (281 / 500000 : ℝ) := le_trans (Wb 784 0) (by norm_num)
  have W808 : w 808 ≤ (61 / 125000 : ℝ) := le_trans (Wb 808 0) (by norm_num)
  have W820 : w 820 ≤ (57 / 125000 : ℝ) := le_trans (Wb 820 0) (by norm_num)
  have W832 : w 832 ≤ (17 / 40000 : ℝ) := le_trans (Wb 832 0) (by norm_num)
  have W852 : w 852 ≤ (19 / 50000 : ℝ) := le_trans (Wb 852 0) (by norm_num)
  have W856 : w 856 ≤ (93 / 250000 : ℝ) := le_trans (Wb 856 0) (by norm_num)
  have W864 : w 864 ≤ (89 / 250000 : ℝ) := le_trans (Wb 864 0) (by norm_num)
  have W900 : w 900 ≤ (147 / 500000 : ℝ) := le_trans (Wb 900 0) (by norm_num)
  have W904 : w 904 ≤ (9 / 31250 : ℝ) := le_trans (Wb 904 0) (by norm_num)
  have W928 : w 928 ≤ (127 / 500000 : ℝ) := le_trans (Wb 928 0) (by norm_num)
  have W936 : w 936 ≤ (61 / 250000 : ℝ) := le_trans (Wb 936 0) (by norm_num)
  have W940 : w 940 ≤ (239 / 1000000 : ℝ) := le_trans (Wb 940 0) (by norm_num)
  have W952 : w 952 ≤ (9 / 40000 : ℝ) := le_trans (Wb 952 0) (by norm_num)
  have W960 : w 960 ≤ (217 / 1000000 : ℝ) := le_trans (Wb 960 0) (by norm_num)
  have W964 : w 964 ≤ (53 / 250000 : ℝ) := le_trans (Wb 964 0) (by norm_num)
  have W976 : w 976 ≤ (1 / 5000 : ℝ) := le_trans (Wb 976 0) (by norm_num)
  have W980 : w 980 ≤ (49 / 250000 : ℝ) := le_trans (Wb 980 0) (by norm_num)
  have W984 : w 984 ≤ (193 / 1000000 : ℝ) := le_trans (Wb 984 0) (by norm_num)
  have W1008 : w 1008 ≤ (43 / 250000 : ℝ) := le_trans (Wb 1008 0) (by norm_num)
  have W1012 : w 1012 ≤ (169 / 1000000 : ℝ) := le_trans (Wb 1012 0) (by norm_num)
  have W1016 : w 1016 ≤ (83 / 500000 : ℝ) := le_trans (Wb 1016 0) (by norm_num)
  have W1020 : w 1020 ≤ (81 / 500000 : ℝ) := le_trans (Wb 1020 0) (by norm_num)
  have W1032 : w 1032 ≤ (77 / 500000 : ℝ) := le_trans (Wb 1032 0) (by norm_num)
  have W1036 : w 1036 ≤ (151 / 1000000 : ℝ) := le_trans (Wb 1036 0) (by norm_num)
  have W1048 : w 1048 ≤ (143 / 1000000 : ℝ) := le_trans (Wb 1048 0) (by norm_num)
  have W1052 : w 1052 ≤ (7 / 50000 : ℝ) := le_trans (Wb 1052 0) (by norm_num)
  have W1060 : w 1060 ≤ (27 / 200000 : ℝ) := le_trans (Wb 1060 0) (by norm_num)
  have W1072 : w 1072 ≤ (2 / 15625 : ℝ) := le_trans (Wb 1072 0) (by norm_num)
  have hterm : ∀ k ∈ Finset.range 1099, ((Lq137 k : ℚ) : ℝ) ≤ a k * w k := by
    intro k hk
    have hkK : k < 1099 := Finset.mem_range.mp hk
    by_cases e0 : k = 0
    · subst e0; rw [ha, v1]; norm_num [Lq137] <;> linarith [W0]
    by_cases e8 : k = 8
    · subst e8; rw [ha, v9]; norm_num [Lq137] <;> linarith [W8]
    by_cases e12 : k = 12
    · subst e12; rw [ha, v13]; norm_num [Lq137] <;> linarith [W12]
    by_cases e24 : k = 24
    · subst e24; rw [ha, v25]; norm_num [Lq137] <;> linarith [W24]
    by_cases e36 : k = 36
    · subst e36; rw [ha, v37]; norm_num [Lq137] <;> linarith [W36]
    by_cases e40 : k = 40
    · subst e40; rw [ha, v41]; norm_num [Lq137] <;> linarith [W40]
    by_cases e44 : k = 44
    · subst e44; rw [ha, v45]; norm_num [Lq137] <;> linarith [W44]
    by_cases e48 : k = 48
    · subst e48; rw [ha, v49]; norm_num [Lq137] <;> linarith [W48]
    by_cases e52 : k = 52
    · subst e52; rw [ha, v53]; norm_num [Lq137] <;> linarith [W52]
    by_cases e60 : k = 60
    · subst e60; rw [ha, v61]; norm_num [Lq137] <;> linarith [W60]
    by_cases e64 : k = 64
    · subst e64; rw [ha, v65]; norm_num [Lq137] <;> linarith [W64]
    by_cases e72 : k = 72
    · subst e72; rw [ha, v73]; norm_num [Lq137] <;> linarith [W72]
    by_cases e88 : k = 88
    · subst e88; rw [ha, v89]; norm_num [Lq137] <;> linarith [W88]
    by_cases e96 : k = 96
    · subst e96; rw [ha, v97]; norm_num [Lq137] <;> linarith [W96]
    by_cases e100 : k = 100
    · subst e100; rw [ha, v101]; norm_num [Lq137] <;> linarith [W100]
    by_cases e120 : k = 120
    · subst e120; rw [ha, v121]; norm_num [Lq137] <;> linarith [W120]
    by_cases e124 : k = 124
    · subst e124; rw [ha, v125]; norm_num [Lq137] <;> linarith [W124]
    by_cases e148 : k = 148
    · subst e148; rw [ha, v149]; norm_num [Lq137] <;> linarith [W148]
    by_cases e152 : k = 152
    · subst e152; rw [ha, v153]; norm_num [Lq137] <;> linarith [W152]
    by_cases e156 : k = 156
    · subst e156; rw [ha, v157]; norm_num [Lq137] <;> linarith [W156]
    by_cases e172 : k = 172
    · subst e172; rw [ha, v173]; norm_num [Lq137] <;> linarith [W172]
    by_cases e180 : k = 180
    · subst e180; rw [ha, v181]; norm_num [Lq137] <;> linarith [W180]
    by_cases e184 : k = 184
    · subst e184; rw [ha, v185]; norm_num [Lq137] <;> linarith [W184]
    by_cases e192 : k = 192
    · subst e192; rw [ha, v193]; norm_num [Lq137] <;> linarith [W192]
    by_cases e196 : k = 196
    · subst e196; rw [ha, v197]; norm_num [Lq137] <;> linarith [W196]
    by_cases e204 : k = 204
    · subst e204; rw [ha, v205]; norm_num [Lq137] <;> linarith [W204]
    by_cases e220 : k = 220
    · subst e220; rw [ha, v221]; norm_num [Lq137] <;> linarith [W220]
    by_cases e228 : k = 228
    · subst e228; rw [ha, v229]; norm_num [Lq137] <;> linarith [W228]
    by_cases e232 : k = 232
    · subst e232; rw [ha, v233]; norm_num [Lq137] <;> linarith [W232]
    by_cases e244 : k = 244
    · subst e244; rw [ha, v245]; norm_num [Lq137] <;> linarith [W244]
    by_cases e260 : k = 260
    · subst e260; rw [ha, v261]; norm_num [Lq137] <;> linarith [W260]
    by_cases e264 : k = 264
    · subst e264; rw [ha, v265]; norm_num [Lq137] <;> linarith [W264]
    by_cases e288 : k = 288
    · subst e288; rw [ha, v289]; norm_num [Lq137] <;> linarith [W288]
    by_cases e292 : k = 292
    · subst e292; rw [ha, v293]; norm_num [Lq137] <;> linarith [W292]
    by_cases e304 : k = 304
    · subst e304; rw [ha, v305]; norm_num [Lq137] <;> linarith [W304]
    by_cases e316 : k = 316
    · subst e316; rw [ha, v317]; norm_num [Lq137] <;> linarith [W316]
    by_cases e352 : k = 352
    · subst e352; rw [ha, v353]; norm_num [Lq137] <;> linarith [W352]
    by_cases e360 : k = 360
    · subst e360; rw [ha, v361]; norm_num [Lq137] <;> linarith [W360]
    by_cases e364 : k = 364
    · subst e364; rw [ha, v365]; norm_num [Lq137] <;> linarith [W364]
    by_cases e376 : k = 376
    · subst e376; rw [ha, v377]; norm_num [Lq137] <;> linarith [W376]
    by_cases e388 : k = 388
    · subst e388; rw [ha, v389]; norm_num [Lq137] <;> linarith [W388]
    by_cases e400 : k = 400
    · subst e400; rw [ha, v401]; norm_num [Lq137] <;> linarith [W400]
    by_cases e408 : k = 408
    · subst e408; rw [ha, v409]; norm_num [Lq137] <;> linarith [W408]
    by_cases e420 : k = 420
    · subst e420; rw [ha, v421]; norm_num [Lq137] <;> linarith [W420]
    by_cases e424 : k = 424
    · subst e424; rw [ha, v425]; norm_num [Lq137] <;> linarith [W424]
    by_cases e444 : k = 444
    · subst e444; rw [ha, v445]; norm_num [Lq137] <;> linarith [W444]
    by_cases e448 : k = 448
    · subst e448; rw [ha, v449]; norm_num [Lq137] <;> linarith [W448]
    by_cases e456 : k = 456
    · subst e456; rw [ha, v457]; norm_num [Lq137] <;> linarith [W456]
    by_cases e484 : k = 484
    · subst e484; rw [ha, v485]; norm_num [Lq137] <;> linarith [W484]
    by_cases e504 : k = 504
    · subst e504; rw [ha, v505]; norm_num [Lq137] <;> linarith [W504]
    by_cases e508 : k = 508
    · subst e508; rw [ha, v509]; norm_num [Lq137] <;> linarith [W508]
    by_cases e528 : k = 528
    · subst e528; rw [ha, v529]; norm_num [Lq137] <;> linarith [W528]
    by_cases e540 : k = 540
    · subst e540; rw [ha, v541]; norm_num [Lq137] <;> linarith [W540]
    by_cases e568 : k = 568
    · subst e568; rw [ha, v569]; norm_num [Lq137] <;> linarith [W568]
    by_cases e576 : k = 576
    · subst e576; rw [ha, v577]; norm_num [Lq137] <;> linarith [W576]
    by_cases e600 : k = 600
    · subst e600; rw [ha, v601]; norm_num [Lq137] <;> linarith [W600]
    by_cases e604 : k = 604
    · subst e604; rw [ha, v605]; norm_num [Lq137] <;> linarith [W604]
    by_cases e612 : k = 612
    · subst e612; rw [ha, v613]; norm_num [Lq137] <;> linarith [W612]
    by_cases e616 : k = 616
    · subst e616; rw [ha, v617]; norm_num [Lq137] <;> linarith [W616]
    by_cases e624 : k = 624
    · subst e624; rw [ha, v625]; norm_num [Lq137] <;> linarith [W624]
    by_cases e628 : k = 628
    · subst e628; rw [ha, v629]; norm_num [Lq137] <;> linarith [W628]
    by_cases e652 : k = 652
    · subst e652; rw [ha, v653]; norm_num [Lq137] <;> linarith [W652]
    by_cases e676 : k = 676
    · subst e676; rw [ha, v677]; norm_num [Lq137] <;> linarith [W676]
    by_cases e696 : k = 696
    · subst e696; rw [ha, v697]; norm_num [Lq137] <;> linarith [W696]
    by_cases e700 : k = 700
    · subst e700; rw [ha, v701]; norm_num [Lq137] <;> linarith [W700]
    by_cases e708 : k = 708
    · subst e708; rw [ha, v709]; norm_num [Lq137] <;> linarith [W708]
    by_cases e724 : k = 724
    · subst e724; rw [ha, v725]; norm_num [Lq137] <;> linarith [W724]
    by_cases e728 : k = 728
    · subst e728; rw [ha, v729]; norm_num [Lq137] <;> linarith [W728]
    by_cases e732 : k = 732
    · subst e732; rw [ha, v733]; norm_num [Lq137] <;> linarith [W732]
    by_cases e744 : k = 744
    · subst e744; rw [ha, v745]; norm_num [Lq137] <;> linarith [W744]
    by_cases e756 : k = 756
    · subst e756; rw [ha, v757]; norm_num [Lq137] <;> linarith [W756]
    by_cases e760 : k = 760
    · subst e760; rw [ha, v761]; norm_num [Lq137] <;> linarith [W760]
    by_cases e764 : k = 764
    · subst e764; rw [ha, v765]; norm_num [Lq137] <;> linarith [W764]
    by_cases e768 : k = 768
    · subst e768; rw [ha, v769]; norm_num [Lq137] <;> linarith [W768]
    by_cases e772 : k = 772
    · subst e772; rw [ha, v773]; norm_num [Lq137] <;> linarith [W772]
    by_cases e784 : k = 784
    · subst e784; rw [ha, v785]; norm_num [Lq137] <;> linarith [W784]
    by_cases e808 : k = 808
    · subst e808; rw [ha, v809]; norm_num [Lq137] <;> linarith [W808]
    by_cases e820 : k = 820
    · subst e820; rw [ha, v821]; norm_num [Lq137] <;> linarith [W820]
    by_cases e832 : k = 832
    · subst e832; rw [ha, v833]; norm_num [Lq137] <;> linarith [W832]
    by_cases e852 : k = 852
    · subst e852; rw [ha, v853]; norm_num [Lq137] <;> linarith [W852]
    by_cases e856 : k = 856
    · subst e856; rw [ha, v857]; norm_num [Lq137] <;> linarith [W856]
    by_cases e864 : k = 864
    · subst e864; rw [ha, v865]; norm_num [Lq137] <;> linarith [W864]
    by_cases e900 : k = 900
    · subst e900; rw [ha, v901]; norm_num [Lq137] <;> linarith [W900]
    by_cases e904 : k = 904
    · subst e904; rw [ha, v905]; norm_num [Lq137] <;> linarith [W904]
    by_cases e928 : k = 928
    · subst e928; rw [ha, v929]; norm_num [Lq137] <;> linarith [W928]
    by_cases e936 : k = 936
    · subst e936; rw [ha, v937]; norm_num [Lq137] <;> linarith [W936]
    by_cases e940 : k = 940
    · subst e940; rw [ha, v941]; norm_num [Lq137] <;> linarith [W940]
    by_cases e952 : k = 952
    · subst e952; rw [ha, v953]; norm_num [Lq137] <;> linarith [W952]
    by_cases e960 : k = 960
    · subst e960; rw [ha, v961]; norm_num [Lq137] <;> linarith [W960]
    by_cases e964 : k = 964
    · subst e964; rw [ha, v965]; norm_num [Lq137] <;> linarith [W964]
    by_cases e976 : k = 976
    · subst e976; rw [ha, v977]; norm_num [Lq137] <;> linarith [W976]
    by_cases e980 : k = 980
    · subst e980; rw [ha, v981]; norm_num [Lq137] <;> linarith [W980]
    by_cases e984 : k = 984
    · subst e984; rw [ha, v985]; norm_num [Lq137] <;> linarith [W984]
    by_cases e1008 : k = 1008
    · subst e1008; rw [ha, v1009]; norm_num [Lq137] <;> linarith [W1008]
    by_cases e1012 : k = 1012
    · subst e1012; rw [ha, v1013]; norm_num [Lq137] <;> linarith [W1012]
    by_cases e1016 : k = 1016
    · subst e1016; rw [ha, v1017]; norm_num [Lq137] <;> linarith [W1016]
    by_cases e1020 : k = 1020
    · subst e1020; rw [ha, v1021]; norm_num [Lq137] <;> linarith [W1020]
    by_cases e1032 : k = 1032
    · subst e1032; rw [ha, v1033]; norm_num [Lq137] <;> linarith [W1032]
    by_cases e1036 : k = 1036
    · subst e1036; rw [ha, v1037]; norm_num [Lq137] <;> linarith [W1036]
    by_cases e1048 : k = 1048
    · subst e1048; rw [ha, v1049]; norm_num [Lq137] <;> linarith [W1048]
    by_cases e1052 : k = 1052
    · subst e1052; rw [ha, v1053]; norm_num [Lq137] <;> linarith [W1052]
    by_cases e1060 : k = 1060
    · subst e1060; rw [ha, v1061]; norm_num [Lq137] <;> linarith [W1060]
    by_cases e1072 : k = 1072
    · subst e1072; rw [ha, v1073]; norm_num [Lq137] <;> linarith [W1072]
    have eL : Lq137 k = 0 := by simp [Lq137, e0, e8, e12, e24, e36, e40, e44, e48, e52, e60, e64, e72, e88, e96, e100, e120, e124, e148, e152, e156, e172, e180, e184, e192, e196, e204, e220, e228, e232, e244, e260, e264, e288, e292, e304, e316, e352, e360, e364, e376, e388, e400, e408, e420, e424, e444, e448, e456, e484, e504, e508, e528, e540, e568, e576, e600, e604, e612, e616, e624, e628, e652, e676, e696, e700, e708, e724, e728, e732, e744, e756, e760, e764, e768, e772, e784, e808, e820, e832, e852, e856, e864, e900, e904, e928, e936, e940, e952, e960, e964, e976, e980, e984, e1008, e1012, e1016, e1020, e1032, e1036, e1048, e1052, e1060, e1072]
    rw [eL]; push_cast
    refine mul_nonneg ?_ (hw0 k)
    rw [ha]
    exact_mod_cast cn137 (k + 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hs : ∑ k ∈ Finset.range 1099, ((Lq137 k : ℚ) : ℝ) = ((((811458523 / 1000000 : ℚ) : ℚ) : ℚ) : ℝ) := by
    rw [← Rat.cast_sum, Lsum137]
  have hS : (((((811458523 / 1000000 : ℚ) : ℚ) : ℚ) : ℝ)) = (811458523 / 1000000 : ℝ) := by norm_num
  have := Finset.sum_le_sum hterm
  rw [hs, hS] at this
  show (400 : ℝ) ≤ ∑ k ∈ Finset.range 1099, a k * w k
  linarith

theorem tail137 (c : ℝ) (h : (81 / 10000 : ℝ) ≤ c) :
    (4 / (c ^ 3 * ((((1099 : ℕ) : ℝ)) + 1))) * Real.exp (-c) ^ (1099 + 1) * (1 - Real.exp (-c))⁻¹ < 400 := by
  have hc0 : (0 : ℝ) < (81 / 10000 : ℝ) := by norm_num
  have hc : 0 < c := lt_of_lt_of_le hc0 h
  have hr : Real.exp (-c) ≤ 1 / (1 + (81 / 10000 : ℝ) + (81 / 10000 : ℝ) ^ 2 / 2) :=
    le_trans (Real.exp_le_exp.2 (by linarith)) (expneg_le_quad _ hc0.le)
  have hpos : (0 : ℝ) < 1 - 1 / (1 + (81 / 10000 : ℝ) + (81 / 10000 : ℝ) ^ 2 / 2) := by norm_num
  have h1 : 1 - 1 / (1 + (81 / 10000 : ℝ) + (81 / 10000 : ℝ) ^ 2 / 2) ≤ 1 - Real.exp (-c) := by linarith
  have hC : 4 / (c ^ 3 * ((((1099 : ℕ) : ℝ)) + 1)) ≤ 4 / ((81 / 10000 : ℝ) ^ 3 * ((((1099 : ℕ) : ℝ)) + 1)) := by
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    gcongr
  have hE : 0 ≤ Real.exp (-c) := (Real.exp_pos _).le
  have hP : Real.exp (-c) ^ (1099 + 1) ≤ (1 / (1 + (81 / 10000 : ℝ) + (81 / 10000 : ℝ) ^ 2 / 2)) ^ (1099 + 1) :=
    pow_le_pow_left₀ hE hr _
  have hI : (1 - Real.exp (-c))⁻¹ ≤ (1 - 1 / (1 + (81 / 10000 : ℝ) + (81 / 10000 : ℝ) ^ 2 / 2))⁻¹ := inv_anti₀ hpos h1
  have hI0 : 0 ≤ (1 - Real.exp (-c))⁻¹ := inv_nonneg.2 (by linarith)
  refine lt_of_le_of_lt (mul_le_mul (mul_le_mul hC hP (by positivity) (by positivity)) hI hI0 (by positivity)) ?_
  rw [show (1099 + 1 : ℕ) = 25 * 44 from rfl, pow_mul]
  norm_num

theorem cb137 : (4053719 / 500000000 : ℝ) ≤ (2 * Real.pi / Real.sqrt 600608) ∧ (2 * Real.pi / Real.sqrt 600608) ≤ (2026863 / 250000000 : ℝ) := by
  have hs1 : (774989 / 1000 : ℝ) ≤ Real.sqrt 600608 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hs2 : Real.sqrt 600608 ≤ (77499 / 100 : ℝ) := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hp1 := Real.pi_gt_d6
  have hp2 := Real.pi_lt_d6
  have hs0 : 0 < Real.sqrt 600608 := by positivity
  constructor
  · rw [le_div_iff₀ hs0]; nlinarith
  · rw [div_le_iff₀ hs0]; nlinarith

/-- **E137 BRIDGE** (y² = x³ − 137²x, root number +1): a meromorphic continuation L of the Hasse-Weil L-series,
    an entire completed Λ = G · L with G analytic and nonzero at 1, the functional equation Λ(2 − s) = Λ(s),
    and Λ''(1) ≠ 0 (Λ''(1) = 2 ∫_(1,∞) log² t · F t ≥ 800, kernel-checked head + tail certificate). -/
theorem E137_bridge : ∃ L Λ G : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation (EnT41.EnQ 137).toAffine L ∧
    AnalyticAt ℂ L 1 ∧ AnalyticAt ℂ G 1 ∧ G 1 ≠ 0 ∧ (∀ s, Λ s = G s * L s) ∧ AnalyticAt ℂ Λ 1 ∧
    (∀ s, Λ (2 - s) = Λ s) ∧ iteratedDeriv 2 Λ 1 ≠ 0 := by
  obtain ⟨Fr, M, κ, c, d, Gr, hMv, hcv, hM, hκ, hc, hd, hcont, hFE, hdec, hser, hGr, hGr0, hmatch⟩ :=
    E137_package_c
  obtain ⟨P, Gp, F, hfg, h0, hg, hk, he, hGp, hGp0, hm, hF, hcF, hFEF, hserF⟩ :=
    plus_pair_of_scaled_kernel Fr M κ c hM hκ (fun k => (((EnT41.EnQ 137).LFunction (k + 1) : ℤ) : ℝ))
      (EnT41.EnQ 137).toAffine.LSeries Gr hcont hFE hd hdec hser hGr hGr0 hmatch
  have hΛ : Differentiable ℂ P.Λ := fun s => P.differentiableAt_Λ (Or.inr h0) (Or.inr hg)
  obtain ⟨L, G, hL, hL1, hGa, hG1, hΛGL⟩ := split_LG (EnT41.EnQ 137) P.Λ Gp hΛ hGp (hGp0 1 (by norm_num))
    (fun s hs => hGp0 s (by linarith)) hm
  refine ⟨L, P.Λ, G, hL, hL1, hGa, hG1, hΛGL, hΛ.analyticAt 1, plus_FE P hfg h0 hg hk he, ?_⟩
  obtain ⟨hint, hd2⟩ := iteratedDeriv_two_Λ P h0 hg F hF hcF
  rw [hd2, logsq_half F hFEF hint]
  have hM0 : M = 600608 := by rw [hMv]; norm_num
  have hcc : c = 2 * Real.pi / Real.sqrt 600608 := by rw [hcv, hM0]
  obtain ⟨hc1, hc2⟩ := cb137
  rw [← hcc] at hc1 hc2
  have ha : ∀ k : ℕ, |(((EnT41.EnQ 137).LFunction (k + 1) : ℤ) : ℝ)| ≤ ((k : ℝ) + 1) ^ 2 := by
    intro k
    have h := E137_abs_le_sq (k + 1)
    have h' : |(((EnT41.EnQ 137).LFunction (k + 1) : ℤ) : ℝ)| ≤ (((k + 1 : ℕ) : ℤ) : ℝ) ^ 2 := by exact_mod_cast h
    simpa using h'
  have hpos := logsq_pos_of_cert F (fun k => (((EnT41.EnQ 137).LFunction (k + 1) : ℤ) : ℝ)) c hc ha
    (fun t ht => hserF t (by linarith)) 1099 400 (head137 c hc1 hc2) (tail137 c (by linarith))
  have h2 : (0 : ℝ) < 2 * ∫ t in Ioi (1 : ℝ), Real.log t ^ 2 * F t := by linarith
  exact_mod_cast h2.ne'

end B137

#print axioms B137.head137
#print axioms B137.tail137
#print axioms B137.E137_bridge
