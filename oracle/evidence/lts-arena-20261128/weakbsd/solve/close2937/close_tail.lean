
/-! ===== CLOSE 29/37: weak BSD for y² = x³ − 841x and y² = x³ − 1369x. ===== -/
section Close2937
open Filter Asymptotics

/-- The peer's En_real_kernel, with the values of M and c exposed (same proof). -/
theorem En_real_kernel_c (n : ℕ) (hn : n.Prime ∧ n % 8 = 5) (W E : WeierstrassCurve ℚ)
    (hW : ∀ m : ℕ, m ≠ 0 → W.LFunction m = jacobiSym (m : ℤ) n * E.LFunction m)
    (hE : ∀ m : ℕ, E.LFunction m = hcE m) :
    ∃ (Fr : ℝ → ℝ) (M κ c : ℝ), M = 2 * ((4 * n : ℕ) : ℝ) ^ 2 ∧ c = 2 * Real.pi / Real.sqrt M ∧
      0 < M ∧ κ ≠ 0 ∧ 0 < c ∧
      (∀ x : ℝ, 0 < x → Fr (1 / x) = -(M * x ^ 2) * Fr (M * x)) ∧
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
    have h := En_qseries_L n hn W E hW hE (x := y / M) (by positivity)
    rw [show 2 * ((4 * n : ℕ) : ℝ) ^ 2 * (y / M) = y by rw [hMdef]; field_simp] at h
    rw [h, hFr]
    push_cast
    try rfl
  refine ⟨Fr, M, 1 / ((4 * n : ℕ) : ℝ), 2 * Real.pi / Real.sqrt M, hMdef, rfl, hM, by positivity,
    by positivity, ?_, ?_, key⟩
  · intro x hx
    have hFE := fam_kernel_FE_v8 n hn hx
    rw [key _ (by positivity), key _ (by positivity), ← hMdef] at hFE
    have : ((Fr (1 / x) : ℝ) : ℂ) = ((-(M * x ^ 2) * Fr (M * x) : ℝ) : ℂ) := by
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

open HurwitzZeta MeasureTheory Set in
/-- The peer's En_analytic_package with M and c exposed (same proof, via En_real_kernel_c). -/
theorem En_analytic_package_c (n : ℕ) (hn : n.Prime ∧ n % 8 = 5) (W E : WeierstrassCurve ℚ)
    (hW : ∀ m : ℕ, m ≠ 0 → W.LFunction m = jacobiSym (m : ℤ) n * E.LFunction m)
    (hE : ∀ m : ℕ, E.LFunction m = hcE m) (hL : ∀ m : ℕ, |W.LFunction m| ≤ (m : ℤ) ^ 2) :
    ∃ (Fr : ℝ → ℝ) (M κ c d : ℝ) (Gr : ℂ → ℂ),
      M = 2 * ((4 * n : ℕ) : ℝ) ^ 2 ∧ c = 2 * Real.pi / Real.sqrt M ∧
      0 < M ∧ κ ≠ 0 ∧ 0 < c ∧ 0 < d ∧ ContinuousOn Fr (Set.Ioi 0) ∧
      (∀ x : ℝ, 0 < x → Fr (1 / x) = -(M * x ^ 2) * Fr (M * x)) ∧
      ((fun x => Fr x) =O[atTop] (fun x => Real.exp (-d * x))) ∧
      (∀ x : ℝ, 0 < x → Fr x = κ * ∑' k : ℕ, ((W.LFunction (k + 1) : ℤ) : ℝ) *
        Real.exp (-(c / Real.sqrt M * (k + 1) * x))) ∧
      Differentiable ℂ Gr ∧ Gr 1 ≠ 0 ∧
      (∀ s : ℂ, 3 / 2 < s.re → mellin (fun x => (Fr x : ℂ)) s * Gr s = W.toAffine.LSeries s) := by
  obtain ⟨Fr, M, κ, c, hMv, hcv, hM, hκ, hc, hFE, hser, key⟩ := En_real_kernel_c n hn W E hW hE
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
  · refine mul_ne_zero ?_ (GN_one_ne_zero n hn.1.pos)
    rw [Complex.cpow_def_of_ne_zero hA0]; exact Complex.exp_ne_zero _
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
      _ = _ := by rw [hc1, one_mul, En_hB n hn W E hW hE hs]

/-- |a_m(E_n)| ≤ m² for every prime n ≡ 5 mod 8 (twist of 32a by the Jacobi symbol). -/
theorem Fam_abs_le_sq (n : ℕ) (hn : n.Prime) (h8 : n % 8 = 5) (m : ℕ) :
    |(⟨0, 0, 0, -((n : ℚ) ^ 2), 0⟩ : WeierstrassCurve ℚ).LFunction m| ≤ (m : ℤ) ^ 2 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  rw [EnT.En_coeff_match n hn h8 m hm.ne', abs_mul]
  have hχ : |jacobiSym (m : ℤ) n| ≤ 1 := by
    rcases jacobiSym.trichotomy (m : ℤ) n with h | h | h <;> simp [h]
  have := E32_abs_le_sq m
  calc |jacobiSym (m : ℤ) n| * |E32Q.LFunction m| ≤ 1 * |E32Q.LFunction m| :=
        mul_le_mul_of_nonneg_right hχ (abs_nonneg _)
    _ ≤ (m : ℤ) ^ 2 := by linarith

/-- tail_general (weakbsd/solve/tailgen_tail.lean) with the coefficient bound as a hypothesis. -/
theorem tail_general_of_bound (W : WeierstrassCurve ℚ) (c : ℝ) (hc : 0 < c) (K : ℕ)
    (hL : ∀ m : ℕ, |W.LFunction m| ≤ (m : ℤ) ^ 2) :
    ∀ m, ∑ j ∈ Finset.range m, |((W.LFunction (j + K + 1) : ℤ) : ℝ)| *
      ∫ t in Set.Ioi (1 : ℝ), Real.log t * Real.exp (-(c * ((j + K : ℕ) + 1) * t)) ≤
      (4 / c ^ 2) * Real.exp (-c) ^ (K + 1) * (1 - Real.exp (-c))⁻¹ := by
  intro m
  set a : ℕ → ℝ := fun k => ((W.LFunction (k + 1) : ℤ) : ℝ) with ha_def
  have ha : ∀ k : ℕ, |a k| ≤ ((k : ℝ) + 1) ^ 2 := by
    intro k
    have h := hL (k + 1)
    have h' : |((W.LFunction (k + 1) : ℤ) : ℝ)| ≤ (((k + 1 : ℕ) : ℤ) : ℝ) ^ 2 := by exact_mod_cast h
    simpa [ha_def] using h'
  set r := Real.exp (-c) with hr
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := by
    rw [hr, ← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
  calc ∑ j ∈ Finset.range m, |((W.LFunction (j + K + 1) : ℤ) : ℝ)| *
        ∫ t in Set.Ioi (1 : ℝ), Real.log t * Real.exp (-(c * ((j + K : ℕ) + 1) * t))
      ≤ ∑ j ∈ Finset.range m, (4 / c ^ 2) * r ^ (j + K + 1) := by
        refine Finset.sum_le_sum fun j _ => ?_
        exact w1_env a c hc ha (j + K)
    _ = (4 / c ^ 2) * r ^ (K + 1) * ∑ j ∈ Finset.range m, r ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
    _ ≤ (4 / c ^ 2) * r ^ (K + 1) * (1 - r)⁻¹ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [← tsum_geometric_of_lt_one hr0 hr1]
        exact (summable_geometric_of_lt_one hr0 hr1).sum_le_tsum _ (fun j _ => pow_nonneg hr0 j)

/-- RANK ONE for y² = x³ − m²x from 2-torsion + descent ≤ 15 + a point with y ≠ 0 (E13 template). -/
theorem rank_one_family (W : WeierstrassCurve ℚ) [W.IsElliptic] (m : ℚ) (hW : W = ⟨0, 0, 0, -(m ^ 2), 0⟩)
    (hm0 : m ≠ 0) (hv : padicValRat 2 m = 0) (x y : ℚ) (hxy : W.toAffine.Nonsingular x y) (hy : y ≠ 0)
    (hq : Nat.card (W.toAffine.Point ⧸ (zsmulAddGroupHom (α := W.toAffine.Point) 2).range) ≤ 15) :
    Module.finrank ℤ W.toAffine.Point = 1 := by
  haveI : Module.Finite ℤ W.toAffine.Point := mordell_weil_Q W.toAffine
  obtain ⟨Pt, hPt⟩ := EnR.En_point_of_y_ne W m hW hm0 hv _ _ hxy hy
  obtain ⟨T2, hc, ht⟩ := En_two_torsion W m hm0 hW
  apply le_antisymm
  · have h1 := B1.two_pow_finrank_mul_card_le W.toAffine.Point T2 ht
    rw [hc] at h1
    have h2 := h1.trans hq
    by_contra hr
    push_neg at hr
    have : 2 ^ 2 ≤ 2 ^ Module.finrank ℤ W.toAffine.Point := Nat.pow_le_pow_right (by norm_num) hr
    omega
  · by_contra h0
    push_neg at h0
    have h00 : Module.finrank ℤ W.toAffine.Point = 0 := by omega
    rw [Module.finrank_eq_zero_iff] at h00
    obtain ⟨a, ha, haP⟩ := h00 Pt
    exact hPt a ha haP

/-- ANALYTIC ORDER ONE + RANK ONE ⇒ WeakBSD, for E_n (n prime ≡ 5 mod 8), given a head certificate. -/
theorem weakBSD_family (n : ℕ) (hn : n.Prime ∧ n % 8 = 5) (W : WeierstrassCurve ℚ)
    (hWn : W = ⟨0, 0, 0, -((n : ℚ) ^ 2), 0⟩) (M0 : ℝ) (hM0 : 2 * ((4 * n : ℕ) : ℝ) ^ 2 = M0)
    (hhead : ∃ (K : ℕ) (lo : ℝ),
      lo ≤ ∑ k ∈ Finset.range K, ((W.LFunction (k + 1) : ℤ) : ℝ) *
        ∫ t in Set.Ioi (1 : ℝ), Real.log t * Real.exp (-((2 * Real.pi / Real.sqrt M0) * (k + 1) * t)) ∧
      (4 / (2 * Real.pi / Real.sqrt M0) ^ 2) * Real.exp (-(2 * Real.pi / Real.sqrt M0)) ^ (K + 1) *
        (1 - Real.exp (-(2 * Real.pi / Real.sqrt M0)))⁻¹ < lo)
    (hr : Module.finrank ℤ W.toAffine.Point = 1) :
    WeierstrassCurve.Affine.NumberField.WeakBSD W.toAffine := by
  have hW' : ∀ m : ℕ, m ≠ 0 → W.LFunction m = jacobiSym (m : ℤ) n * E32Q.LFunction m := by
    intro m hm; rw [hWn]; exact EnT.En_coeff_match n hn.1 hn.2 m hm
  have hE : ∀ m : ℕ, E32Q.LFunction m = hcE m := fun m => E32_LFunction_eq_hc m
  have hL : ∀ m : ℕ, |W.LFunction m| ≤ (m : ℤ) ^ 2 := by
    intro m; rw [hWn]; exact Fam_abs_le_sq n hn.1 hn.2 m
  obtain ⟨Fr, M, κ, c, d, Gr, hMv, hcv, hM, hκ, hc, hd, hcont, hFE, hdec, hser, hGr, hGr1, hmatch⟩ :=
    En_analytic_package_c n hn W E32Q hW' hE hL
  obtain ⟨K, lo, hhd, hlt⟩ := hhead
  have hcc : c = 2 * Real.pi / Real.sqrt M0 := by rw [hcv, hMv, hM0]
  subst hcc
  obtain ⟨P, G, F, hfg, h0, hg, hk, he, hG, hG1, hm, hF, hFEF, hint, hserF⟩ :=
    pair_of_scaled_kernel Fr M κ _ hM hκ hc (fun k => ((W.LFunction (k + 1) : ℤ) : ℝ)) W.toAffine.LSeries Gr
      hcont hFE hd hdec hser hGr hGr1 hmatch
  have ha : ∀ k : ℕ, |((W.LFunction (k + 1) : ℤ) : ℝ)| ≤ ((k : ℝ) + 1) ^ 2 := by
    intro k
    have h := hL (k + 1)
    have h' : |((W.LFunction (k + 1) : ℤ) : ℝ)| ≤ (((k + 1 : ℕ) : ℤ) : ℝ) ^ 2 := by exact_mod_cast h
    simpa using h'
  have hord : meromorphicOrderAt P.Λ 1 = 1 :=
    rank_one_of_T_cert P hfg h0 hg hk he F hF hFEF hint (fun k => ((W.LFunction (k + 1) : ℤ) : ℝ)) _ hc ha hserF
      K lo _ hhd (tail_general_of_bound W _ hc K hL) hlt
  have hΛ : Differentiable ℂ P.Λ := fun s => P.differentiableAt_Λ (Or.inr h0) (Or.inr hg)
  exact weakBSD_of_order_one W P.Λ G hΛ hG hm hord hG1 hr

-- n = 29

instance E29_isElliptic : (⟨0, 0, 0, -(29 ^ 2 : ℚ), 0⟩ : WeierstrassCurve ℚ).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff]; norm_num [WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]

theorem E29_rank_one :
    Module.finrank ℤ (⟨0, 0, 0, -(29 ^ 2 : ℚ), 0⟩ : WeierstrassCurve ℚ).toAffine.Point = 1 := by
  have hv : padicValRat 2 (29 : ℚ) = 0 := by
    rw [show (29 : ℚ) = ((29 : ℕ) : ℚ) by norm_num, padicValRat.of_nat]
    simp [padicValNat.eq_zero_of_not_dvd (show ¬ 2 ∣ 29 by norm_num)]
  have hns : (⟨0, 0, 0, -(29 ^ 2 : ℚ), 0⟩ : WeierstrassCurve ℚ).toAffine.Nonsingular
      (142129 / 4900) (1082367 / 343000) := by
    rw [WeierstrassCurve.Affine.nonsingular_iff]
    refine ⟨by rw [WeierstrassCurve.Affine.equation_iff]; norm_num, ?_⟩
    left; norm_num
  have hq := E29Desc.E29_descent_bound15
  rw [show (⟨0, 0, 0, -841, 0⟩ : WeierstrassCurve ℚ) = ⟨0, 0, 0, -(29 ^ 2 : ℚ), 0⟩ by norm_num] at hq
  exact rank_one_family _ 29 rfl (by norm_num) hv _ _ hns (by norm_num) hq

/-- **WEAK BSD FOR y² = x³ − 841x (n = 29), unconditional.** -/
theorem E29_weakBSD :
    WeierstrassCurve.Affine.NumberField.WeakBSD (⟨0, 0, 0, -(29 ^ 2 : ℚ), 0⟩ : WeierstrassCurve ℚ).toAffine :=
  weakBSD_family 29 ⟨by norm_num, by norm_num⟩ _ (by norm_num) 26912 (by norm_num) E29_head E29_rank_one

-- n = 37

instance E37_isElliptic : (⟨0, 0, 0, -(37 ^ 2 : ℚ), 0⟩ : WeierstrassCurve ℚ).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff]; norm_num [WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]

theorem E37_rank_one :
    Module.finrank ℤ (⟨0, 0, 0, -(37 ^ 2 : ℚ), 0⟩ : WeierstrassCurve ℚ).toAffine.Point = 1 := by
  have hv : padicValRat 2 (37 : ℚ) = 0 := by
    rw [show (37 : ℚ) = ((37 : ℕ) : ℚ) by norm_num, padicValRat.of_nat]
    simp [padicValNat.eq_zero_of_not_dvd (show ¬ 2 ∣ 37 by norm_num)]
  have hns : (⟨0, 0, 0, -(37 ^ 2 : ℚ), 0⟩ : WeierstrassCurve ℚ).toAffine.Nonsingular
      (-1764 / 21025) (32672766 / 3048625) := by
    rw [WeierstrassCurve.Affine.nonsingular_iff]
    refine ⟨by rw [WeierstrassCurve.Affine.equation_iff]; norm_num, ?_⟩
    left; norm_num
  have hq := E37Desc.E37_descent_bound15
  rw [show (⟨0, 0, 0, -1369, 0⟩ : WeierstrassCurve ℚ) = ⟨0, 0, 0, -(37 ^ 2 : ℚ), 0⟩ by norm_num] at hq
  exact rank_one_family _ 37 rfl (by norm_num) hv _ _ hns (by norm_num) hq

/-- **WEAK BSD FOR y² = x³ − 1369x (n = 37), unconditional.** -/
theorem E37_weakBSD :
    WeierstrassCurve.Affine.NumberField.WeakBSD (⟨0, 0, 0, -(37 ^ 2 : ℚ), 0⟩ : WeierstrassCurve ℚ).toAffine :=
  weakBSD_family 37 ⟨by norm_num, by norm_num⟩ _ (by norm_num) 43808 (by norm_num) E37_head E37_rank_one

end Close2937

#print axioms E29_rank_one
#print axioms E29_weakBSD
#print axioms E37_rank_one
#print axioms E37_weakBSD
