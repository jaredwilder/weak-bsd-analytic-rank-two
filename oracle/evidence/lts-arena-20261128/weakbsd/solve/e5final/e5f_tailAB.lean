
/-! ## E5 FINAL: weak BSD for y^2 = x^3 - 25x from the kernel functional equation. -/
section E5Final
open HurwitzZeta Filter Asymptotics MeasureTheory Set

theorem E5F_mellinConvergent_of_zero (P : WeakFEPair ℂ) (h0 : P.f₀ = 0) (hg : P.g₀ = 0) (s : ℂ) :
    MellinConvergent P.f s := by
  have h := (P.isStrongFEPair_toStrongFEPair.hasMellin s).1
  unfold MellinConvergent at h ⊢
  refine h.congr_fun_ae ?_
  have hnull : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 1 := by
    simpa using (Set.countable_singleton (1 : ℝ)).ae_notMem volume
  filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae hnull] with x hx0 hx1
  congr 1
  show P.f_modif x = P.f x
  simp only [WeakFEPair.f_modif, h0, hg, sub_zero, smul_zero, Pi.add_apply]
  rcases lt_or_gt_of_ne hx1 with h | h
  · rw [indicator_of_notMem (by simp; linarith), indicator_of_mem (by exact ⟨hx0, h⟩)]; simp
  · rw [indicator_of_mem (by exact h), indicator_of_notMem (by simp; intro _; linarith)]; simp

theorem E5F_blkK_mc (r q : ℤ) (s : ℂ) : MellinConvergent (E5L.blkK r q) s :=
  E5F_mellinConvergent_of_zero (cmFEPairS ((((q : ℝ) / 20 : ℝ)) : UnitAddCircle)
    ((((r : ℝ) / 20 : ℝ)) : UnitAddCircle) 400 400 (by norm_num) (by norm_num)) rfl rfl s

theorem E5F_mellin_sum (s : ℂ) :
    mellin (fun t => ∑ i ∈ E5L.S5, (E5L.W5 i.1 i.2 : ℂ) * E5L.blkK i.1 i.2 t) s = E5L.Lam5 s := by
  rw [E5L.Lam5_eq]
  unfold mellin
  simp_rw [Finset.smul_sum]
  rw [integral_finset_sum]
  · refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← integral_const_mul]
    congr 1; funext t
    simp only [smul_eq_mul]; ring
  · intro i _
    have h := (E5F_blkK_mc i.1 i.2 s).const_smul (E5L.W5 i.1 i.2 : ℂ)
    unfold MellinConvergent at h
    refine h.congr_fun (fun t _ => ?_) measurableSet_Ioi
    simp only [smul_eq_mul]; try ring

noncomputable def Fr5 (x : ℝ) : ℝ := ∑ i ∈ E5L.S5, (E5L.W5 i.1 i.2 : ℝ) * (evenKernel ((((i.2 : ℝ) / 20 : ℝ)) : UnitAddCircle) x * oddKernel ((((i.1 : ℝ) / 20 : ℝ)) : UnitAddCircle) x)

theorem Fr5_cast400 (t : ℝ) :
    ((Fr5 (400 * t) : ℝ) : ℂ) = ∑ i ∈ E5L.S5, (E5L.W5 i.1 i.2 : ℂ) * E5L.blkK i.1 i.2 t := by
  simp only [Fr5, E5L.blkK, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_intCast]

theorem Fr5_mellin (s : ℂ) : mellin (fun x => ((Fr5 x : ℝ) : ℂ)) s = (400 : ℂ) ^ s * E5L.Lam5 s := by
  have h := mellin_comp_mul_left (fun x => ((Fr5 x : ℝ) : ℂ)) s (by norm_num : (0 : ℝ) < 400)
  simp only [Fr5_cast400] at h
  rw [E5F_mellin_sum, smul_eq_mul] at h
  have h4' : ((400 : ℝ) : ℂ) = (400 : ℂ) := by norm_num
  rw [h4'] at h
  have h4 : (400 : ℂ) ≠ 0 := by norm_num
  have hc : (400 : ℂ) ^ s * (400 : ℂ) ^ (-s) = 1 := by rw [← Complex.cpow_add _ _ h4]; simp
  rw [h, ← mul_assoc, hc, one_mul]

theorem E5F_LSeries_c5 (s : ℂ) :
    _root_.LSeries (fun n => (E5L.c5 n : ℂ)) s = E5Q.toAffine.LSeries s := by
  show _root_.LSeries (fun n => (E5L.c5 n : ℂ)) s = _root_.LSeries (fun n => ((E5Q.LFunction n : ℤ) : ℂ)) s
  unfold _root_.LSeries
  congr 1; funext n
  rcases eq_or_ne n 0 with rfl | hn
  · rw [LSeries.term_zero, LSeries.term_zero]
  · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, c5_eq_E5_LFunction n hn]

theorem Fr5_match (s : ℂ) (hs : 3 / 2 < s.re) :
    mellin (fun x => ((Fr5 x : ℝ) : ℂ)) s * ((400 : ℂ) ^ (-s) * E5L.G5 s) = E5Q.toAffine.LSeries s := by
  rw [Fr5_mellin]
  have h4 : (400 : ℂ) ≠ 0 := by norm_num
  have hc : (400 : ℂ) ^ s * (400 : ℂ) ^ (-s) = 1 := by rw [← Complex.cpow_add _ _ h4]; simp
  calc (400 : ℂ) ^ s * E5L.Lam5 s * ((400 : ℂ) ^ (-s) * E5L.G5 s)
      = ((400 : ℂ) ^ s * (400 : ℂ) ^ (-s)) * (E5L.Lam5 s * E5L.G5 s) := by ring
    _ = _root_.LSeries (fun n => (E5L.c5 n : ℂ)) s := by rw [hc, one_mul, E5L.E5_hB hs]
    _ = E5Q.toAffine.LSeries s := E5F_LSeries_c5 s

theorem Fr5_ser (x : ℝ) (hx : 0 < x) :
    Fr5 x = (1 / 20) * ∑' k : ℕ, ((E5Q.LFunction (k + 1) : ℤ) : ℝ) *
      Real.exp (-(2 * Real.pi / Real.sqrt 800 / Real.sqrt 800 * (k + 1) * x)) := by
  have hs : Real.sqrt 800 * Real.sqrt 800 = 800 := Real.mul_self_sqrt (by norm_num)
  have hT : (∑' k : ℕ, ((E5Q.LFunction (k + 1) : ℤ) : ℝ) *
      Real.exp (-(2 * Real.pi / Real.sqrt 800 / Real.sqrt 800 * (k + 1) * x))) =
      ∑' k : ℕ, ((E5L.c5 (k + 1) : ℤ) : ℝ) * Real.exp (-(Real.pi * ((k + 1 : ℕ) : ℝ) * (x / 400))) := by
    refine tsum_congr (fun k => ?_)
    rw [c5_eq_E5_LFunction (k + 1) (Nat.succ_ne_zero k), div_div, hs]
    congr 1; congr 1; push_cast; ring
  rw [hT]
  have H := E5L.F5_qseries_hasSum (x / 400) (by positivity)
  rw [show (400 : ℝ) * (x / 400) = x by ring] at H
  have h0 := H.summable.tsum_eq_zero_add
  rw [H.tsum_eq] at h0
  simp only [E5L.c5_zero, Int.cast_zero, zero_mul, zero_add] at h0
  unfold Fr5
  linear_combination (1 / 20 : ℝ) * h0

theorem Fr5_cont : ContinuousOn Fr5 (Ioi 0) := by
  have h := block_sum_continuousOn E5L.S5 (fun i => (E5L.W5 i.1 i.2 : ℝ))
    (fun i => ((((i.2 : ℝ) / 20 : ℝ)) : UnitAddCircle)) (fun i => ((((i.1 : ℝ) / 20 : ℝ)) : UnitAddCircle))
    1 1 one_pos one_pos
  refine h.congr (fun x _ => ?_)
  simp only [Fr5, one_mul]

theorem Fr5_decay : ∃ d > 0, (fun x => Fr5 x) =O[atTop] (fun x => Real.exp (-d * x)) := by
  obtain ⟨d, hd, h⟩ := block_sum_decay E5L.S5 (fun i => (E5L.W5 i.1 i.2 : ℝ))
    (fun i => ((((i.2 : ℝ) / 20 : ℝ)) : UnitAddCircle)) (fun i => ((((i.1 : ℝ) / 20 : ℝ)) : UnitAddCircle))
    1 one_pos
  exact ⟨d, hd, h.congr_left (fun x => by simp only [Fr5, one_mul])⟩

theorem Gr5_diff : Differentiable ℂ (fun s : ℂ => (400 : ℂ) ^ (-s) * E5L.G5 s) :=
  (differentiable_id.neg.const_cpow (Or.inl (by norm_num))).mul E5L.G5_differentiable

theorem Gr5_one : (400 : ℂ) ^ (-(1 : ℂ)) * E5L.G5 1 ≠ 0 := by
  refine mul_ne_zero ?_ ?_
  · rw [Complex.cpow_def_of_ne_zero (by norm_num)]; exact Complex.exp_ne_zero _
  · unfold E5L.G5; exact mul_ne_zero (by norm_num) (Gnorm_one_ne_zero _)

theorem E5_weakBSD_of_FE (hFE : ∀ x : ℝ, 0 < x → Fr5 (1 / x) = -(800 * x ^ 2) * Fr5 (800 * x)) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E5Q.toAffine := by
  obtain ⟨d, hd, hdec⟩ := Fr5_decay
  obtain ⟨P, G, F, hfg, h0, hg, hk, he, hG, hG1, hm, hF, hFEF, hint, hserF⟩ :=
    pair_of_scaled_kernel Fr5 800 (1 / 20) (2 * Real.pi / Real.sqrt 800) (by norm_num) (by norm_num)
      (by positivity) (fun k => ((E5Q.LFunction (k + 1) : ℤ) : ℝ)) (fun s => E5Q.toAffine.LSeries s)
      (fun s => (400 : ℂ) ^ (-s) * E5L.G5 s) Fr5_cont hFE hd hdec Fr5_ser Gr5_diff Gr5_one Fr5_match
  exact E5_weakBSD_of_pair P G hfg h0 hg hk he hG hG1 hm F hF hFEF hint hserF

end E5Final

#print axioms E5_weakBSD_of_FE
theorem E5F_block_inv (a b : UnitAddCircle) (x : ℝ) (hx : 0 < x) :
    evenKernel a (1 / x) * oddKernel b (1 / x) = x ^ 2 * (cosKernel a x * sinKernel b x) := by
  rw [evenKernel_functional_equation, oddKernel_functional_equation, one_div_one_div]
  have h1 : (1 / x) ^ ((1 : ℝ) / 2) * (1 / x) ^ ((3 : ℝ) / 2) = (x ^ (2 : ℝ))⁻¹ := by
    rw [← Real.rpow_add (by positivity), Real.div_rpow zero_le_one hx.le, Real.one_rpow, one_div]; norm_num
  have e : 1 / (1 / x) ^ ((1 : ℝ) / 2) * (1 / (1 / x) ^ ((3 : ℝ) / 2)) = x ^ (2 : ℝ) := by
    rw [div_mul_div_comm, one_mul, h1, one_div, inv_inv]
  have e2 : x ^ (2 : ℝ) = x ^ 2 := by norm_cast
  calc (1 / (1 / x) ^ ((1 : ℝ) / 2) * cosKernel a x) * (1 / (1 / x) ^ ((3 : ℝ) / 2) * sinKernel b x)
      = (1 / (1 / x) ^ ((1 : ℝ) / 2) * (1 / (1 / x) ^ ((3 : ℝ) / 2))) * (cosKernel a x * sinKernel b x) := by ring
    _ = x ^ 2 * (cosKernel a x * sinKernel b x) := by rw [e, e2]

/-- THE INVERSION STEP of the E_5 FE, any finite weighted family of theta blocks: the even/odd block sum at 1/x is x²
    times the cos/sin block sum at x. -/
theorem E5F_block_sum_inv {ι : Type*} (S : Finset ι) (w : ι → ℝ) (a b : ι → UnitAddCircle) (x : ℝ) (hx : 0 < x) :
    ∑ i ∈ S, w i * (evenKernel (a i) (1 / x) * oddKernel (b i) (1 / x))
      = x ^ 2 * ∑ i ∈ S, w i * (cosKernel (a i) x * sinKernel (b i) x) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [E5F_block_inv (a i) (b i) x hx]; ring

noncomputable def G5' (x : ℝ) : ℝ := ∑ i ∈ E5L.S5, (E5L.W5 i.1 i.2 : ℝ) * (cosKernel ((((i.2 : ℝ) / 20 : ℝ)) : UnitAddCircle) x * sinKernel ((((i.1 : ℝ) / 20 : ℝ)) : UnitAddCircle) x)

theorem Fr5_inv (x : ℝ) (hx : 0 < x) : Fr5 (1 / x) = x ^ 2 * G5' x :=
  E5F_block_sum_inv E5L.S5 (fun i => (E5L.W5 i.1 i.2 : ℝ)) (fun i => ((((i.2 : ℝ) / 20 : ℝ)) : UnitAddCircle))
    (fun i => ((((i.1 : ℝ) / 20 : ℝ)) : UnitAddCircle)) x hx

#print axioms Fr5_inv
