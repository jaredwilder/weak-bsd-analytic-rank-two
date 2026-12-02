

/-! ===== E13 CLOSE: rank one (2-torsion + descent + infinite-order point) and analytic order one
    (E13_kernel_cert) assembled into WeakBSD for y² = x³ − 169x. ===== -/
section E13Close

theorem E13Q_eq_family : E13Q = ⟨0, 0, 0, -((13 : ℚ) ^ 2), 0⟩ := by
  unfold E13Q; norm_num

instance E13Q_isElliptic : E13Q.IsElliptic := by
  rw [show E13Q = (⟨0, 0, 0, -169, 0⟩ : WeierstrassCurve ℚ) from rfl]; infer_instance

theorem E13_point_ns : E13Q.toAffine.Nonsingular (-36 / 25) (1938 / 125) := by
  rw [WeierstrassCurve.Affine.nonsingular_iff]
  refine ⟨by rw [WeierstrassCurve.Affine.equation_iff]; simp [E13Q]; norm_num, ?_⟩
  left; simp [E13Q]; norm_num

theorem E13_rank_one : Module.finrank ℤ E13Q.toAffine.Point = 1 := by
  haveI : Module.Finite ℤ E13Q.toAffine.Point := mordell_weil_Q E13Q.toAffine
  have hv13 : padicValRat 2 (13 : ℚ) = 0 := by
    rw [show (13 : ℚ) = ((13 : ℕ) : ℚ) by norm_num, padicValRat.of_nat]
    simp [padicValNat.eq_zero_of_not_dvd (show ¬ 2 ∣ 13 by norm_num)]
  obtain ⟨Pt, hPt⟩ := EnR.En_point_of_y_ne E13Q 13 E13Q_eq_family (by norm_num) hv13 _ _ E13_point_ns
    (by norm_num)
  obtain ⟨T2, hc, ht⟩ := En_two_torsion E13Q 13 (by norm_num) E13Q_eq_family
  have hq : Nat.card (E13Q.toAffine.Point ⧸ (zsmulAddGroupHom (α := E13Q.toAffine.Point) 2).range) ≤ 15 :=
    E13Desc.E13_descent_bound15
  apply le_antisymm
  · have h1 := B1.two_pow_finrank_mul_card_le E13Q.toAffine.Point T2 ht
    rw [hc] at h1
    have h2 := h1.trans hq
    by_contra hr
    push_neg at hr
    have : 2 ^ 2 ≤ 2 ^ Module.finrank ℤ E13Q.toAffine.Point := Nat.pow_le_pow_right (by norm_num) hr
    omega
  · by_contra h0
    push_neg at h0
    have h00 : Module.finrank ℤ E13Q.toAffine.Point = 0 := by omega
    rw [Module.finrank_eq_zero_iff] at h00
    obtain ⟨a, ha, haP⟩ := h00 Pt
    exact hPt a ha haP

/-- **WEAK BSD FOR y² = x³ − 169x (E13), unconditional.** -/
theorem E13_weakBSD : WeierstrassCurve.Affine.NumberField.WeakBSD E13Q.toAffine := by
  obtain ⟨Fr, M, κ, c, d, Gr, K, lo, T, hM, hκ, hc, hd, hcont, hFE, hdec, hser, hGr, hGr1, hmatch, hhead,
    htail, hlt⟩ := E13_kernel_cert E13Q rfl
  obtain ⟨P, G, F, hfg, h0, hg, hk, he, hG, hG1, hm, hF, hFEF, hint, hserF⟩ :=
    pair_of_scaled_kernel Fr M κ c hM hκ hc (fun k => ((E13Q.LFunction (k + 1) : ℤ) : ℝ)) E13Q.toAffine.LSeries Gr
      hcont hFE hd hdec hser hGr hGr1 hmatch
  have ha : ∀ k : ℕ, |((E13Q.LFunction (k + 1) : ℤ) : ℝ)| ≤ ((k : ℝ) + 1) ^ 2 := by
    intro k
    have h := E13_abs_le_sq (k + 1)
    have h' : |((E13Q.LFunction (k + 1) : ℤ) : ℝ)| ≤ (((k + 1 : ℕ) : ℤ) : ℝ) ^ 2 := by exact_mod_cast h
    simpa using h'
  have hord : meromorphicOrderAt P.Λ 1 = 1 :=
    rank_one_of_T_cert P hfg h0 hg hk he F hF hFEF hint (fun k => ((E13Q.LFunction (k + 1) : ℤ) : ℝ)) c hc ha hserF
      K lo T hhead htail hlt
  have hΛ : Differentiable ℂ P.Λ := fun s => P.differentiableAt_Λ (Or.inr h0) (Or.inr hg)
  exact weakBSD_of_order_one E13Q P.Λ G hΛ hG hm hord hG1 E13_rank_one

end E13Close

#print axioms E13_rank_one
#print axioms E13_weakBSD
