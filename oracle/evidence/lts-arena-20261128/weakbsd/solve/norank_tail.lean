

/-- RANK-ONE WEAK BSD WITH NO RANK OR COEFFICIENT HYPOTHESIS, any finitely generated elliptic curve E over ℚ:
    the theta kernel (FE, continuity, decay, q-series in E's coefficients, Mellin match), ONE numeric head/tail
    certificate, full 2-torsion, a 2-descent bound of 15 classes, and ONE point of infinite order ⇒ WeakBSD E.
    Per curve: a kernel, certificate numbers, a descent count, a point. -/
theorem weakBSD_of_kernel_point (W : WeierstrassCurve ℚ) [Module.Finite ℤ W.toAffine.Point]
    (Fr : ℝ → ℝ) (M κ c : ℝ) (hM : 0 < M) (hκ : κ ≠ 0) (hc : 0 < c) (Gr : ℂ → ℂ)
    (hcont : ContinuousOn Fr (Set.Ioi 0))
    (hFE : ∀ x : ℝ, 0 < x → Fr (1 / x) = -(M * x ^ 2) * Fr (M * x))
    {d : ℝ} (hd : 0 < d) (hdec : (fun x => Fr x) =O[Filter.atTop] (fun x => Real.exp (-d * x)))
    (hser : ∀ x : ℝ, 0 < x → Fr x = κ * ∑' k : ℕ, ((W.LFunction (k + 1) : ℤ) : ℝ) *
      Real.exp (-(c / Real.sqrt M * (k + 1) * x)))
    (hGr : Differentiable ℂ Gr) (hGr1 : Gr 1 ≠ 0)
    (hmatch : ∀ s : ℂ, 3 / 2 < s.re → mellin (fun x => (Fr x : ℂ)) s * Gr s = W.toAffine.LSeries s)
    (K : ℕ) (lo T : ℝ)
    (hhead : lo ≤ ∑ k ∈ Finset.range K, ((W.LFunction (k + 1) : ℤ) : ℝ) *
      ∫ t in Set.Ioi (1 : ℝ), Real.log t * Real.exp (-(c * (k + 1) * t)))
    (htail : ∀ m, ∑ j ∈ Finset.range m, |((W.LFunction (j + K + 1) : ℤ) : ℝ)| *
      ∫ t in Set.Ioi (1 : ℝ), Real.log t * Real.exp (-(c * ((j + K : ℕ) + 1) * t)) ≤ T)
    (hlt : T < lo)
    (T2 : Finset W.toAffine.Point) (hT : T2.card = 4) (ht : ∀ t ∈ T2, (2 : ℤ) • t = 0)
    (hq : Nat.card (W.toAffine.Point ⧸ (zsmulAddGroupHom (α := W.toAffine.Point) 2).range) ≤ 15)
    (Pt : W.toAffine.Point) (hPt : ∀ n : ℤ, n ≠ 0 → n • Pt ≠ 0) :
    WeierstrassCurve.Affine.NumberField.WeakBSD W.toAffine := by
  have ha : ∀ k : ℕ, |((W.LFunction (k + 1) : ℤ) : ℝ)| ≤ ((k : ℝ) + 1) ^ 2 := by
    intro k
    have h := LFunction_abs_le_sq W (k + 1)
    have h' : |((W.LFunction (k + 1) : ℤ) : ℝ)| ≤ (((k + 1 : ℕ) : ℤ) : ℝ) ^ 2 := by exact_mod_cast h
    simpa using h'
  obtain ⟨P, G, F, hfg, h0, hg, hk, he, hG, hG1, hm, hF, hFEF, hint, hserF⟩ :=
    pair_of_scaled_kernel Fr M κ c hM hκ hc (fun k => ((W.LFunction (k + 1) : ℤ) : ℝ)) W.toAffine.LSeries Gr
      hcont hFE hd hdec hser hGr hGr1 hmatch
  have hord : meromorphicOrderAt P.Λ 1 = 1 :=
    rank_one_of_T_cert P hfg h0 hg hk he F hF hFEF hint (fun k => ((W.LFunction (k + 1) : ℤ) : ℝ)) c hc ha hserF
      K lo T hhead htail hlt
  have hΛ : Differentiable ℂ P.Λ := fun s => P.differentiableAt_Λ (Or.inr h0) (Or.inr hg)
  exact weakBSD_of_descent15_point_order_one W.toAffine T2 hT ht hq Pt hPt P.Λ G hΛ hG hG1 hm hord

#print axioms weakBSD_of_kernel_point
