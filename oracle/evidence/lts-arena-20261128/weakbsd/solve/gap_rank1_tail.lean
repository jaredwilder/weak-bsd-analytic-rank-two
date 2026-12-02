

/-- THE RANK-ONE CLOSE FOR ANY CURVE, any W over ℚ: a self-dual ε = -1 weight-2 pair whose completed function times an
    entire G (G 1 ≠ 0) is W's L-series past Re s = 3/2, with real kernel F obeying the FE, log-moment integrability
    and the q-series of W's own coefficients a k = W.LFunction (k+1) (|a k| ≤ (k+1)²), plus ONE numeric head/tail
    certificate and rank 1 ⇒ WeakBSD W. Per curve: the pair, the certificate numbers, the rank. -/
theorem weakBSD_of_T_cert (W : WeierstrassCurve ℚ) (P : WeakFEPair ℂ) (G : ℂ → ℂ)
    (hfg : P.g = P.f) (h0 : P.f₀ = 0) (hg : P.g₀ = 0) (hk : P.k = 2) (he : P.ε = -1)
    (hG : Differentiable ℂ G) (hG1 : G 1 ≠ 0)
    (hmatch : ∀ s : ℂ, 3 / 2 < s.re → P.Λ s * G s = W.toAffine.LSeries s)
    (F : ℝ → ℝ) (hF : ∀ x, P.f x = (F x : ℂ))
    (hFE : ∀ x : ℝ, 0 < x → F (1 / x) = -(x ^ 2) * F x)
    (hint : MeasureTheory.IntegrableOn (fun t => Real.log t * F t) (Set.Ioi 0))
    (c : ℝ) (hc : 0 < c)
    (ha : ∀ k : ℕ, |((W.LFunction (k + 1) : ℤ) : ℝ)| ≤ ((k : ℝ) + 1) ^ 2)
    (hser : ∀ t : ℝ, 1 < t → F t = ∑' k : ℕ, ((W.LFunction (k + 1) : ℤ) : ℝ) * Real.exp (-(c * (k + 1) * t)))
    (K : ℕ) (lo T : ℝ)
    (hhead : lo ≤ ∑ k ∈ Finset.range K, ((W.LFunction (k + 1) : ℤ) : ℝ) *
      ∫ t in Set.Ioi (1 : ℝ), Real.log t * Real.exp (-(c * (k + 1) * t)))
    (htail : ∀ M, ∑ n ∈ Finset.range M, |((W.LFunction (n + K + 1) : ℤ) : ℝ)| *
      ∫ t in Set.Ioi (1 : ℝ), Real.log t * Real.exp (-(c * ((n + K : ℕ) + 1) * t)) ≤ T)
    (hlt : T < lo)
    (hrank : Module.finrank ℤ W.toAffine.Point = 1) :
    WeierstrassCurve.Affine.NumberField.WeakBSD W.toAffine := by
  have hord : meromorphicOrderAt P.Λ 1 = 1 :=
    rank_one_of_T_cert P hfg h0 hg hk he F hF hFE hint (fun k => ((W.LFunction (k + 1) : ℤ) : ℝ)) c hc ha hser
      K lo T hhead htail hlt
  have hΛ : Differentiable ℂ P.Λ := fun s => P.differentiableAt_Λ (Or.inr h0) (Or.inr hg)
  refine ⟨fun s => P.Λ s * G s, ⟨fun z => ((hΛ.mul hG).analyticAt z).meromorphicAt, hmatch⟩, ?_⟩
  have hGo : meromorphicOrderAt G 1 = 0 := by
    rw [(hG.analyticAt 1).meromorphicOrderAt_eq, (hG.analyticAt 1).analyticOrderAt_eq_zero.mpr hG1]
    all_goals rfl
  have hmul : meromorphicOrderAt (fun s => P.Λ s * G s) 1 = meromorphicOrderAt P.Λ 1 + meromorphicOrderAt G 1 :=
    meromorphicOrderAt_mul (hΛ.analyticAt 1).meromorphicAt (hG.analyticAt 1).meromorphicAt
  rw [hmul, hord, hGo, hrank]
  all_goals rfl

#print axioms weakBSD_of_T_cert
