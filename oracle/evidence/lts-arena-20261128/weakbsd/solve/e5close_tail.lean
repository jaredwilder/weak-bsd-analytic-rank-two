

/-- RANK-ONE WEAK BSD ASSEMBLY, any curve W over ℚ. -/
theorem weakBSD_of_order_one (W : WeierstrassCurve ℚ) (Lam G : ℂ → ℂ)
    (hΛ : Differentiable ℂ Lam) (hG : Differentiable ℂ G)
    (hmatch : ∀ s : ℂ, 3 / 2 < s.re → Lam s * G s = W.toAffine.LSeries s)
    (hord : meromorphicOrderAt Lam 1 = 1) (hG1 : G 1 ≠ 0)
    (hr : Module.finrank ℤ W.toAffine.Point = 1) :
    WeierstrassCurve.Affine.NumberField.WeakBSD W.toAffine := by
  refine ⟨fun s => Lam s * G s, ⟨fun z => ((hΛ.mul hG).analyticAt z).meromorphicAt, hmatch⟩, ?_⟩
  have hGo : meromorphicOrderAt G 1 = 0 :=
    meromorphicOrderAt_eq_zero_of_analytic (L := G) (hG.analyticAt 1) hG1
  have hmul : meromorphicOrderAt (fun s => Lam s * G s) 1 = meromorphicOrderAt Lam 1 + meromorphicOrderAt G 1 :=
    meromorphicOrderAt_mul (hΛ.analyticAt 1).meromorphicAt (hG.analyticAt 1).meromorphicAt
  rw [hmul, hord, hGo, hr]
  rfl

/-- THE E_5 RANK-ONE WEAK BSD CLOSE, reduced to its two last inputs: (PAIR) an ε = -1 self-dual weight-2 WeakFEPair
    P whose completed function times an entire G with G(1) ≠ 0 is E_5's L-series past Re s = 3/2, with real kernel F
    satisfying the FE, log-moment integrability and the q-series F t = Σ a_n e^{-c n t} (c = 2π/√800, a_n = E_5's
    Mathlib coefficients); (RANK) rank E_5(ℚ) = 1. Everything else - the T_5 certificate, every coefficient fact,
    the c bounds, order one, the assembly - is proved here. -/
theorem E5_weakBSD_of_pair_and_rank (P : WeakFEPair ℂ) (G : ℂ → ℂ)
    (hfg : P.g = P.f) (h0 : P.f₀ = 0) (hg : P.g₀ = 0) (hk : P.k = 2) (he : P.ε = -1)
    (hG : Differentiable ℂ G) (hG1 : G 1 ≠ 0)
    (hmatch : ∀ s : ℂ, 3 / 2 < s.re → P.Λ s * G s = E5Q.toAffine.LSeries s)
    (F : ℝ → ℝ) (hF : ∀ x, P.f x = (F x : ℂ))
    (hFE : ∀ x : ℝ, 0 < x → F (1 / x) = -(x ^ 2) * F x)
    (hint : MeasureTheory.IntegrableOn (fun t => Real.log t * F t) (Set.Ioi 0))
    (hser : ∀ t : ℝ, 1 < t → F t = ∑' k : ℕ, ((E5Q.LFunction (k + 1) : ℤ) : ℝ) *
      Real.exp (-((2 * Real.pi / Real.sqrt 800) * (k + 1) * t)))
    (hrank : Module.finrank ℤ E5Q.toAffine.Point = 1) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E5Q.toAffine := by
  obtain ⟨f1, f9, f13, f17, f29, frest⟩ := E5_pattern_facts
  obtain ⟨hc1, hc2⟩ := cE5_bounds
  have hord : meromorphicOrderAt P.Λ 1 = 1 := by
    refine rank_one_of_E5_pattern P hfg h0 hg hk he F hF hFE hint
      (fun k => ((E5Q.LFunction (k + 1) : ℤ) : ℝ)) (2 * Real.pi / Real.sqrt 800) hc1 hc2 ?_ hser ?_ ?_ ?_ ?_ ?_ ?_
    · intro k
      have := E5_abs_le_sq (k + 1)
      have h' : |((E5Q.LFunction (k + 1) : ℤ) : ℝ)| ≤ (((k + 1 : ℕ) : ℤ) : ℝ) ^ 2 := by exact_mod_cast this
      simpa using h'
    · simp [f1]
    · exact_mod_cast f9
    · exact_mod_cast f13
    · exact_mod_cast f17
    · exact_mod_cast f29
    · intro k hk30 e0 e8 e12 e16 e28
      have := frest (k + 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      exact_mod_cast this
  have hΛ : Differentiable ℂ P.Λ := fun s => P.differentiableAt_Λ (Or.inr h0) (Or.inr hg)
  exact weakBSD_of_order_one E5Q P.Λ G hΛ hG hmatch hord hG1 hrank

#print axioms E5_weakBSD_of_pair_and_rank
