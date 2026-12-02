
/- /solve#3 step 5: THE FROZEN TARGET on the triangle family - positive-rank weak BSD for infinitely many
congruent curves E_{t(t²-1)}, t even. rank ≥ 1 CLEAN; OPEN at rank ≤ 1 (descent) and the analytic input. -/
def triS : Set ℤ := {t | 2 ≤ t ∧ Even t}

theorem triS_infinite : triS.Infinite := by
  refine Set.infinite_of_forall_exists_gt (fun N => ?_)
  have h0 := abs_nonneg N
  have h1 := le_abs_self N
  refine ⟨2 * (|N| + 1), ⟨by linarith, ⟨|N| + 1, by ring⟩⟩, ?_⟩
  show N < 2 * (|N| + 1)
  linarith

/-- GAP T1: rank ≤ 1 on the triangle family (2-descent). -/
theorem triangle_rank_le_one (t : ℤ) (ht : t ∈ triS) :
    Module.finrank ℤ (EnQ (nT t)).toAffine.Point ≤ 1 := by
  obtain ⟨h2, he⟩ := ht
  sorry

/-- GAP T2: the analytic input (ε = -1 pair, L-match, nonzero log-moment) for E_{nT t}. -/
theorem triangle_analytic (t : ℤ) (ht : t ∈ triS) (hr : Module.finrank ℤ (EnQ (nT t)).toAffine.Point = 1) :
    ∃ (P : WeakFEPair ℂ) (G : ℂ → ℂ) (F : ℝ → ℝ), P.g = P.f ∧ P.f₀ = 0 ∧ P.g₀ = 0 ∧ P.k = 2 ∧ P.ε = -1 ∧
      Differentiable ℂ G ∧ G 1 ≠ 0 ∧
      (∀ s : ℂ, 3 / 2 < s.re → P.Λ s * G s = (EnQ (nT t)).toAffine.LSeries s) ∧
      (∀ x, P.f x = (F x : ℂ)) ∧ ∫ x in Set.Ioi (0 : ℝ), Real.log x * F x ≠ 0 := by
  sorry

/-- **THE FROZEN TARGET (triangle family)**: infinitely many congruent curves of positive rank satisfy weak BSD. -/
theorem triangle_family_weakBSD : triS.Infinite ∧
    ∀ t ∈ triS, 1 ≤ Module.finrank ℤ (EnQ (nT t)).toAffine.Point ∧
      WeierstrassCurve.Affine.NumberField.WeakBSD (EnQ (nT t)).toAffine := by
  refine ⟨triS_infinite, fun t ht => ?_⟩
  have hge := triangle_rank_ge_one_even t ht.1 ht.2
  have hr : Module.finrank ℤ (EnQ (nT t)).toAffine.Point = 1 := le_antisymm (triangle_rank_le_one t ht) hge
  obtain ⟨P, G, F, hfg, h0, hg, hk, he, hG, hG1, hm, hF, hT⟩ := triangle_analytic t ht hr
  have hord := selfdual_order_one_of_logint P hfg h0 hg hk he F hF hT
  exact ⟨hge, weakBSD_of_order_one (EnQ (nT t)) P.Λ G
    (fun s => P.differentiableAt_Λ (Or.inr h0) (Or.inr hg)) hG hm hord hG1 hr⟩

#print axioms triS_infinite
#print axioms triangle_family_weakBSD
