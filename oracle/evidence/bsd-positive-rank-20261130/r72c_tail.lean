
/- /solve#3 step 11: THE FROZEN TARGET, full strength: infinitely many congruent curves of POSITIVE RANK satisfying
weak BSD, PAIRWISE non-isogenous (distinct L-functions) across distinct square classes. OPEN only at:
triangle_rank_le_one, triangle_analytic, E32_ap_ne_zero_one_mod_four, dirichlet_separate. -/
theorem BSD_family_close :
    triS.Infinite ∧
    (∀ t ∈ triS, 1 ≤ Module.finrank ℤ (EnQ (nT t)).toAffine.Point ∧
      WeierstrassCurve.Affine.NumberField.WeakBSD (EnQ (nT t)).toAffine) ∧
    (∀ t ∈ triS, ∀ t' ∈ triS, ¬ IsSquare (nT t * nT t') →
      (EnQ (nT t)).LFunction ≠ (EnQ (nT t')).LFunction) := by
  obtain ⟨hinf, hall⟩ := triangle_family_weakBSD
  refine ⟨hinf, hall, fun t ht t' ht' hsq => ?_⟩
  exact triangle_distinct_L (nT t) (nT t') (nT_ne_zero t ht.1) (nT_ne_zero t' ht'.1) hsq

#print axioms BSD_family_close
