
/- /solve#3 step 6: THE FROZEN TARGET IN FULL on the triangle family: infinitely many congruent curves, each of
positive rank with weak BSD, pairwise with DISTINCT L-functions (non-isogenous) whenever their squarefree
parts differ. OPEN at: rank ≤ 1, the analytic input, and the separating prime. -/
/-- GAP S: a good prime separating the quadratic characters of n, m with a_p(32a) ≠ 0 (Dirichlet + p = a²+b²). -/
theorem triangle_sep (n m : ℤ) (hn : n ≠ 0) (hm : m ≠ 0) (hnm : ¬ IsSquare (n * m)) :
    ∃ p : ℕ, ∃ _ : Fact p.Prime, p ≠ 2 ∧ ¬ (p : ℤ) ∣ n ∧ ¬ (p : ℤ) ∣ m ∧
      quadraticChar (ZMod p) (n : ZMod p) ≠ quadraticChar (ZMod p) (m : ZMod p) ∧ E32Q.LFunction p ≠ 0 := by
  sorry

theorem triangle_family_full : triS.Infinite ∧
    (∀ t ∈ triS, 1 ≤ Module.finrank ℤ (EnQ (nT t)).toAffine.Point ∧
      WeierstrassCurve.Affine.NumberField.WeakBSD (EnQ (nT t)).toAffine) ∧
    (∀ t ∈ triS, ∀ t' ∈ triS, ¬ IsSquare (nT t * nT t') →
      (EnQ (nT t)).LFunction ≠ (EnQ (nT t')).LFunction) := by
  obtain ⟨hinf, hall⟩ := triangle_family_weakBSD
  refine ⟨hinf, hall, fun t ht t' ht' hsq => ?_⟩
  exact En_LFunction_distinct _ _
    (triangle_sep _ _ (nT_ne_zero t ht.1) (nT_ne_zero t' ht'.1) hsq)

#print axioms triangle_family_full
