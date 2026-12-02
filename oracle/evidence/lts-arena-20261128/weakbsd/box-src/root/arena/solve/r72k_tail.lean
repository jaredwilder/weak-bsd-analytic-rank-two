
/- /solve#3 step 13: GAP (i) CLOSED in the main chain, and THE FROZEN FAMILY TARGET re-routed:
BSD_family_close now OPEN only at triangle_rank_le_one, triangle_analytic, dirichlet_separate. -/
theorem E32_ap_ne_zero_one_mod_four_clean (p : ℕ) (hp : p.Prime) (h4 : p % 4 = 1) : E32Q.LFunction p ≠ 0 := by
  haveI : Fact p.Prime := ⟨hp⟩
  exact E32_ap_ne_zero_of_count_mod4 p h4 (E32_affine_count_mod4_clean p h4)

theorem triangle_distinct_L' (n m : ℤ) (hn : n ≠ 0) (hm : m ≠ 0) (hnm : ¬ IsSquare (n * m)) :
    (EnQ n).LFunction ≠ (EnQ m).LFunction :=
  En_LFunction_distinct n m
    (triangle_sep_of n m E32_ap_ne_zero_one_mod_four_clean (dirichlet_separate n m hn hm hnm))

theorem BSD_family_close' :
    triS.Infinite ∧
    (∀ t ∈ triS, 1 ≤ Module.finrank ℤ (EnQ (nT t)).toAffine.Point ∧
      WeierstrassCurve.Affine.NumberField.WeakBSD (EnQ (nT t)).toAffine) ∧
    (∀ t ∈ triS, ∀ t' ∈ triS, ¬ IsSquare (nT t * nT t') →
      (EnQ (nT t)).LFunction ≠ (EnQ (nT t')).LFunction) := by
  obtain ⟨hinf, hall⟩ := triangle_family_weakBSD
  exact ⟨hinf, hall, fun t ht t' ht' hsq =>
    triangle_distinct_L' (nT t) (nT t') (nT_ne_zero t ht.1) (nT_ne_zero t' ht'.1) hsq⟩

#print axioms E32_ap_ne_zero_one_mod_four_clean
#print axioms BSD_family_close'
