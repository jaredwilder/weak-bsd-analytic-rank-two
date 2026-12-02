

/- /solve#6 step 19 shot AT THE FROZEN CLOSE with every piece banked this step in the build:
WeakBSD for E5 = GAP A (E5_analytic_order_one') + GAP B2 (E5D.δ_add / δ_ker / δ_image torsion cases).
B1, Mordell-Weil, rank_pos, the descent engine, chord/doubling/inverse cases of δ are kernel-proved. -/
theorem E5_weakBSD_final : WeierstrassCurve.Affine.NumberField.WeakBSD E5R.E := by
  have hrank : Module.finrank ℤ E5R.E.Point = 1 := by
    apply le_antisymm _ E5R.rank_pos
    haveI : Module.Finite ℤ E5R.E.Point := mordell_weil_Q E5R.E
    obtain ⟨T2, hc, ht⟩ := E5_two_torsion_card
    have h1 := B1.two_pow_finrank_mul_card_le E5R.E.Point T2 ht
    rw [hc] at h1
    have h2 := h1.trans E5_descent_bound_close
    by_contra hr
    push_neg at hr
    have : 2 ^ 2 ≤ 2 ^ Module.finrank ℤ E5R.E.Point := Nat.pow_le_pow_right (by norm_num) hr
    omega
  exact weakBSD_of_order_eq_rank' E5R.E 1 E5_analytic_order_one' hrank

#print axioms E5_weakBSD_final
