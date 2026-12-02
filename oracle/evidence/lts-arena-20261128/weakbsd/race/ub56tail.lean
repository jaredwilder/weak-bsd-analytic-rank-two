

end B1

/- /solve#6 step 10 shot AT THE FROZEN CLOSE: WeakBSD for E5, routed through the PROVED B1 (B1.*, no stub),
the PROVED descent engine and rank_pos. Exactly two honest sorries remain under it:
GAP A = E5_analytic_order_one' (L side, third session) and GAP B2 = E5_descent_core. -/

theorem E5_rank_le_one_close : Module.finrank ℤ E5R.E.Point ≤ 1 := by
  haveI : Module.Finite ℤ E5R.E.Point := mordell_weil_Q E5R.E
  obtain ⟨T2, hc, ht⟩ := E5_two_torsion_card
  have h1 := B1.two_pow_finrank_mul_card_le E5R.E.Point T2 ht
  rw [hc] at h1
  have h2 := h1.trans E5_descent_bound_close
  by_contra hr
  push_neg at hr
  have : 2 ^ 2 ≤ 2 ^ Module.finrank ℤ E5R.E.Point := Nat.pow_le_pow_right (by norm_num) hr
  omega

theorem E5_weakBSD_close : WeierstrassCurve.Affine.NumberField.WeakBSD E5R.E :=
  weakBSD_of_order_eq_rank' E5R.E 1 E5_analytic_order_one'
    (le_antisymm E5_rank_le_one_close E5R.rank_pos)

#print axioms E5_rank_le_one_close
#print axioms E5_weakBSD_close
