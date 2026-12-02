

/- /solve#6 step 19 GENERAL CLOSE: weak BSD for ANY elliptic curve over ℚ from (analytic order 1) +
(a non-torsion point gives rank ≥ 1) + (four 2-torsion points) + (2-descent bound |E/2E| ≤ 8).
E5 is the instance; the two inputs it still owes are GAP A and GAP B2. -/
theorem weakBSD_rank_one_of_descent (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (hL : ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L ∧ AnalyticAt ℂ L 1 ∧
      analyticOrderAt L 1 = 1) (hpos : 1 ≤ Module.finrank ℤ E.Point)
    (T2 : Finset E.Point) (hT : T2.card = 4) (ht : ∀ t ∈ T2, (2 : ℤ) • t = 0)
    (hdesc : Nat.card (E.Point ⧸ (zsmulAddGroupHom (α := E.Point) 2).range) ≤ 8) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E := by
  have hrank : Module.finrank ℤ E.Point = 1 := by
    apply le_antisymm _ hpos
    haveI : Module.Finite ℤ E.Point := mordell_weil_Q E
    have h1 := B1.two_pow_finrank_mul_card_le E.Point T2 ht
    rw [hT] at h1
    have h2 := h1.trans hdesc
    by_contra hr
    push_neg at hr
    have : 2 ^ 2 ≤ 2 ^ Module.finrank ℤ E.Point := Nat.pow_le_pow_right (by norm_num) hr
    omega
  exact weakBSD_of_order_eq_rank' E 1 hL hrank

#print axioms weakBSD_rank_one_of_descent
