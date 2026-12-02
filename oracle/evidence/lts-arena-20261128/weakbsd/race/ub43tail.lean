

/-! /solve#6 step 3 (/jspace): GAP B (rank ≤ 1) split into its two real pieces, each a general statement;
E5_rank_le_one is PROVED from them. -/

/-- (B1, general group theory) For a finitely generated abelian group, 2^rank · |M[2]| ≤ |M/2M|. -/
theorem two_pow_finrank_mul_card_le (M : Type*) [AddCommGroup M] [Module.Finite ℤ M]
    (T2 : Finset M) (hT2 : ∀ t ∈ T2, (2 : ℤ) • t = 0) :
    2 ^ Module.finrank ℤ M * T2.card ≤ Nat.card (M ⧸ (zsmulAddGroupHom (α := M) 2).range) := by
  sorry

/-- E5 has full rational 2-torsion: O, (0,0), (5,0), (-5,0). -/
theorem E5_two_torsion_card : ∃ T2 : Finset E5R.E.Point, T2.card = 4 ∧ ∀ t ∈ T2, (2 : ℤ) • t = 0 := by
  classical
  have hO : E5R.E.Nonsingular 0 0 := by
    rw [WeierstrassCurve.Affine.nonsingular_iff]
    refine ⟨by rw [WeierstrassCurve.Affine.equation_iff]; norm_num [E5R.E], ?_⟩
    left; norm_num [E5R.E]
  have h5 : E5R.E.Nonsingular 5 0 := by
    rw [WeierstrassCurve.Affine.nonsingular_iff]
    refine ⟨by rw [WeierstrassCurve.Affine.equation_iff]; norm_num [E5R.E], ?_⟩
    left; norm_num [E5R.E]
  have hm5 : E5R.E.Nonsingular (-5) 0 := by
    rw [WeierstrassCurve.Affine.nonsingular_iff]
    refine ⟨by rw [WeierstrassCurve.Affine.equation_iff]; norm_num [E5R.E], ?_⟩
    left; norm_num [E5R.E]
  have two_tors : ∀ (x : ℚ) (h : E5R.E.Nonsingular x 0), (2 : ℤ) • (WeierstrassCurve.Affine.Point.some x 0 h) = 0 := by
    intro x h
    rw [two_zsmul]
    have hneg : -(WeierstrassCurve.Affine.Point.some x 0 h : E5R.E.Point) = WeierstrassCurve.Affine.Point.some x 0 h := by
      rw [WeierstrassCurve.Affine.Point.neg_some]; congr 1; simp [E5R.E, WeierstrassCurve.Affine.negY]
    nth_rewrite 2 [← hneg]
    exact add_neg_cancel _
  refine ⟨{0, .some 0 0 hO, .some 5 0 h5, .some (-5) 0 hm5}, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair]
    all_goals (try simp [WeierstrassCurve.Affine.Point.some.injEq])
    all_goals (try norm_num)
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact zsmul_zero 2
    · exact two_tors 0 hO
    · exact two_tors 5 h5
    · exact two_tors (-5) hm5

/-- (B2, the 2-descent) |E5(ℚ)/2E5(ℚ)| ≤ 8. -/
theorem E5_descent_bound : Nat.card (E5R.E.Point ⧸ (zsmulAddGroupHom (α := E5R.E.Point) 2).range) ≤ 8 := by
  sorry

/-- **GAP B upper half, PROVED from B1 + B2 + the 2-torsion**: rank(E5) ≤ 1. -/
theorem E5_rank_le_one_of_parts : Module.finrank ℤ E5R.E.Point ≤ 1 := by
  haveI : Module.Finite ℤ E5R.E.Point := mordell_weil_Q E5R.E
  obtain ⟨T2, hc, ht⟩ := E5_two_torsion_card
  have h1 := two_pow_finrank_mul_card_le E5R.E.Point T2 ht
  rw [hc] at h1
  have h2 := h1.trans E5_descent_bound
  by_contra hr
  push_neg at hr
  have : 2 ^ 2 ≤ 2 ^ Module.finrank ℤ E5R.E.Point := Nat.pow_le_pow_right (by norm_num) hr
  omega

/-- THE CLOSE (rank part now reduced to B1 + B2): rank(E5) = 1. -/
theorem E5_rank_one'' : Module.finrank ℤ E5R.E.Point = 1 :=
  le_antisymm E5_rank_le_one_of_parts E5R.rank_pos

theorem E5_weakBSD'' : WeierstrassCurve.Affine.NumberField.WeakBSD E5R.E :=
  weakBSD_of_order_eq_rank' E5R.E 1 E5_analytic_order_one' E5_rank_one''

#print axioms E5_two_torsion_card
#print axioms E5_rank_le_one_of_parts
#print axioms E5_weakBSD''
