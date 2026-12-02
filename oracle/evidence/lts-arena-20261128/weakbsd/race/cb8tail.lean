

/- COWBOY R8: δ is a homomorphism on all of E5(ℚ); ker = 2E; image ⊆ S; GAP B2 CLOSED. -/
namespace E5D
open WeierstrassCurve WeierstrassCurve.Affine Classical

theorem sq_eq_of (a b r : ℚ) (ha : a ≠ 0) (hr : r ≠ 0) (h : b = a * r ^ 2) : sq b = sq a := by
  rw [h, sq_scale a r ha hr]

theorem y0_tors (x : ℚ) (h : E5R.E.Nonsingular x 0) : x = 0 ∨ x = 5 ∨ x = -5 := by
  have he := E5R.eqn h
  have : x * (x - 5) * (x + 5) = 0 := by linear_combination -he
  rcases mul_eq_zero.1 this with h1 | h1
  · rcases mul_eq_zero.1 h1 with h2 | h2
    · exact Or.inl h2
    · exact Or.inr (Or.inl (by linarith))
  · exact Or.inr (Or.inr (by linarith))

theorem y_of_x05 (x y : ℚ) (h : E5R.E.Nonsingular x y) (hx : x = 0 ∨ x = 5) : y = 0 := by
  have he := E5R.eqn h
  have : y ^ 2 = 0 := by rcases hx with rfl | rfl <;> rw [he] <;> ring
  exact pow_eq_zero_iff two_ne_zero |>.1 this

theorem δ_add_GG (x1 y1 x2 y2 : ℚ) (h1 : E5R.E.Nonsingular x1 y1) (h2 : E5R.E.Nonsingular x2 y2)
    (a0 : x1 ≠ 0) (a5 : x1 ≠ 5) (b0 : x2 ≠ 0) (b5 : x2 ≠ 5) :
    δfun (.some x1 y1 h1 + .some x2 y2 h2) = δfun (.some x1 y1 h1) + δfun (.some x2 y2 h2) := by
  by_cases hx : x1 = x2
  · subst hx
    have e1 := E5R.eqn h1
    have e2 := E5R.eqn h2
    have hyy : y2 ^ 2 = y1 ^ 2 := by rw [e1, e2]
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hyy with hy | hy
    · subst hy
      by_cases hy0 : y2 = 0
      · subst hy0
        rw [Point.add_of_Y_eq rfl (by simp [E5R.E, Affine.negY]), show δfun 0 = 0 from rfl]
        exact (δ_self x1 0 h1 a0 a5).symm
      · exact δ_double x1 y2 h1 hy0 a0 a5
    · subst hy
      have hneg : (Point.some x1 (-y1) h2 : E5R.E.Point) = -(Point.some x1 y1 h1) := by
        rw [Point.neg_some]; congr 1; simp [E5R.E, Affine.negY]
      rw [hneg]
      exact δ_neg_pair x1 y1 h1 a0 a5
  · exact δ_chord_full x1 y1 x2 y2 h1 h2 hx a0 a5 b0 b5

theorem δ_add_P_T5 (x y : ℚ) (h : E5R.E.Nonsingular x y) (h5 : E5R.E.Nonsingular 5 0)
    (hy : y ≠ 0) (a0 : x ≠ 0) (a5 : x ≠ 5) :
    δfun (.some x y h + .some 5 0 h5) = δfun (.some x y h) + δfun (.some 5 0 h5) := by
  have he := E5R.eqn h
  have am5 : x ≠ -5 := by intro hx; apply hy; rw [hx] at he; nlinarith [sq_nonneg y]
  have d5 : x - 5 ≠ 0 := sub_ne_zero.2 a5
  have p5 : x + 5 ≠ 0 := by intro h'; apply am5; linarith
  have hxy : ¬(x = 5 ∧ y = E5R.E.negY 5 0) := fun h' => a5 h'.1
  rw [Point.add_some hxy, δfun_some, δfun_some, δfun_some]
  have hl : E5R.E.slope x 5 y 0 = (y - 0) / (x - 5) := Affine.slope_of_X_ne a5
  have hX : E5R.E.addX x 5 (E5R.E.slope x 5 y 0) = 5 * (x + 5) / (x - 5) := by
    rw [Affine.addX, hl]; simp [E5R.E]
    rw [div_pow, eq_div_iff d5]
    field_simp
    first
    | linear_combination he
    | linear_combination (x - 5) * he
    | linear_combination (-1) * he
    | linear_combination (-(x - 5)) * he
  rw [hX]
  have c0 : 5 * (x + 5) / (x - 5) ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) p5) d5
  have c5' : 5 * (x + 5) / (x - 5) - 5 = 50 / (x - 5) := by field_simp; ring
  have c5 : 5 * (x + 5) / (x - 5) ≠ 5 := by
    intro hc; have : 50 / (x - 5) = 0 := by rw [← c5', hc]; ring
    exact (div_ne_zero (by norm_num) d5) this
  rw [if_neg c0, if_neg c5, if_neg a0, if_neg a5, if_neg (by norm_num : (5 : ℚ) ≠ 0), if_pos rfl,
    Prod.mk_add_mk, c5']
  refine Prod.ext (sq_chord x 5 _ (5 * y / (x - 5)) a0 (by norm_num) c0 ?_)
    (sq_chord (x - 5) 50 _ 50 d5 (by norm_num) (div_ne_zero (by norm_num) d5) ?_)
  · field_simp
    first
    | linear_combination (-1) * he
    | linear_combination (-25 * (x - 5)) * he
    | linear_combination (-25) * he
  · field_simp

theorem δ_add_T0 (P : E5R.E.Point) (h0 : E5R.E.Nonsingular 0 0) :
    δfun (P + .some 0 0 h0) = δfun P + δfun (.some 0 0 h0) := by
  rcases P with _ | @⟨x, y, h⟩
  · show δfun (0 + _) = δfun 0 + _
    rw [zero_add, show δfun 0 = 0 from rfl, zero_add]
  by_cases hx0 : x = 0
  · subst hx0
    have := y_of_x05 0 y h (Or.inl rfl); subst this
    rw [Point.add_of_Y_eq rfl (negY0 0).symm, show δfun 0 = 0 from rfl]
    exact (Q2P_two _).symm
  by_cases hx5 : x = 5
  · subst hx5
    have := y_of_x05 5 y h (Or.inr rfl); subst this
    rw [add_tors 5 0 h h0 (by norm_num), δfun_some, δfun_some]
    norm_num
    skip
    refine ⟨?_, ?_⟩
    · show sq (-5) = sq 5 + sq (-25)
      rw [sqm 5 (-25) (by norm_num) (by norm_num)]
      exact (sq_eq_of (-5) _ 5 (by norm_num) (by norm_num) (by norm_num)).symm
    · show sq (-10) = sq 50 + sq (-5)
      rw [sqm 50 (-5) (by norm_num) (by norm_num)]
      exact (sq_eq_of (-10) _ 5 (by norm_num) (by norm_num) (by norm_num)).symm
  by_cases hy : y = 0
  · subst hy
    have hm5 : x = -5 := by rcases y0_tors x h with h' | h' | h' <;> first | exact absurd h' hx0 | exact absurd h' hx5 | exact h'
    subst hm5
    rw [add_tors (-5) 0 h h0 (by norm_num), δfun_some, δfun_some]
    norm_num
    skip
    refine ⟨?_, ?_⟩
    · show sq 5 = sq (-5) + sq (-25)
      rw [sqm (-5) (-25) (by norm_num) (by norm_num)]
      exact (sq_eq_of 5 _ 5 (by norm_num) (by norm_num) (by norm_num)).symm
    · show sq 50 = sq (-10) + sq (-5)
      rw [sqm (-10) (-5) (by norm_num) (by norm_num)]
      exact (sq_eq_of 50 _ 1 (by norm_num) (by norm_num) (by norm_num)).symm
  · exact δ_add_origin x y h h0 hy hx0 hx5

theorem δ_add_T5 (P : E5R.E.Point) (h5 : E5R.E.Nonsingular 5 0) :
    δfun (P + .some 5 0 h5) = δfun P + δfun (.some 5 0 h5) := by
  rcases P with _ | @⟨x, y, h⟩
  · show δfun (0 + _) = δfun 0 + _
    rw [zero_add, show δfun 0 = 0 from rfl, zero_add]
  by_cases hx0 : x = 0
  · subst hx0
    have := y_of_x05 0 y h (Or.inl rfl); subst this
    rw [add_tors 0 5 h h5 (by norm_num), δfun_some, δfun_some]
    norm_num
    skip
    refine ⟨?_, ?_⟩
    · show sq (-5) = sq (-25) + sq 5
      rw [sqm (-25) 5 (by norm_num) (by norm_num)]
      exact (sq_eq_of (-5) _ 5 (by norm_num) (by norm_num) (by norm_num)).symm
    · show sq (-10) = sq (-5) + sq 50
      rw [sqm (-5) 50 (by norm_num) (by norm_num)]
      exact (sq_eq_of (-10) _ 5 (by norm_num) (by norm_num) (by norm_num)).symm
  by_cases hx5 : x = 5
  · subst hx5
    have := y_of_x05 5 y h (Or.inr rfl); subst this
    rw [Point.add_of_Y_eq rfl (negY0 5).symm, show δfun 0 = 0 from rfl]
    exact (Q2P_two _).symm
  by_cases hy : y = 0
  · subst hy
    have hm5 : x = -5 := by rcases y0_tors x h with h' | h' | h' <;> first | exact absurd h' hx0 | exact absurd h' hx5 | exact h'
    subst hm5
    rw [add_tors (-5) 5 h h5 (by norm_num), δfun_some, δfun_some]
    norm_num
    skip
    refine ⟨?_, ?_⟩
    · show sq (-25) = sq (-5) + sq 5
      rw [sqm (-5) 5 (by norm_num) (by norm_num)]
      exact (sq_eq_of (-25) _ 1 (by norm_num) (by norm_num) (by norm_num)).symm
    · show sq (-5) = sq (-10) + sq 50
      rw [sqm (-10) 50 (by norm_num) (by norm_num)]
      exact (sq_eq_of (-5) _ 10 (by norm_num) (by norm_num) (by norm_num)).symm
  · exact δ_add_P_T5 x y h h5 hy hx0 hx5

theorem δ_add_all (P Q : E5R.E.Point) : δfun (P + Q) = δfun P + δfun Q := by
  rcases Q with _ | @⟨x2, y2, h2⟩
  · show δfun (P + 0) = _ + δfun 0
    rw [add_zero, show δfun 0 = 0 from rfl, add_zero]
  by_cases b0 : x2 = 0
  · subst b0; have := y_of_x05 0 y2 h2 (Or.inl rfl); subst this; exact δ_add_T0 P h2
  by_cases b5 : x2 = 5
  · subst b5; have := y_of_x05 5 y2 h2 (Or.inr rfl); subst this; exact δ_add_T5 P h2
  rcases P with _ | @⟨x1, y1, h1⟩
  · show δfun (0 + _) = δfun 0 + _
    rw [zero_add, show δfun 0 = 0 from rfl, zero_add]
  by_cases a0 : x1 = 0
  · subst a0; have := y_of_x05 0 y1 h1 (Or.inl rfl); subst this
    rw [add_comm, δ_add_T0, add_comm]
  by_cases a5 : x1 = 5
  · subst a5; have := y_of_x05 5 y1 h1 (Or.inr rfl); subst this
    rw [add_comm, δ_add_T5, add_comm]
  exact δ_add_GG x1 y1 x2 y2 h1 h2 a0 a5 b0 b5

noncomputable def δh : E5R.E.Point →+ Q2 × Q2 where
  toFun := δfun
  map_zero' := rfl
  map_add' := δ_add_all

theorem δh_ker : δh.ker = (zsmulAddGroupHom (α := E5R.E.Point) 2).range := by
  ext P
  rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_range]
  constructor
  · intro hP
    change δfun P = 0 at hP
    rcases P with _ | @⟨x, y, h⟩
    · exact ⟨0, by rw [zsmulAddGroupHom_apply, zsmul_zero]; rfl⟩
    rw [δfun_some] at hP
    have h1 := congrArg Prod.fst hP
    have h2 := congrArg Prod.snd hP
    simp only [Prod.fst_zero, Prod.snd_zero] at h1 h2
    by_cases hx0 : x = 0
    · rw [if_pos hx0] at h1; exact absurd h1 (sq_neg_ne (-25) (by norm_num))
    by_cases hx5 : x = 5
    · rw [if_neg hx0, hx5] at h1; exact absurd h1 sq_five_ne
    rw [if_neg hx0] at h1
    rw [if_neg hx5] at h2
    by_cases hy : y = 0
    · subst hy
      have hm5 : x = -5 := by rcases y0_tors x h with h' | h' | h' <;> first | exact absurd h' hx0 | exact absurd h' hx5 | exact h'
      rw [hm5] at h1; exact absurd h1 (sq_neg_ne (-5) (by norm_num))
    obtain ⟨r1, hr1, e1⟩ := sq_zero_imp x hx0 h1
    obtain ⟨r2, hr2, e2⟩ := sq_zero_imp (x - 5) (sub_ne_zero.2 hx5) h2
    have he := E5R.eqn h
    have e3 : (y / (r1 * r2)) ^ 2 = x + 5 := by
      rw [div_pow, mul_pow, div_eq_iff (mul_ne_zero (pow_ne_zero 2 hr1) (pow_ne_zero 2 hr2)), ← e1, ← e2, he]
      ring
    obtain ⟨Q, hQ⟩ := E5R.halve x y h r1 r2 (y / (r1 * r2)) e1.symm e2.symm e3
    exact ⟨Q, by rw [zsmulAddGroupHom_apply, two_zsmul, hQ]⟩
  · rintro ⟨Q, rfl⟩
    rw [zsmulAddGroupHom_apply, map_zsmul, two_zsmul]
    exact Q2P_two _

theorem δh_img (P : E5R.E.Point) : δh P ∈ S := by
  change δfun P ∈ S
  rcases P with _ | @⟨x, y, h⟩
  · show (0 : Q2 × Q2) ∈ S
    have : (0 : Q2 × Q2) = (sq 1, sq 1) := by rw [sq_one']; rfl
    rw [this]; simp [S]
  rw [δfun_some]
  by_cases hx0 : x = 0
  · rw [if_pos hx0, hx0]; norm_num; rw [sqm25]; simp [S]
  by_cases hx5 : x = 5
  · rw [if_neg hx0, if_pos hx5, hx5, sq50]; simp [S]
  rw [if_neg hx0, if_neg hx5]
  by_cases hy : y = 0
  · subst hy
    have hm5 : x = -5 := by rcases y0_tors x h with h' | h' | h' <;> first | exact absurd h' hx0 | exact absurd h' hx5 | exact h'
    rw [hm5]; norm_num; simp [S]
  exact image_generic x y (by have := E5R.eqn h; linear_combination this) hy

end E5D

/-- GAP B2 CLOSED: |E5(ℚ)/2E5(ℚ)| ≤ 15. -/
theorem E5_descent_bound15 :
    Nat.card (E5R.E.Point ⧸ (zsmulAddGroupHom (α := E5R.E.Point) 2).range) ≤ 15 :=
  (card_quot_two_le_of_descent E5D.δh E5D.δh_ker E5D.S E5D.δh_img).trans E5D.S_card

/-- rank(E5) = 1, sorry-free. -/
theorem E5_rank_one_final : Module.finrank ℤ E5R.E.Point = 1 := by
  apply le_antisymm _ E5R.rank_pos
  haveI : Module.Finite ℤ E5R.E.Point := mordell_weil_Q E5R.E
  obtain ⟨T2, hc, ht⟩ := E5_two_torsion_card
  have h1 := B1.two_pow_finrank_mul_card_le E5R.E.Point T2 ht
  rw [hc] at h1
  have h2 := h1.trans E5_descent_bound15
  by_contra hr
  push_neg at hr
  have : 2 ^ 2 ≤ 2 ^ Module.finrank ℤ E5R.E.Point := Nat.pow_le_pow_right (by norm_num) hr
  omega

/-- WEAK BSD for E5: the only input left is GAP A (analytic order 1). -/
theorem E5_weakBSD_B2 : WeierstrassCurve.Affine.NumberField.WeakBSD E5R.E :=
  weakBSD_of_order_eq_rank' E5R.E 1 E5_analytic_order_one' E5_rank_one_final

#print axioms E5_rank_one_final
#print axioms E5_weakBSD_B2
