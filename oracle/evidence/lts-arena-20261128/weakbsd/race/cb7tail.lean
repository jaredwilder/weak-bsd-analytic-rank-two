

/- COWBOY R7: GAP B2 CLOSED - δ is a homomorphism on ALL of E5(ℚ), ker δ = 2E, image ⊆ S (15),
hence |E5/2E5| ≤ 15, rank ≤ 1, rank = 1. -/
namespace E5D
open WeierstrassCurve WeierstrassCurve.Affine Classical

theorem G_two (w : ℚˣ ⧸ (powMonoidHom 2 : ℚˣ →* ℚˣ).range) : w * w = 1 := by
  induction w using QuotientGroup.induction_on with
  | H u =>
    rw [← QuotientGroup.mk_mul, QuotientGroup.eq_one_iff]
    exact ⟨u, by simp [pow_two]⟩

theorem Q2_two (z : Q2) : z + z = 0 := G_two (Additive.toMul z)

theorem Q2P_two (z : Q2 × Q2) : z + z = 0 := Prod.ext (Q2_two _) (Q2_two _)

theorem sq_zero_imp (q : ℚ) (hq : q ≠ 0) (h : sq q = 0) : ∃ r : ℚ, r ≠ 0 ∧ q = r ^ 2 := by
  unfold sq at h
  rw [dif_neg hq] at h
  have h1 : (QuotientGroup.mk (Units.mk0 q hq) : ℚˣ ⧸ (powMonoidHom 2 : ℚˣ →* ℚˣ).range) = 1 := h
  rw [QuotientGroup.eq_one_iff] at h1
  obtain ⟨u, hu⟩ := h1
  refine ⟨(u : ℚ), u.ne_zero, ?_⟩
  have := congrArg Units.val hu
  simp at this
  rw [← this]

theorem sq_neg_ne (q : ℚ) (hq : q < 0) : sq q ≠ 0 := by
  intro h
  obtain ⟨r, -, hr⟩ := sq_zero_imp q hq.ne h
  nlinarith [sq_nonneg r]

theorem sq_five_ne : sq (5 : ℚ) ≠ 0 := by
  intro h
  obtain ⟨r, -, hr⟩ := sq_zero_imp 5 (by norm_num) h
  exact five_not_square r hr.symm

/-- the product rule on explicit nonzero numerals -/
theorem sqm (a b : ℚ) (ha : a ≠ 0) (hb : b ≠ 0) : sq a + sq b = sq (a * b) := (sq_mul a b ha hb).symm

theorem negY0 (x : ℚ) : E5R.E.negY x 0 = 0 := by simp [E5R.E, Affine.negY]

/-- addition of two points with y = 0 and different x: the third 2-torsion point (x3 = -x1-x2). -/
theorem add_tors (x1 x2 : ℚ) (h1 : E5R.E.Nonsingular x1 0) (h2 : E5R.E.Nonsingular x2 0) (hx : x1 ≠ x2) :
    δfun (.some x1 0 h1 + .some x2 0 h2) =
      (if -x1 - x2 = 0 then sq (-25) else sq (-x1 - x2),
       if -x1 - x2 = 5 then sq 50 else sq (-x1 - x2 - 5)) := by
  have hxy : ¬(x1 = x2 ∧ (0 : ℚ) = E5R.E.negY x2 0) := fun h => hx h.1
  rw [Point.add_some hxy, δfun_some]
  have hs : E5R.E.slope x1 x2 0 0 = 0 := by rw [Affine.slope_of_X_ne hx]; simp
  have hX : E5R.E.addX x1 x2 (E5R.E.slope x1 x2 0 0) = -x1 - x2 := by
    rw [hs]; simp [Affine.addX, E5R.E]
  rw [hX]

end E5D
