

/- /solve#6 step 16 (/thinkbigger) shot at GAP B2.1: δ_add WIRED for every pair of affine points with
x ∉ {0, 5} - chords, doubling, inverse pairs. Honest sorries left: y = 0 doubling (2-torsion), and the
chord third point landing on x ∈ {0, 5} (inside δ_chord_classes'). -/
namespace E5D
open WeierstrassCurve WeierstrassCurve.Affine

theorem δ_add_affine (x1 y1 x2 y2 : ℚ) (h1 : E5R.E.Nonsingular x1 y1) (h2 : E5R.E.Nonsingular x2 y2)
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
  · obtain ⟨x3, y3, h3, hsum, hs, ht⟩ := E5R.chord_delta x1 y1 x2 y2 h1 h2 hx
    rw [hsum]
    exact δ_chord_classes' x1 y1 x2 y2 x3 y3 h1 h2 h3 hs ht

end E5D

#print axioms E5D.δ_add_affine
