

/-! /solve#6 step 9 (/jspace) shot: chord_vieta LIFTED to Mathlib points on E5 - the 2-descent map
δ(P) = (x, x-5) mod squares is multiplicative on every generic chord P1 + P2 (x1 ≠ x2). -/
namespace E5R
open WeierstrassCurve WeierstrassCurve.Affine

theorem chord_delta (x1 y1 x2 y2 : ℚ) (h1 : E.Nonsingular x1 y1) (h2 : E.Nonsingular x2 y2)
    (hx : x1 ≠ x2) :
    ∃ x3 y3 : ℚ, ∃ h3 : E.Nonsingular x3 y3,
      Point.some x1 y1 h1 + Point.some x2 y2 h2 = Point.some x3 y3 h3 ∧
      (∃ s : ℚ, x1 * x2 * x3 = s ^ 2) ∧ (∃ t : ℚ, (x1 - 5) * (x2 - 5) * (x3 - 5) = t ^ 2) := by
  have hxy : ¬(x1 = x2 ∧ y1 = E.negY x2 y2) := fun h => hx h.1
  refine ⟨_, _, _, Point.add_some hxy, ?_⟩
  have hl : E.slope x1 x2 y1 y2 = (y1 - y2) / (x1 - x2) := Affine.slope_of_X_ne hx
  have hX : E.addX x1 x2 (E.slope x1 x2 y1 y2) =
      ((y1 - y2) / (x1 - x2)) ^ 2 - x1 - x2 := by
    rw [Affine.addX, hl]; simp [E]
  rw [hX]
  obtain ⟨A, B⟩ := chord_vieta 5 x1 y1 x2 y2 hx (eqn h1) (eqn h2)
  exact ⟨⟨_, A⟩, ⟨_, B⟩⟩

end E5R

#print axioms E5R.chord_delta
