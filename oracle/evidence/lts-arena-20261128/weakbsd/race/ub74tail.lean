

/- /solve#6 step 19 r2: δ_add CLOSED for every pair of affine points with x ∉ {0, 5}, INCLUDING chords
whose third point is the 2-torsion point (0,0) or (5,0). No sorry. -/
namespace E5D
open WeierstrassCurve WeierstrassCurve.Affine

theorem δfun_some (x y : ℚ) (h : E5R.E.Nonsingular x y) :
    δfun (.some x y h) = (if x = 0 then sq (-25) else sq x, if x = 5 then sq 50 else sq (x - 5)) := rfl

theorem δ_chord_full (x1 y1 x2 y2 : ℚ) (h1 : E5R.E.Nonsingular x1 y1) (h2 : E5R.E.Nonsingular x2 y2)
    (hx : x1 ≠ x2) (a0 : x1 ≠ 0) (a5 : x1 ≠ 5) (b0 : x2 ≠ 0) (b5 : x2 ≠ 5) :
    δfun (.some x1 y1 h1 + .some x2 y2 h2) = δfun (.some x1 y1 h1) + δfun (.some x2 y2 h2) := by
  have hxy : ¬(x1 = x2 ∧ y1 = E5R.E.negY x2 y2) := fun h => hx h.1
  rw [Point.add_some hxy, δfun_some, δfun_some, δfun_some]
  have hd : x1 - x2 ≠ 0 := sub_ne_zero.2 hx
  have hl : E5R.E.slope x1 x2 y1 y2 = (y1 - y2) / (x1 - x2) := Affine.slope_of_X_ne hx
  have hX : E5R.E.addX x1 x2 (E5R.E.slope x1 x2 y1 y2) = ((y1 - y2) / (x1 - x2)) ^ 2 - x1 - x2 := by
    rw [Affine.addX, hl]; simp [E5R.E]
  rw [hX]
  obtain ⟨A, B⟩ := chord_vieta 5 x1 y1 x2 y2 hx (E5R.eqn h1) (E5R.eqn h2)
  set l := (y1 - y2) / (x1 - x2) with hl'
  set x3 := l ^ 2 - x1 - x2 with hx3
  have hy2 : y2 = l * x2 + (y1 - l * x1) := by rw [hl']; field_simp; ring
  rw [if_neg a0, if_neg a5, if_neg b0, if_neg b5, Prod.mk_add_mk]
  by_cases c0 : x3 = 0
  · have c5 : x3 ≠ 5 := by rw [c0]; norm_num
    rw [if_pos c0, if_neg c5]
    rw [c0] at A B
    have hν : y1 - l * x1 = 0 := by
      have : (y1 - l * x1) ^ 2 = 0 := by rw [← A]; ring
      exact pow_eq_zero_iff (two_ne_zero) |>.1 this
    have hcol : y1 * x2 = y2 * x1 := by rw [hy2]; linear_combination (x2 - x1) * hν
    have hab := origin_chord_vieta 5 x1 y1 x2 y2 hx a0 b0 (E5R.eqn h1) (E5R.eqn h2) hcol
    have := δ_origin_classes x1 x2 (l * 5 + (y1 - l * x1)) a0 b0 a5 b5 (by linear_combination hab)
      (by linear_combination B)
    rw [Prod.mk_add_mk] at this
    simpa [c0] using this
  · by_cases c5 : x3 = 5
    · rw [if_neg c0, if_pos c5, c5]
      rw [c5] at A B
      have hν : l * 5 + (y1 - l * x1) = 0 := by
        have : (l * 5 + (y1 - l * x1)) ^ 2 = 0 := by rw [← B]; ring
        exact pow_eq_zero_iff (two_ne_zero) |>.1 this
      have hcol : y1 * (x2 - 5) = y2 * (x1 - 5) := by rw [hy2]; linear_combination (x2 - x1) * hν
      have hab := n_chord_vieta 5 x1 y1 x2 y2 hx a5 b5 (E5R.eqn h1) (E5R.eqn h2) hcol
      have := δ_five_classes x1 x2 (y1 - l * x1) a0 b0 a5 b5 (by linear_combination hab)
        (by linear_combination A)
      rw [Prod.mk_add_mk] at this
      exact this
    · rw [if_neg c0, if_neg c5]
      exact Prod.ext (sq_chord _ _ _ _ a0 b0 c0 A)
        (sq_chord _ _ _ _ (sub_ne_zero.2 a5) (sub_ne_zero.2 b5) (sub_ne_zero.2 c5) B)

end E5D

#print axioms E5D.δ_chord_full
