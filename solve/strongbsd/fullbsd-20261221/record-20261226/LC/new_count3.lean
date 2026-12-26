/-- LC23: the curve's discriminant through a real root e of the 2-torsion cubic:
Δ = 16 · (discriminant of the quadratic factor) · (quadratic factor at e)². -/
theorem delta_factor (W : WeierstrassCurve ℝ) (e : ℝ) (he : Polynomial.eval e W.Ψ₂Sq = 0) :
    W.Δ = 16 * ((e + W.b₂ / 4) ^ 2 - 4 * (e ^ 2 + W.b₂ * e / 4 + W.b₄ / 2)) *
      (e ^ 2 + (e + W.b₂ / 4) * e + (e ^ 2 + W.b₂ * e / 4 + W.b₄ / 2)) ^ 2 := by
  simp only [WeierstrassCurve.Ψ₂Sq, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X] at he
  have hb6 : W.b₆ = -(4 * e ^ 3 + W.b₂ * e ^ 2 + 2 * W.b₄ * e) := by linarith
  have hb8 : W.b₈ = (W.b₂ * W.b₆ - W.b₄ ^ 2) / 4 := by
    have h := W.b_relation
    linarith
  unfold WeierstrassCurve.Δ
  rw [hb8, hb6]
  ring

/-- LC23: three real roots. If the quadratic factor has positive discriminant, the 2-torsion cubic is
4 (x - e)(x - e1)(x - e2) with e1 < e2 real. -/
theorem cubic_three_roots (W : WeierstrassCurve ℝ) (e : ℝ) (he : Polynomial.eval e W.Ψ₂Sq = 0)
    (hD : 0 < (e + W.b₂ / 4) ^ 2 - 4 * (e ^ 2 + W.b₂ * e / 4 + W.b₄ / 2)) :
    ∃ e1 e2 : ℝ, e1 < e2 ∧ ∀ x : ℝ, Polynomial.eval x W.Ψ₂Sq = 4 * (x - e) * (x - e1) * (x - e2) := by
  have hs : √((e + W.b₂ / 4) ^ 2 - 4 * (e ^ 2 + W.b₂ * e / 4 + W.b₄ / 2)) *
      √((e + W.b₂ / 4) ^ 2 - 4 * (e ^ 2 + W.b₂ * e / 4 + W.b₄ / 2)) =
      (e + W.b₂ / 4) ^ 2 - 4 * (e ^ 2 + W.b₂ * e / 4 + W.b₄ / 2) := Real.mul_self_sqrt hD.le
  have hpos := Real.sqrt_pos.mpr hD
  refine ⟨(-(e + W.b₂ / 4) - √((e + W.b₂ / 4) ^ 2 - 4 * (e ^ 2 + W.b₂ * e / 4 + W.b₄ / 2))) / 2,
    (-(e + W.b₂ / 4) + √((e + W.b₂ / 4) ^ 2 - 4 * (e ^ 2 + W.b₂ * e / 4 + W.b₄ / 2))) / 2,
    by linarith, fun x => ?_⟩
  rw [cubic_factor W e he x]
  linear_combination (x - e) * hs

/-- LC23: translation by the 2-torsion point (e1, 0) on a cubic with three real roots. With
T(y) = e1 + (e0 - e1)(e2 - e1)/(y - e1), the cubic at T(y) is the cubic at y times T'(y)². This is why the
period integral over the bounded component equals the tail. -/
theorem two_torsion_translate (e0 e1 e2 y : ℝ) (hy : y ≠ e1) :
    4 * ((e1 + (e0 - e1) * (e2 - e1) / (y - e1)) - e0) * ((e1 + (e0 - e1) * (e2 - e1) / (y - e1)) - e1) *
        ((e1 + (e0 - e1) * (e2 - e1) / (y - e1)) - e2) =
      4 * (y - e0) * (y - e1) * (y - e2) * ((e0 - e1) * (e2 - e1) / (y - e1) ^ 2) ^ 2 := by
  have h : y - e1 ≠ 0 := sub_ne_zero.mpr hy
  field_simp
  ring
