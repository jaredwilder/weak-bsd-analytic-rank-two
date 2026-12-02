
/-! /solve#5: the 4th curve of the 32a class: y^2 = x^3 + 6x^2 + x (2-isogenous to x^3 - x through (1,0)). -/
/-! (2) the curve. -/
def G6Q : WeierstrassCurve ℚ := ⟨0, 6, 0, 1, 0⟩

theorem G6Q_Δ : G6Q.Δ = 512 := by
  simp [G6Q, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]; norm_num

theorem G6Q_c₄ : G6Q.c₄ = 528 := by
  simp [G6Q, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]; norm_num
