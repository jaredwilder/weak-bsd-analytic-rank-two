/-- LC22: where the 2-torsion cubic is not positive the period integrand is zero, so the period integral over
(-∞, e] vanishes when the cubic is ≤ 0 on that whole half-line. -/
theorem rest_zero_of_nonpos (W : WeierstrassCurve ℝ) (e : ℝ)
    (h : ∀ x ≤ e, Polynomial.eval x W.Ψ₂Sq ≤ 0) :
    (∫ x in Set.Iic e, W.realPeriodIntegrand x) = 0 := by
  apply MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero
  intro x hx
  unfold WeierstrassCurve.realPeriodIntegrand
  rw [Real.sqrt_eq_zero'.mpr (h x hx), inv_zero]

/-- LC22: the 2-torsion cubic factors through any real root e:
Ψ₂Sq(x) = 4 (x - e) (x² + (e + b₂/4) x + (e² + b₂ e/4 + b₄/2)). -/
theorem cubic_factor (W : WeierstrassCurve ℝ) (e : ℝ) (he : Polynomial.eval e W.Ψ₂Sq = 0) (x : ℝ) :
    Polynomial.eval x W.Ψ₂Sq =
      4 * (x - e) * (x ^ 2 + (e + W.b₂ / 4) * x + (e ^ 2 + W.b₂ * e / 4 + W.b₄ / 2)) := by
  simp only [WeierstrassCurve.Ψ₂Sq, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X] at he ⊢
  linear_combination he

/-- LC22: one real root. If the quadratic factor has negative discriminant, the cubic is ≤ 0 everywhere at or
below the root e. -/
theorem psi_nonpos_below (W : WeierstrassCurve ℝ) (e : ℝ) (he : Polynomial.eval e W.Ψ₂Sq = 0)
    (hD : (e + W.b₂ / 4) ^ 2 - 4 * (e ^ 2 + W.b₂ * e / 4 + W.b₄ / 2) < 0) (x : ℝ) (hx : x ≤ e) :
    Polynomial.eval x W.Ψ₂Sq ≤ 0 := by
  rw [cubic_factor W e he x]
  have hq : 0 < x ^ 2 + (e + W.b₂ / 4) * x + (e ^ 2 + W.b₂ * e / 4 + W.b₄ / 2) := by
    nlinarith [sq_nonneg (x + (e + W.b₂ / 4) / 2)]
  have h4 : 4 * (x - e) ≤ 0 := by linarith
  exact mul_nonpos_of_nonpos_of_nonneg h4 hq.le
