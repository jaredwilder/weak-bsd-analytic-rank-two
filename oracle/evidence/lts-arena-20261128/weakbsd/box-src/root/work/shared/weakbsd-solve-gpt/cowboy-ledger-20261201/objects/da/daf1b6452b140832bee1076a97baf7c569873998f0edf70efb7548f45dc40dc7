import Mathlib

/-! /solve run 4 step 17 (/jspace): E32's invariants at 2 in valuation form. For y² = x³ - x,
Δ = 64 = 2⁶ and c₄ = 48 = 2⁴·3. Any valuation with v(2) = exp(-1), v(3) = 1 gives
v(Δ) = exp(-6), v(c₄) = exp(-4): exactly the hypotheses of s4j15 / s4t16. -/

open WithZero

def E32Q : WeierstrassCurve ℚ := ⟨0, 0, 0, -1, 0⟩

theorem E32Q_Δ : E32Q.Δ = 64 := by
  simp [E32Q, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]; norm_num

theorem E32Q_c₄ : E32Q.c₄ = 48 := by
  simp [E32Q, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]; norm_num

theorem vals_of_two {K : Type*} [Field K] (v : Valuation K ℤᵐ⁰) (h2 : v 2 = exp (-1 : ℤ))
    (h3 : v 3 = 1) : v 64 = exp (-6 : ℤ) ∧ v 48 = exp (-4 : ℤ) := by
  constructor
  · rw [show (64 : K) = 2 ^ 6 by norm_num, map_pow, h2, ← WithZero.exp_nsmul]; norm_num
  · rw [show (48 : K) = 2 ^ 4 * 3 by norm_num, map_mul, map_pow, h2, h3, mul_one,
      ← WithZero.exp_nsmul]; norm_num
