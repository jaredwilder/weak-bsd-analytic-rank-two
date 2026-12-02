import Mathlib

/-! kbk round 1/3: the ARITHMETIC CORE of "E32 has additive reduction at 2".
Mathlib (probe printed this round): good = minimal model with v(Δ)=1; multiplicative = minimal with
v(Δ)<1 and v(c₄)=1. For E32: Δ = 64 = 2⁶, c₄ = 48 = 2⁴·3. Any model C•E has Δ' = u⁻¹²Δ, c₄' = u⁻⁴c₄.
In exponents (n = ord₂ u): ord Δ' = 6 - 12n, ord c₄' = 4 - 4n. -/

/-- No model has unit discriminant: 6 - 12n = 0 has no integer solution. -/
theorem E32_two_not_good (n : ℤ) : 6 - 12 * n ≠ 0 := by omega

/-- A model with unit c₄ (n = 1) has ord Δ' = -6 < 0, so is not integral: never multiplicative. -/
theorem E32_two_not_mult (n : ℤ) (hc4 : 4 - 4 * n = 0) : 6 - 12 * n < 0 := by omega

/-- Integral models have n ≤ 0 (ord Δ' ≥ 0 forces 12n ≤ 6), so ord c₄' = 4 - 4n ≥ 4 > 0. -/
theorem E32_two_c4_nonunit (n : ℤ) (hint : 0 ≤ 6 - 12 * n) : 0 < 4 - 4 * n := by omega

#print WeierstrassCurve.HasSplitMultiplicativeReduction
