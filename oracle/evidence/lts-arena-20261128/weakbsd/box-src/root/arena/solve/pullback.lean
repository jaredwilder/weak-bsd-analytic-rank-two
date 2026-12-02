import Mathlib

theorem two_isog_point {K : Type*} [Field K] (a b x y : K) (hx : x ≠ 0)
    (h : y ^ 2 = x * (x ^ 2 + a * x + b)) :
    (y * (b - x ^ 2) / x ^ 2) ^ 2 =
      (y ^ 2 / x ^ 2) * ((y ^ 2 / x ^ 2) ^ 2 - 2 * a * (y ^ 2 / x ^ 2) + (a ^ 2 - 4 * b)) := by
  have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx
  rw [div_pow, mul_pow, h]
  field_simp
  ring

/-- GENERAL x-list pull-back along a 2-isogeny, over any field: if every point of the target
    Y^2 = X (X^2 - 2aX + a^2 - 4b) has X in T, then every point of y^2 = x (x^2 + a x + b) has
    x = 0 or x a root of x^2 + (a - t) x + b for some t in T (at most 2 per t). -/
theorem two_isog_pullback {K : Type*} [Field K] (a b : K) (T : Set K)
    (hT : ∀ X Y : K, Y ^ 2 = X * (X ^ 2 - 2 * a * X + (a ^ 2 - 4 * b)) → X ∈ T)
    (x y : K) (h : y ^ 2 = x * (x ^ 2 + a * x + b)) :
    x = 0 ∨ ∃ t ∈ T, x ^ 2 + (a - t) * x + b = 0 := by
  by_cases hx : x = 0
  · exact Or.inl hx
  right
  refine ⟨y ^ 2 / x ^ 2, hT _ _ (two_isog_point a b x y hx h), ?_⟩
  have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx
  rw [h]
  field_simp
  ring

#print axioms two_isog_pullback
