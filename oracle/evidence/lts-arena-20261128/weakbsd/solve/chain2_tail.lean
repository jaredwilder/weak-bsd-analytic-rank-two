
/-- The full 2-isogeny x-list chain over any field: every source point has x = 0, or x is a root of
    x^2 + (a - t) x + b for a target value t whose discriminant (a - t)^2 - 4b IS a square.
    Targets t with non-square discriminant contribute nothing - the whole pull-back case analysis in one theorem. -/
theorem two_isog_xlist {K : Type*} [Field K] (a b : K) (T : Set K)
    (hT : ∀ X Y : K, Y ^ 2 = X * (X ^ 2 - 2 * a * X + (a ^ 2 - 4 * b)) → X ∈ T)
    (x y : K) (h : y ^ 2 = x * (x ^ 2 + a * x + b)) :
    x = 0 ∨ ∃ t ∈ T, (∃ r : K, r ^ 2 = (a - t) ^ 2 - 4 * b) ∧ x ^ 2 + (a - t) * x + b = 0 := by
  rcases two_isog_pullback a b T hT x y h with h0 | ⟨t, ht, hq⟩
  · exact Or.inl h0
  · exact Or.inr ⟨t, ht, ⟨2 * x + (a - t), by linear_combination 4 * hq⟩, hq⟩

#print axioms two_isog_xlist
