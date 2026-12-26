namespace FullBSDQ.LC

/-- LC18: a continuous real function with no zero on an open interval keeps its sign there. -/
theorem sign_const_on_Ioo (g : ℝ → ℝ) (a b : ℝ) (hg : ContinuousOn g (Set.Ioo a b))
    (h0 : ∀ t ∈ Set.Ioo a b, g t ≠ 0) (x y : ℝ) (hx : x ∈ Set.Ioo a b) (hy : y ∈ Set.Ioo a b)
    (hneg : g x < 0) : g y < 0 := by
  by_contra hcon
  have hy0 : 0 < g y := lt_of_le_of_ne (not_lt.mp hcon) (Ne.symm (h0 y hy))
  have hsub := isPreconnected_Ioo.intermediate_value hx hy hg
  obtain ⟨t, ht, hgt⟩ := hsub ⟨hneg.le, hy0.le⟩
  exact h0 t ht hgt

end FullBSDQ.LC

#print axioms FullBSDQ.LC.sign_const_on_Ioo
