
/- /solve#3 step 5, shot at GAP T1 (rank ≤ 1 via 2-descent): the descent map's kernel side for every E_n.
For 2P = (x', y'): x', x' - n, x' + n are all rational squares (2E(ℚ) ⊆ ker δ), uniformly in n. -/
theorem En_double_squares (n x y : ℚ) (hy : y ≠ 0) (h : y ^ 2 = x ^ 3 - n ^ 2 * x) :
    let x' := ((3 * x ^ 2 - n ^ 2) / (2 * y)) ^ 2 - 2 * x
    x' = ((x ^ 2 + n ^ 2) / (2 * y)) ^ 2 ∧
    x' - n = ((x ^ 2 - 2 * n * x - n ^ 2) / (2 * y)) ^ 2 ∧
    x' + n = ((x ^ 2 + 2 * n * x - n ^ 2) / (2 * y)) ^ 2 := by
  intro x'
  refine ⟨?_, ?_, ?_⟩ <;> (simp only [x']; field_simp; rw [h]; ring)

/-- GAP T1 reduced: rank ≤ 1 follows once the descent image δ(E(ℚ)) ⊆ (ℚˣ/ℚˣ²)³ has size ≤ 2·|E[2]|·... ;
stated here as the image-size bound (OPEN). -/
theorem triangle_rank_le_one_of_image (t : ℤ) (ht : t ∈ triS)
    (himg : ∀ (S : Finset (EnQ (nT t)).toAffine.Point), (∀ P ∈ S, ∀ Q ∈ S, P ≠ Q → P - Q ∉
      Set.range (fun R : (EnQ (nT t)).toAffine.Point => (2 : ℤ) • R)) → S.card ≤ 8) :
    Module.finrank ℤ (EnQ (nT t)).toAffine.Point ≤ 1 := by
  sorry

#print axioms En_double_squares
