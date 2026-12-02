import Mathlib
/-! GENERAL kernel-seam theorem (the last link of every CM-twist close): a weighted list of block shifts and the
residue-class finset it enumerates give the SAME block sum, for ANY block function g. E5's T_S5_seam is the
instance L = T, S = S5. -/

theorem list_finset_seam (g : ℤ → ℤ → ℂ) (L : List (ℤ × ℕ × ℕ)) (S : Finset (ℤ × ℤ)) (W : ℤ → ℤ → ℤ)
    (hS : S = (L.map (fun t => ((t.2.2 : ℤ), (t.2.1 : ℤ)))).toFinset)
    (hnd : (L.map (fun t => ((t.2.2 : ℤ), (t.2.1 : ℤ)))).Nodup)
    (hw : ∀ t ∈ L, t.1 = W (t.2.2 : ℤ) (t.2.1 : ℤ)) :
    (L.map (fun t => (t.1 : ℂ) * g (t.2.2 : ℤ) (t.2.1 : ℤ))).sum = ∑ i ∈ S, (W i.1 i.2 : ℂ) * g i.1 i.2 := by
  rw [hS, List.sum_toFinset _ hnd, List.map_map]
  congr 1
  apply List.map_congr_left
  intro t ht
  simp only [Function.comp]
  rw [hw t ht]

#print axioms list_finset_seam
