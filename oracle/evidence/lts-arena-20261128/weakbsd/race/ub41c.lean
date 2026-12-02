theorem not_torsion : ¬ IsOfFinAddOrder P := by
  intro hfin
  set N := addOrderOf P
  have hN : 0 < N := hfin.addOrderOf_pos
  -- pigeonhole on k ↦ 2^(k+1) mod N over k ∈ range (N+1)
  obtain ⟨a, ha, b, hb, hab, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (N + 1)) (t := Finset.range N) (f := fun k => 2 ^ (k + 1) % N)
    (by simp) (fun k _ => by simp [Nat.mod_lt _ hN])
  have hpt : (2 ^ (a + 1)) • P = (2 ^ (b + 1)) • P := by
    rw [← mod_addOrderOf_nsmul, ← mod_addOrderOf_nsmul (n := 2 ^ (b + 1))]
    exact congrArg (· • P) heq
  obtain ⟨xa, ya, ha', hka, hva⟩ := chain a
  obtain ⟨xb, yb, hb', hkb, hvb⟩ := chain b
  rw [hka, hkb] at hpt
  simp only [Point.some.injEq] at hpt
  rw [hpt.1] at hva
  rw [hva] at hvb
  have : (a : ℤ) = b := by linarith
  exact hab (by exact_mod_cast this)

/-- **GAP B, LOWER HALF: rank of y² = x³ − 25x is at least 1.** -/
theorem rank_pos : 1 ≤ Module.finrank ℤ E.Point := by
  haveI : Module.Finite ℤ E.Point := mordell_weil_Q E
  by_contra h0
  push_neg at h0
  have h00 : Module.finrank ℤ E.Point = 0 := by omega
  rw [Module.finrank_eq_zero_iff] at h00
  obtain ⟨a, ha, haP⟩ := h00 P
  apply not_torsion
  exact (isOfFinAddOrder_iff_zsmul_eq_zero).2 ⟨a, ha, haP⟩

end E5R

#print axioms E5R.rank_pos
