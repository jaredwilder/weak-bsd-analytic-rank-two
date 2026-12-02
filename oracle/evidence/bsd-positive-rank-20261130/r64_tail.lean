
/- /solve#3 step 3: THE FAMILY CLOSE split along thesis (B): rank_n = 1 from the uniform 2-descent upper
bound (rank ≤ 1) and an explicit-point lower bound (rank ≥ 1); analytic side = pair_n + log-moment_n. -/
theorem En_rank_of_bounds (n : ℕ) (hle : Module.finrank ℤ (EnQ n).toAffine.Point ≤ 1)
    (hge : 1 ≤ Module.finrank ℤ (EnQ n).toAffine.Point) :
    Module.finrank ℤ (EnQ n).toAffine.Point = 1 := le_antisymm hle hge

/-- GAP (B-upper): uniform 2-descent, rank E_p ≤ 1 for p prime ≡ 5 mod 8. -/
theorem Ep_rank_le_one (n : ℕ) (hn : n ∈ famS) : Module.finrank ℤ (EnQ n).toAffine.Point ≤ 1 := by
  obtain ⟨hp, h8⟩ := hn
  -- descent image ⊆ ⟨-1, 2, p⟩ via En_vieta_square + En_two_torsion_x; local conditions at 2, p cut to dim 1
  sorry

/-- GAP (B-lower): a point of infinite order on E_p (Monsky/Heegner for primes ≡ 5 mod 8). -/
theorem Ep_rank_ge_one (n : ℕ) (hn : n ∈ famS) : 1 ≤ Module.finrank ℤ (EnQ n).toAffine.Point := by
  obtain ⟨hp, h8⟩ := hn
  sorry

/-- GAP (A): the ε = -1 pair with nonzero log-moment, as EnInput minus rank. -/
theorem En_analytic_input (n : ℕ) (hn : n ∈ famS) (hrank : Module.finrank ℤ (EnQ n).toAffine.Point = 1) :
    Nonempty (EnInput n) := by
  sorry

/-- **THE FROZEN FAMILY TARGET**, routed through the split gaps. -/
theorem family_weakBSD_split :
    famS.Infinite ∧ ∀ n ∈ famS, WeierstrassCurve.Affine.NumberField.WeakBSD (EnQ n).toAffine :=
  family_weakBSD_of_inputs (fun n hn =>
    (En_analytic_input n hn (En_rank_of_bounds n (Ep_rank_le_one n hn) (Ep_rank_ge_one n hn))).some)

#print axioms family_weakBSD_split
