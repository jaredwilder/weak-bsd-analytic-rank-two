

section BadPrime
open PowerSeries (invOfUnit)

/-- at a place of BAD reduction the local polynomial is 1 - cX (+ 0·X²) with c ∈ {1, -1, 0}. -/
theorem localPolynomial_bad_form (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] (W : WeierstrassCurve K)
    (h : ¬ (W.minimal R).HasGoodReduction R) :
    ∃ c : ℤ, |c| ≤ 1 ∧ W.localPolynomial R = (1 : Polynomial ℤ) - Polynomial.C c * Polynomial.X
      + Polynomial.C 0 * Polynomial.X ^ 2 := by
  unfold WeierstrassCurve.localPolynomial
  simp only [if_neg h]
  split_ifs
  · exact ⟨1, by norm_num, by simp⟩
  · exact ⟨-1, by norm_num, by simp⟩
  · exact ⟨0, by norm_num, by simp⟩

/-- BAD-PRIME RECURSION + BOUND for every curve at every place of bad reduction: the local Euler factor obeys
    b(q^{k+2}) = b(q)·b(q^{k+1}) - 0·b(q^k) and |b(q)| ≤ 1. -/
theorem localEulerFactor_bad (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] (W : WeierstrassCurve K)
    (h : ¬ (W.minimal R).HasGoodReduction R) (hq : 1 < Nat.card (IsLocalRing.ResidueField R)) :
    |W.localEulerFactor R (Nat.card (IsLocalRing.ResidueField R))| ≤ 1 ∧
    ∀ k : ℕ, W.localEulerFactor R (Nat.card (IsLocalRing.ResidueField R) ^ (k + 2)) =
      W.localEulerFactor R (Nat.card (IsLocalRing.ResidueField R)) *
        W.localEulerFactor R (Nat.card (IsLocalRing.ResidueField R) ^ (k + 1))
      - 0 * W.localEulerFactor R (Nat.card (IsLocalRing.ResidueField R) ^ k) := by
  obtain ⟨c, hc, hpoly⟩ := localPolynomial_bad_form R W h
  have hone : W.localEulerFactor R (Nat.card (IsLocalRing.ResidueField R)) = c := by
    unfold WeierstrassCurve.localEulerFactor WeierstrassCurve.localPowerSeries
    have key := ArithmeticFunction.ofPowerSeries_apply_pow (R := ℤ) hq
      (invOfUnit (W.localPolynomial R : PowerSeries ℤ) 1) 1
    rw [pow_one] at key
    rw [key, hpoly]
    exact WeierstrassCurve.coeff_one_inv_quad_poly c 0
  refine ⟨by rw [hone]; exact hc, fun k => ?_⟩
  rw [hone]
  unfold WeierstrassCurve.localEulerFactor WeierstrassCurve.localPowerSeries
  rw [ArithmeticFunction.ofPowerSeries_apply_pow (R := ℤ) hq,
    ArithmeticFunction.ofPowerSeries_apply_pow (R := ℤ) hq,
    ArithmeticFunction.ofPowerSeries_apply_pow (R := ℤ) hq]
  rw [hpoly]
  have key := coeff_inv_quad_rec c 0 k
  simp only [Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul,
    Polynomial.coe_C, Polynomial.coe_X, Polynomial.coe_pow]
  simp only [map_zero, zero_mul, add_zero, sub_zero] at key ⊢
  linarith [key]

end BadPrime

#print axioms localEulerFactor_bad
