

theorem sqfree_prime_nat (p : ℕ) (hp : p.Prime) : Squarefree p :=
  Nat.squarefree_iff_prime_squarefree.mpr (fun q hq h => by
    have h1 : q * q ∣ p := h
    have h2 : q ∣ p := dvd_trans (dvd_mul_right q q) h1
    have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).1 h2
    subst hqp
    have := Nat.le_of_dvd hq.pos h1
    nlinarith [hq.two_le])

/-- E29: y² = x³ − 841x, 2-cover point (142129/4900, 1082367/343000). Reduced to En_data_gap6 at n = 29. -/
theorem E29_weakBSD (W : WeierstrassCurve ℚ) [Module.Finite ℤ W.toAffine.Point]
    (hW : W = ⟨0, 0, 0, -(((29 : ℕ) : ℚ) ^ 2), 0⟩) :
    WeierstrassCurve.Affine.NumberField.WeakBSD W.toAffine := by
  have h0 : W.toAffine.Nonsingular (142129 / 4900) (1082367 / 343000) := by
    subst hW
    rw [WeierstrassCurve.Affine.nonsingular_iff]
    refine ⟨by rw [WeierstrassCurve.Affine.equation_iff]; norm_num, ?_⟩
    left; norm_num
  exact congruent_family_weakBSD6 W 29 hW (sqfree_prime_nat 29 (by norm_num)) (by norm_num) _ _ h0 (by norm_num)

/-- E37: y² = x³ − 1369x, 2-cover point (−1764/21025, 32672766/3048625). Reduced to En_data_gap6 at n = 37. -/
theorem E37_weakBSD (W : WeierstrassCurve ℚ) [Module.Finite ℤ W.toAffine.Point]
    (hW : W = ⟨0, 0, 0, -(((37 : ℕ) : ℚ) ^ 2), 0⟩) :
    WeierstrassCurve.Affine.NumberField.WeakBSD W.toAffine := by
  have h0 : W.toAffine.Nonsingular (-1764 / 21025) (32672766 / 3048625) := by
    subst hW
    rw [WeierstrassCurve.Affine.nonsingular_iff]
    refine ⟨by rw [WeierstrassCurve.Affine.equation_iff]; norm_num, ?_⟩
    left; norm_num
  exact congruent_family_weakBSD6 W 37 hW (sqfree_prime_nat 37 (by norm_num)) (by norm_num) _ _ h0 (by norm_num)

#print axioms E29_weakBSD
#print axioms E37_weakBSD
