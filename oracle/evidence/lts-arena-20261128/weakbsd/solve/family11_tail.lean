

theorem sqfree_prime_nat' (p : ℕ) (hp : p.Prime) : Squarefree p :=
  Nat.squarefree_iff_prime_squarefree.mpr (fun q hq h => by
    have h1 : q * q ∣ p := h
    have h2 : q ∣ p := dvd_trans (dvd_mul_right q q) h1
    have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).1 h2
    subst hqp
    have := Nat.le_of_dvd hq.pos h1
    nlinarith [hq.two_le])

/-- E53: y² = x³ − 2809x, Heegner point from PARI. Weak BSD from the descent count (CLEAN in descn/e53d.lean),
    reduced via congruent_family_weakBSD10 to En_kernel_head_gap at n = 53. -/
theorem E53_weakBSD (W : WeierstrassCurve ℚ) [Module.Finite ℤ W.toAffine.Point]
    (hW : W = ⟨0, 0, 0, -(((53 : ℕ) : ℚ) ^ 2), 0⟩)
    (hq : Nat.card (W.toAffine.Point ⧸ (zsmulAddGroupHom (α := W.toAffine.Point) 2).range) ≤ 15) :
    WeierstrassCurve.Affine.NumberField.WeakBSD W.toAffine := by
  have h0 : W.toAffine.Nonsingular (160669154493 / 714867169) (62585670261174060 / 19113403497553) := by
    subst hW
    rw [WeierstrassCurve.Affine.nonsingular_iff]
    refine ⟨by rw [WeierstrassCurve.Affine.equation_iff]; norm_num, ?_⟩
    left; norm_num
  exact congruent_family_weakBSD10 W 53 hW (sqfree_prime_nat' 53 (by norm_num)) (by norm_num) _ _ h0
    (by norm_num) hq

/-- E61: y² = x³ − 3721x, Heegner point from PARI. -/
theorem E61_weakBSD (W : WeierstrassCurve ℚ) [Module.Finite ℤ W.toAffine.Point]
    (hW : W = ⟨0, 0, 0, -(((61 : ℕ) : ℚ) ^ 2), 0⟩)
    (hq : Nat.card (W.toAffine.Point ⧸ (zsmulAddGroupHom (α := W.toAffine.Point) 2).range) ≤ 15) :
    WeierstrassCurve.Affine.NumberField.WeakBSD W.toAffine := by
  have h0 : W.toAffine.Nonsingular (1360710469 / 1852321) (50020275760260 / 2521008881) := by
    subst hW
    rw [WeierstrassCurve.Affine.nonsingular_iff]
    refine ⟨by rw [WeierstrassCurve.Affine.equation_iff]; norm_num, ?_⟩
    left; norm_num
  exact congruent_family_weakBSD10 W 61 hW (sqfree_prime_nat' 61 (by norm_num)) (by norm_num) _ _ h0
    (by norm_num) hq

#print axioms E53_weakBSD
#print axioms E61_weakBSD
