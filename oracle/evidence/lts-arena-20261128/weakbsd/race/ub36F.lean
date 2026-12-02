/-! (7) L-function = E32's, and WEAK BSD. -/
open WeierstrassCurve IsDedekindDomain in
theorem G6_card_eq (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    (hodd : ((2 : ℤ) : NumberField.RingOfIntegers ℚ) ∉ v.asIdeal) :
    Nat.card ((minimal (v.adicCompletionIntegers ℚ) (G6Q.baseChange (v.adicCompletion ℚ))).reduction
        (v.adicCompletionIntegers ℚ)).toAffine.Point =
      Nat.card ((minimal (v.adicCompletionIntegers ℚ) (E32Q.baseChange (v.adicCompletion ℚ))).reduction
        (v.adicCompletionIntegers ℚ)).toAffine.Point := by
  set p := (Rat.HeightOneSpectrum.primesEquiv v : ℕ)
  haveI hpF : Fact p.Prime := ⟨(Rat.HeightOneSpectrum.primesEquiv v).2⟩
  have hp2 : p ≠ 2 := by
    intro h; apply hodd
    rw [int_mem_place_iff]; rw [show ((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ) = 2 by exact_mod_cast h]
  have hvv : v = (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm ⟨p, hpF.out⟩ :=
    ((Equiv.symm_apply_apply _ v).symm)
  have A := G6_red_count_odd p hp2
  have B := E32_red_count_odd p hp2
  try simp only at A B
  rw [← hvv] at A B
  rw [A, B]
  have hch : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  rw [count_G6_eq hch]

open WeierstrassCurve IsDedekindDomain in
theorem G6_LFunction : G6Q.LFunction = E32Q.LFunction := by
  unfold WeierstrassCurve.LFunction
  congr 1
  funext p
  unfold localEulerFactor localPowerSeries
  congr 2
  by_cases h2 : ((2 : ℤ) : NumberField.RingOfIntegers ℚ) ∈ p.asIdeal
  · have hv := two_place p h2
    rw [localPolynomial_eq_one_of_bad _ _ (G6_not_good_at_two p hv) (G6_not_mult_at_two p hv),
      localPolynomial_eq_one_of_bad _ _ (E32_not_good_at_two p hv) (E32_not_mult_at_two p hv)]
  · unfold localPolynomial
    rw [if_pos (G6_good_at_odd p h2), if_pos (E32_good_at_odd p h2), G6_card_eq p h2]

/-- **WEAK BSD FOR y² = x³ − 6x² + x**, unconditional. -/
theorem G6_weakBSD : WeierstrassCurve.Affine.NumberField.WeakBSD G6R.E := by
  apply weakBSD_E32_of_coeff
  · show (⟨0, 0, 0, -1, 0⟩ : WeierstrassCurve ℚ).LFunction = G6Q.LFunction
    exact G6_LFunction.symm
  · rw [E32R.rank_zero, G6R.rank_zero]

#print axioms G6_weakBSD
