import FormalConjectures.WeakBSDPriv.E32Close
/- kbk process round 4: 36a1 a_p formula at every prime not dividing 6, transplanted from E32_ap_formula. -/
def C36Q' : WeierstrassCurve ℚ := ⟨0, 0, 0, 0, 1⟩

theorem C36_ap_formula_shape (p : ℕ) (hp : p.Prime)
    (hgood : let v := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm ⟨p, hp⟩
      ((C36Q'.baseChange (v.adicCompletion ℚ)).minimal (v.adicCompletionIntegers ℚ)).HasGoodReduction
        (v.adicCompletionIntegers ℚ)) :
    let v := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm ⟨p, hp⟩
    C36Q'.LFunction p = (p : ℤ) + 1 -
      Nat.card (((C36Q'.baseChange (v.adicCompletion ℚ)).minimal (v.adicCompletionIntegers ℚ)).reduction
        (v.adicCompletionIntegers ℚ)).toAffine.Point := by
  intro v
  have hpv : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = p := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have h := WeierstrassCurve.LFunction_apply_prime_of_good C36Q' v hgood
  rw [hpv] at h
  exact h

#print axioms C36_ap_formula_shape
