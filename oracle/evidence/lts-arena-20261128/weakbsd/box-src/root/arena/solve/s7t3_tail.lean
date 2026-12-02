
/- /solve run 7 step 2: WeakBSD E32 with ONLY the p = 3 reduction count left. -/
theorem E32_weakBSD_of_p3
    (h3 : let w := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm
        ⟨3, Nat.prime_three⟩
      Nat.card (((E32Q.baseChange (w.adicCompletion ℚ)).minimal (w.adicCompletionIntegers ℚ)).reduction
        (w.adicCompletionIntegers ℚ)).toAffine.Point =
      (Finset.univ.filter fun xy : ZMod 3 × ZMod 3 => xy.2 ^ 2 = xy.1 ^ 3 - xy.1).card + 1) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E32R.E := by
  apply E32_weakBSD_of_count
  intro p hpF hp2
  have hap := E32_ap_formula p hpF.out hp2
  simp only at hap
  rw [hap]
  have hc : Nat.card (((E32Q.baseChange
      ((Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm ⟨p, hpF.out⟩
        |>.adicCompletion ℚ)).minimal
      (((Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm ⟨p, hpF.out⟩)
        |>.adicCompletionIntegers ℚ)).reduction
      (((Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm ⟨p, hpF.out⟩)
        |>.adicCompletionIntegers ℚ)).toAffine.Point =
      (Finset.univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 - xy.1).card + 1 := by
    by_cases hp3 : p = 3
    · subst hp3; exact h3
    · exact E32_red_count_ge5 p hp2 hp3
  rw [hc]
  push_cast
  ring

#print axioms E32_weakBSD_of_p3
