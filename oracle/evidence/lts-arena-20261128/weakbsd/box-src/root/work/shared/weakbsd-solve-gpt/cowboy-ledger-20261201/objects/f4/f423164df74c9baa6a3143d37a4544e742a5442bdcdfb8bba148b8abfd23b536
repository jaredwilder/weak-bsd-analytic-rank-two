
/- /solve run 6 step 12 (/thinkbigger): Λ_E32 IS the Mellin transform of the theta-product kernel. -/
#print WeakFEPair.Λ
#check @WeakFEPair.Λ
example (s : ℂ) : LambdaE32 s =
    mellin (fun t => ((HurwitzZeta.evenKernel ((0 : ℝ) : UnitAddCircle) t *
        HurwitzZeta.oddKernel ((1 / 4 : ℝ) : UnitAddCircle) t : ℝ) : ℂ)) s +
    mellin (fun t => ((HurwitzZeta.evenKernel ((1 / 2 : ℝ) : UnitAddCircle) t *
        HurwitzZeta.oddKernel ((-(1 / 4) : ℝ) : UnitAddCircle) t : ℝ) : ℂ)) s := by
  unfold LambdaE32
  simp [WeakFEPair.Λ, WeakFEPair.Λ₀, cmFEPair]
