import FormalConjectures.Millennium.BSD

/-- GAP-L bridge, general: if a curve's Mathlib coefficients are the χ-twist of a sequence c, its L-series IS
    the L-series of the twisted sequence - so a block sum matching LSeries (χ·c) matches the curve. -/
theorem LSeries_of_twist (W : WeierstrassCurve ℚ) (χ c : ℕ → ℤ)
    (hL : ∀ n : ℕ, W.LFunction n = χ n * c n) (s : ℂ) :
    W.toAffine.LSeries s = LSeries (fun n => ((χ n * c n : ℤ) : ℂ)) s := by
  unfold WeierstrassCurve.LSeries
  congr 1
  funext n
  show ((W.LFunction n : ℤ) : ℂ) = _
  rw [hL n]

#print axioms LSeries_of_twist
