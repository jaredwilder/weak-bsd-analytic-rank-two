import FormalConjectures.Millennium.BSD

/-! /solve run 4 step 1 (/impossible): probe the analytic wall's interface. -/
open ArithmeticFunction in
#print ArithmeticFunction.eulerProduct
open WeierstrassCurve.Affine in
#check @HasseWeil.HasMeromorphicContinuation
open WeierstrassCurve.Affine in
#print HasseWeil.HasMeromorphicContinuation

/-- Kernel shot at the wall's first rung: is Mathlib's elliptic L-function multiplicative?
Try the generic Euler-product lemma by name search. -/
example (E : WeierstrassCurve ℚ) : (E.LFunction).IsMultiplicative := by
  unfold WeierstrassCurve.LFunction
  exact?
