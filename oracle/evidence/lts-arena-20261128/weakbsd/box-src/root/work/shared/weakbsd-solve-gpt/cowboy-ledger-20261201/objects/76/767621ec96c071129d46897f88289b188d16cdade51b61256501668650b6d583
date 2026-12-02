import FormalConjectures.Millennium.BSD
/-! /solve step 3 (/jspace) volley: test ideas 1-5 of the CM route at the kernel. -/
open HurwitzZeta
-- idea 1: kernel regularity + decay names for the WeakFEPair fields
#check @continuousOn_evenKernel
#check @continuousOn_oddKernel
#check @isBigO_atTop_evenKernel_sub
#check @isBigO_atTop_oddKernel
#check @isBigO_atTop_sinKernel
#check @hurwitzOddFEPair
-- idea 2: what a_p Mathlib's local factor owes
#print WeierstrassCurve.localEulerFactor
-- idea 3: Fermat right-triangle descent (rank 0 of y^2 = x^3 - x)
#check @not_fermat_42
#check @Fermat42
-- idea 5: sums of two squares + Jacobi sums
#check @Nat.Prime.sq_add_sq
#check @jacobiSum

-- idea 1 shot: the CM kernel is locally integrable on (0, inf)
theorem cmKernel_locallyIntegrable (a b : UnitAddCircle) :
    MeasureTheory.LocallyIntegrableOn (fun x : ℝ => evenKernel a x * oddKernel b x) (Set.Ioi 0) := by
  apply ContinuousOn.locallyIntegrableOn _ measurableSet_Ioi
  exact (continuousOn_evenKernel a).mul (continuousOn_oddKernel b)

-- idea 3 shot: rank-0 descent input for y^2 = x^3 - x is already in Mathlib
theorem fermat_input {a b c : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) : a ^ 4 + b ^ 4 ≠ c ^ 2 :=
  not_fermat_42 ha hb
