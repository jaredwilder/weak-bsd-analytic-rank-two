import EllipticDescent
import K5000FirstMomentOnly
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
open WeierstrassCurve WeierstrassCurve.Affine FearlessSquarefreeAnalytic
#check @AlgebraicClosure.instAlgebra
#check AlgebraicClosure.isAlgebraic
#check IsAlgClosure.isGalois
local instance (priority := 2000) : Algebra ℚ (AlgebraicClosure ℚ) :=
  AlgebraicClosure.instAlgebra ℚ
#synth Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ)
#synth IsAlgClosure ℚ (AlgebraicClosure ℚ)
example : IsGalois ℚ (AlgebraicClosure ℚ) := IsAlgClosure.isGalois _ _
