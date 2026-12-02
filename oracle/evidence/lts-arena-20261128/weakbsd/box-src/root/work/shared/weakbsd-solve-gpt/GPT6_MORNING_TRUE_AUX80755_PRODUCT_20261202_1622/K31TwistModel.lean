import ActualQuadraticTwist31
import Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange
import Mathlib
/-!
This is the ACTUAL underlying imaginary quadratic field K=Q(sqrt(-31)),
not just the formal numerical factor31: construct the true ordinary
Weierstrass variable change over K relating actual E2605 and E80755.
This is a rigorous algebraic quadratic twist identification at the
curve-model level, not yet the modular-parametrization height formula.
-/
namespace GPT6ActualAuxProduct
open WeierstrassCurve FearlessSquarefreeAnalytic
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

abbrev K31 := QuadraticAlgebra ℚ (-31) 0
local instance : Fact (∀ r:ℚ,r^2≠(-31:ℚ)+0*r) :=
  ⟨fun r h => by nlinarith [sq_nonneg r]⟩

abbrev sqrtNeg31 : K31 := QuadraticAlgebra.omega

/-- Genuine root s^2=-31 in the actual field Q(sqrt(-31)). -/
theorem true_sqrt_minus31 : sqrtNeg31^2=(-31:K31) := by
  decide +kernel

theorem true_sqrt_minus31_ne_zero : sqrtNeg31≠0 := by
  intro h
  have him := congrArg QuadraticAlgebra.im h
  change (1:ℚ)=0 at him
  norm_num at him

noncomputable def sqrtNeg31Unit : K31ˣ := Units.mk0 sqrtNeg31 true_sqrt_minus31_ne_zero

noncomputable def actualQuadraticTwistChange : VariableChange K31 :=
  ⟨sqrtNeg31Unit,0,0,0⟩

/-- Explicit exact curve-level quadratic twist isomorphism: the
u=sqrt(-31) variable change sends actual E80755 to actual E2605
inside the genuine imaginary quadratic number field. -/
theorem true_E80755_is_actual_K31_quadratic_twist_of_E2605 :
  actualQuadraticTwistChange • ((W 80755).baseChange K31) =
   ((W 2605).baseChange K31) := by
  have hscale : ((sqrtNeg31Unit:K31)^4)=(961:K31) := by
    change sqrtNeg31^4 = 961
    calc
      sqrtNeg31^4 = (sqrtNeg31^2)^2 := by ring
      _ = (-31:K31)^2 := by rw [true_sqrt_minus31]
      _ = 961 := by norm_num
  apply WeierstrassCurve.ext
  all_goals
    simp [actualQuadraticTwistChange,
      WeierstrassCurve.variableChange_def,
      FearlessSquarefreeAnalytic.W, FearlessSquarefreeCoeff.EnQ,
      WeierstrassCurve.baseChange]
  rw [hscale]
  norm_num

#print axioms true_sqrt_minus31
#print axioms true_E80755_is_actual_K31_quadratic_twist_of_E2605
end GPT6ActualAuxProduct
