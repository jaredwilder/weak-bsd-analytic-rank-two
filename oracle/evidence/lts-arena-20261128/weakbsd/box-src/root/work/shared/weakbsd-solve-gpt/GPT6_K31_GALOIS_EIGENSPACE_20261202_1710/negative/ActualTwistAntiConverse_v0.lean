import ActualAntiTwistCoordinates
import K31TwistModel
import Mathlib
/-! True coordinate-level converse to the K31 anti-invariant
E2605 -> rational E80755 quadratic-twist relation. The formula
constructs a genuine nonsingular K31 point and proves exact sign
under the actual quadratic Galois involution. -/
namespace BSDQuadraticFixed
open WeierstrassCurve WeierstrassCurve.Affine GPT6ActualAuxProduct
set_option maxHeartbeats 30000000
set_option maxRecDepth 20000
local instance : Fact (∀ r:ℚ,r^2 ≠ (-31:ℚ)+0*r) := ⟨fun r h => by nlinarith [sq_nonneg r]⟩
noncomputable section
local instance : DecidableEq K31 := Classical.decEq _

/-- The converse genuinely constructs an E2605(K31) anti-invariant
point from any rational E80755 solution. Nothing depends on assumed
analytic or arithmetic BSD of the auxiliary curve. -/
theorem true_E80755_rational_solution_gives_K31_anti_point
    (X Y:ℚ) (hsol:Y^2=X^3-80755^2*X) :
    ∃ (x y:K31) (h:(E2605.baseChange K31).Nonsingular x y),
      x=algebraMap ℚ K31 (-X/31) ∧
      y=(algebraMap ℚ K31 (Y/961))*sqrtNeg31 ∧
      conjPoint31 E2605 (Point.some x y h) = -(Point.some x y h) := by
  let x:K31 := algebraMap ℚ K31 (-X/31)
  let y:K31 := (algebraMap ℚ K31 (Y/961))*sqrtNeg31
  have hqr : (-31:ℚ)*(Y/961)^2 = (-X/31)^3-6786025*(-X/31) := by
    field_simp
    linear_combination (-1:ℚ)*hsol
  have heq : y^2=x^3-(6786025:K31)*x := by
    dsimp [x,y]
    rw [mul_pow,true_sqrt_minus31]
    have he: (algebraMap ℚ K31) ((-31:ℚ)*(Y/961)^2) =
        (algebraMap ℚ K31) ((-X/31)^3-6786025*(-X/31)) :=
      congrArg (algebraMap ℚ K31) hqr
    simpa [map_sub,map_mul,map_pow,mul_assoc,mul_left_comm,mul_comm] using he
  have hA : (CrossCloseOdd.curve (6786025:K31)).toAffine.Nonsingular x y := by
    haveI : (CrossCloseOdd.curve (6786025:K31)).IsElliptic :=
      CrossCloseOdd.curve_elliptic _ (by norm_num)
    apply Affine.equation_iff_nonsingular.mp
    apply (CrossCloseOdd.equation_f (6786025:K31) x y).mpr
    simpa [CrossCloseOdd.f] using heq
  have hh : (E2605.baseChange K31).Nonsingular x y := by
    simpa only [BSDSeedSaturation.E31_rational_base_eq] using hA
  have hx : conj31 x=x := by
    apply QuadraticAlgebra.ext
    · simp [conj31_apply,x,QuadraticAlgebra.re_star]
    · simp [conj31_apply,x,QuadraticAlgebra.im_star]
  have hy : conj31 y= -y := by
    apply QuadraticAlgebra.ext
    · simp [conj31_apply,y,sqrtNeg31,QuadraticAlgebra.re_star,
         QuadraticAlgebra.re_mul,QuadraticAlgebra.re_neg]
    · simp [conj31_apply,y,sqrtNeg31,QuadraticAlgebra.im_star,
         QuadraticAlgebra.im_mul,QuadraticAlgebra.im_neg]
  refine ⟨x,y,hh,rfl,rfl,?_⟩
  simp only [conjPoint31,Point.map_some,Point.neg_some,Point.some.injEq]
  refine ⟨hx,?_⟩
  simpa [Affine.negY,E2605,FearlessSquarefreeAnalytic.W,
         FearlessSquarefreeCoeff.EnQ,WeierstrassCurve.baseChange] using hy

#print axioms true_E80755_rational_solution_gives_K31_anti_point
end
end BSDQuadraticFixed
