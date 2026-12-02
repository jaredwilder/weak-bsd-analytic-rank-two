import ActualAntiRepresentative
import K31TwistModel
import Mathlib
/-! True E2605 anti-Galois points over K=Q(sqrt(-31)) produce
literal rational solutions of the original E80755 quadratic-twist
Weierstrass equation, not a surrogate model. Uses exact K31 coordinates.
No claim that the map is an additive isomorphism yet. -/
namespace BSDQuadraticFixed
open WeierstrassCurve WeierstrassCurve.Affine GPT6ActualAuxProduct
set_option maxHeartbeats 30000000
set_option maxRecDepth 20000
local instance : Fact (∀ r:ℚ,r^2 ≠ (-31:ℚ)+0*r) := ⟨fun r h => by nlinarith [sq_nonneg r]⟩
noncomputable section
local instance : DecidableEq K31 := Classical.decEq _

/-- Actual anti-invariant K31 affine point gives a rational E80755
point equation after the exact coordinate change X=-31*x.re,
Y=961*y.im. Uses the true -31 twist, not a hypothetical 'twist'. -/
theorem actual_E2605_K31_anti_point_twist_coordinates
    (P:B31 E2605) (hP:conjPoint31 E2605 P = -P) :
    P=0 ∨ ∃ X Y:ℚ, Y^2=X^3-80755^2*X ∧
      (∃ x y:K31,∃ h:(E2605.baseChange K31).Nonsingular x y,
        P=Point.some x y h ∧ X=-31*x.re ∧ Y=961*y.im) := by
  cases P with
  | zero => exact Or.inl rfl
  | some x y h =>
    right
    have he : (CrossCloseOdd.curve (6786025:K31)).toAffine.Nonsingular x y := by
      simpa only [BSDSeedSaturation.E31_rational_base_eq] using h
    have hcurve : y^2=x^3-(6786025:K31)*x := by
      have hh := (CrossCloseOdd.equation_f (6786025:K31) x y).mp he.1
      simpa [CrossCloseOdd.f] using hh
    have hxy:=hP
    simp only [conjPoint31,Point.map_some,Point.neg_some,Point.some.injEq] at hxy
    have hx : conj31 x=x := hxy.1
    have hy : conj31 y= -y := by
      simpa [Affine.negY, E2605,FearlessSquarefreeAnalytic.W,
         FearlessSquarefreeCoeff.EnQ,WeierstrassCurve.baseChange] using hxy.2
    have hxre : (algebraMap ℚ K31) x.re=x := fixed_coordinate31 x hx
    have hyre : y.re=0 := by
      have heq:=congrArg QuadraticAlgebra.re hy
      rw [conj31_apply,QuadraticAlgebra.re_star,QuadraticAlgebra.re_neg] at heq
      norm_num at heq
      linarith
    have hyim : y=(algebraMap ℚ K31 y.im)*sqrtNeg31 := by
      apply QuadraticAlgebra.ext
      · simp [sqrtNeg31,QuadraticAlgebra.re_mul,hyre]
      · simp [sqrtNeg31,QuadraticAlgebra.im_mul]
    have hqr : (-31:ℚ)*y.im^2=x.re^3-6786025*x.re := by
      have h := hcurve
      rw [←hxre,hyim,mul_pow,true_sqrt_minus31] at h
      have hz : (algebraMap ℚ K31) ((-31:ℚ)*y.im^2) =
          (algebraMap ℚ K31) (x.re^3-6786025*x.re) := by
        simpa [map_sub,map_mul,map_pow,pow_two, mul_assoc,mul_comm,mul_left_comm] using h
      exact (algebraMap ℚ K31).injective hz
    refine ⟨-31*x.re,961*y.im,?_,x,y,h,rfl,rfl,rfl⟩
    linear_combination (-29791)*hqr

#print axioms actual_E2605_K31_anti_point_twist_coordinates
end
end BSDQuadraticFixed
