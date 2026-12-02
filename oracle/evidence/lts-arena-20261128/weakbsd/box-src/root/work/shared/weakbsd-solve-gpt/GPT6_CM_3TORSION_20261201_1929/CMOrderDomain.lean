import PrimeCRT2
import Mathlib
/-!
PROOF STRIKE: the ACTUAL quadratic algebra Z[ω]/(ω²−ω+8),
discriminant -31, is an integral domain. The standard library did NOT
infer this instance automatically; our proof is intrinsic via the
positive CM algebraic norm a²+ab+8b² and its multiplicativity.
This enables rigorous cancellation of principal ideals and exact
finiteness/ideal class arithmetic, without embedding a proxy algebra.
-/
namespace GPT6CMClass31
open GPT6GZKFullStrike
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

theorem cmNorm_eq_zero_iff_zero (z:CMOrder31) :
  cmNorm z=0 ↔ z=0 := by
  constructor
  · intro hn
    have hs := cmNorm_square z
    rw [hn] at hs
    have hsq : z.im^2=0 := by
      nlinarith [sq_nonneg (2*z.re+z.im)]
    have him : z.im=0 := by nlinarith
    have hre : z.re=0 := by
      rw [him] at hs
      nlinarith
    apply QuadraticAlgebra.ext
    · simpa only [QuadraticAlgebra.re_zero] using hre
    · simpa only [QuadraticAlgebra.im_zero] using him
  · rintro rfl
    norm_num [cmNorm]

instance : NoZeroDivisors CMOrder31 where
  eq_zero_or_eq_zero_of_mul_eq_zero := by
    intro x y hxy
    have hn : cmNorm x * cmNorm y = 0 := by
      rw [←cmNorm_mul,hxy]
      norm_num [cmNorm]
    rcases mul_eq_zero.mp hn with hx | hy
    · exact Or.inl ((cmNorm_eq_zero_iff_zero x).mp hx)
    · exact Or.inr ((cmNorm_eq_zero_iff_zero y).mp hy)

instance : IsDomain CMOrder31 := NoZeroDivisors.to_isDomain _

/-- Algebraic CM norm has no nontrivial zero divisors, hence the actual
-31 integer quadratic order supports principal-ideal cancellation. -/
theorem cm_mul_nonzero (x y:CMOrder31) (hx:x≠0) (hy:y≠0) :
   x*y≠0 := mul_ne_zero hx hy

#print axioms cmNorm_eq_zero_iff_zero
#print axioms cm_mul_nonzero
end GPT6CMClass31
