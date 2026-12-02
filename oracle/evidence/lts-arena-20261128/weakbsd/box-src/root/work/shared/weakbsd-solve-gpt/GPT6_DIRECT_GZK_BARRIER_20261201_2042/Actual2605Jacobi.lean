import Actual2605Primitive
import FearlessSemiprimeNorm
import Mathlib
/-!
EXACT arithmetic character bridge: the true primitive quadratic
χ2605 equals Jacobi symbol (a|2605), on ALL integers including ones
sharing a factor with 5 or 521, where both sides are zero. This removes
the last artificial coefficient-character distinction in the CM
modular twisting construction.
-/
namespace GPT6HardGZK
open DirichletCharacter
set_option maxHeartbeats 100000000
set_option maxRecDepth 10000
private instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩
private instance : Fact (Nat.Prime 521) := ⟨by norm_num⟩

theorem quadratic_five_equals_jacobi (a:ℤ) :
  (quadraticChar (ZMod 5)) (a:ZMod 5) = jacobiSym a 5 := by
  change legendreSym 5 a = jacobiSym a 5
  exact jacobiSym.legendreSym.to_jacobiSym 5 a

theorem quadratic_521_equals_jacobi (a:ℤ) :
  (quadraticChar (ZMod 521)) (a:ZMod 521) = jacobiSym a 521 := by
  change legendreSym 521 a = jacobiSym a 521
  exact jacobiSym.legendreSym.to_jacobiSym 521 a

/-- Actual χ2605 is the *precise* quadratic Jacobi character of
fundamental odd squarefree modulus 2605 on EVERY integer a, not just
values coprime to 2605; no missing bad-prime coefficients. -/
theorem chi2605_eq_jacobi_all_integers (a:ℤ) :
    χ2605 (a:ZMod 2605) = (jacobiSym a 2605:ℂ) := by
  by_cases hu : IsUnit (a:ZMod 2605)
  · have hc : IsCoprime a (2605:ℤ) :=
      ((ZMod.coe_int_isUnit_iff_isCoprime a 2605).mp hu).symm
    rw [χ2605_integer_eq a hc]
    change ((quadraticChar (ZMod 5)) (a:ZMod 5):ℂ) *
      ((quadraticChar (ZMod 521)) (a:ZMod 521):ℂ) = (jacobiSym a 2605:ℂ)
    have he : jacobiSym a 2605 = jacobiSym a 5 * jacobiSym a 521 := by
      simpa only [show (5*521:ℕ)=2605 by norm_num] using
        (jacobiSym.mul_right a 5 521)
    rw [he,quadratic_five_equals_jacobi,quadratic_521_equals_jacobi]
    push_cast
    rfl
  · have hz : χ2605 (a:ZMod 2605)=0 := MulChar.map_nonunit χ2605 hu
    have hc : a.gcd (2605:ℤ) ≠ 1 := by
      intro hg
      apply hu
      exact (ZMod.coe_int_isUnit_iff_isCoprime a 2605).mpr
        ((Int.isCoprime_iff_gcd_eq_one).mpr hg).symm
    have hj : jacobiSym a 2605 = 0 :=
      (jacobiSym.eq_zero_iff_not_coprime).mpr hc
    simp only [hz,hj,Int.cast_zero]

#print axioms quadratic_five_equals_jacobi
#print axioms quadratic_521_equals_jacobi
#print axioms chi2605_eq_jacobi_all_integers
end GPT6HardGZK
