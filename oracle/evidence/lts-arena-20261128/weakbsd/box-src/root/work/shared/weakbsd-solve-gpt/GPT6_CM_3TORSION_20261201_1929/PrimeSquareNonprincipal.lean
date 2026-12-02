import CMOrderDomain
import PrimeNonprincipal
import Mathlib
/-!
PROOF STRIKE: the SQUARE of the actual nonprincipal prime above 2
in O_-31 is ALSO nonprincipal. This removes any implicit assumption
that the cube-principal relation is a degenerate lower-order relation.

Novel idea: avoid norm-4 classification entirely. If P²=(x),
P³=(ω), and ω ∈ (x) then ω=yx; cancel the NONZERO
principal ideal (x) from (x)P=(ω)=(x)(y). Thus P=(y), contradiction.
The essential principal-ideal cancellation is now justified by a
new exact integral-domain proof for the actual CM quadratic order.
-/
namespace GPT6CMClass31
open GPT6GZKFullStrike
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

/-- Actual prime-square ideal is not principal, by cancellation and
our independently kernel-proved norm nonprincipality of the prime. -/
theorem primeTwo_square_not_principal :
  ¬ ∃ x:CMOrder31, primeTwoIdeal^2 = Ideal.span {x} := by
  rintro ⟨x,hx⟩
  have h3 : Ideal.span {x} * primeTwoIdeal = Ideal.span {cmOmega} := by
    calc
      Ideal.span {x} * primeTwoIdeal = primeTwoIdeal^2 * primeTwoIdeal := by rw [hx]
      _ = primeTwoIdeal^3 := by ring
      _ = Ideal.span {cmOmega} := primeTwo_cube_is_principal
  have hw : cmOmega ∈ Ideal.span {x} := by
    have hh : cmOmega ∈ Ideal.span {x} * primeTwoIdeal := by
      rw [h3]
      exact Ideal.mem_span_singleton_self cmOmega
    exact Ideal.mul_le_left hh
  obtain ⟨y,hy⟩ := Ideal.mem_span_singleton'.1 hw
  have hx0 : x ≠ 0 := by
    intro hxzero
    rw [hxzero] at hy
    have hz : cmOmega = 0 := by simpa using hy.symm
    have hh := congrArg QuadraticAlgebra.im hz
    norm_num [cmOmega] at hh
  have hcancel : primeTwoIdeal * Ideal.span {x} =
      Ideal.span {y} * Ideal.span {x} := by
    calc
      primeTwoIdeal * Ideal.span {x} = Ideal.span {x} * primeTwoIdeal := mul_comm _ _
      _ = Ideal.span {cmOmega} := h3
      _ = Ideal.span {y} * Ideal.span {x} := by
        rw [Ideal.span_singleton_mul_span_singleton, hy]
  have hP : primeTwoIdeal = Ideal.span {y} :=
    (Ideal.span_singleton_mul_left_inj hx0).mp hcancel
  exact primeTwo_not_principal ⟨y,hP⟩

/-- An exact *minimal* principal exponent three relation for this
explicit invertible ideal, with no imported abstract class group. -/
theorem primeTwo_exact_order_three_principal_pattern :
    (¬ ∃ x:CMOrder31, primeTwoIdeal = Ideal.span {x}) ∧
    (¬ ∃ x:CMOrder31, primeTwoIdeal^2 = Ideal.span {x}) ∧
    primeTwoIdeal^3 = Ideal.span {cmOmega} := by
  exact ⟨primeTwo_not_principal,primeTwo_square_not_principal,
    primeTwo_cube_is_principal⟩

#print axioms primeTwo_square_not_principal
#print axioms primeTwo_exact_order_three_principal_pattern
end GPT6CMClass31
