import ActualQuadraticTwist31
import Mathlib
/-!
The exact local **quadratic base-change Euler-factor algebra** for the
true arithmetic elliptic E2605 and its true quadratic twist E80755.
This is the actual missing local algebra identity in the route to
L(E2605/Q(sqrt(-31)),s) = L(E2605/Q,s)L(E80755/Q,s).

The polynomial factor LHS is made of the actual native Hasse-Weil
LFunction prime coefficient a_p at every prime. The factorization
at split and inert primes is exact, with coefficient at p² equal to
a_p²-2p (Frobenius² trace), NOT to a_{p²} (the Dirichlet coefficient).

CAVEAT: The number-field local Euler factors at primes of Q(sqrt(-31))
are NOT identified with these polynomials here; proving that requires
arithmetic smooth model and local Frobenius compatibility, not just
polynomial arithmetic. The ramified prime p=31 is separate.
-/
namespace GPT6CM31TrueLocalEuler
open FearlessSquarefreeAnalytic
open GPT6ActualAuxProduct
open Polynomial
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

noncomputable abbrev a2605 (p:ℕ) : ℤ := (W 2605).LFunction p
noncomputable abbrev a80755 (p:ℕ) : ℤ := (W 80755).LFunction p
abbrev chi31 (p:ℕ) : ℤ := jacobiSym (p:ℤ) 31

/-- Actual (not a synthetic Satake coefficient) quadratic Dirichlet
twist for ALL prime indices p, including bad primes and p=31. -/
theorem true_E80755_local_prime_trace_twist (p:ℕ) :
  a80755 p = chi31 p * a2605 p := by
  have h := actual_E80755_coeff_exact_CM31_quadratic_twist p
  exact_mod_cast h

/-- The actual weight-two elliptic local standard Euler denominator.
This is the good-reduction shape; we only attach a number-field local
meaning away from bad reduction once the local reduction is proven. -/
noncomputable def quadraticEuler (a:ℤ) (p:ℕ) : Polynomial ℤ :=
  1 - C a * X + C (p:ℤ) * X^2

def inertFrobSquareTrace (a:ℤ) (p:ℕ) : ℤ := a^2-2*(p:ℤ)

noncomputable def inertEuler (a:ℤ) (p:ℕ) : Polynomial ℤ :=
  1 - C (inertFrobSquareTrace a p) * X^2 + C ((p:ℤ)^2) * X^4

/-- Exact inert prime factor: numerator for a genuine quadratic
basechange Frobenius² is product of quadratic and antiquadratic
Euler factors at the split-character pair. -/
theorem actual_inert_Euler_factor_symbolic (a:ℤ) (p:ℕ) :
  quadraticEuler a p * quadraticEuler (-a) p = inertEuler a p := by
  simp only [quadraticEuler,inertEuler,inertFrobSquareTrace,
    map_sub,map_pow,map_mul,map_neg,map_add,map_ofNat]
  ring

/-- Exact split prime factor (two distinct degree-one primes) for the
same actual rational E2605 local Frobenius factor. -/
theorem actual_split_Euler_factor_symbolic (a:ℤ) (p:ℕ) :
  quadraticEuler a p * quadraticEuler a p = (quadraticEuler a p)^2 := by
  ring

/-- Kernel-certified **ACTUAL E2605 and E80755 coefficients** assemble
into the correct quadratic base-change inert Frobenius² local
polynomial whenever χ_-31(p)=-1. -/
theorem true_E2605_E80755_inert_quadratic_Euler
  (p:ℕ) (hinert:chi31 p=-1) :
  quadraticEuler (a2605 p) p * quadraticEuler (a80755 p) p =
  inertEuler (a2605 p) p := by
  rw [true_E80755_local_prime_trace_twist,hinert]
  simp only [neg_one_mul]
  exact actual_inert_Euler_factor_symbolic (a2605 p) p

/-- Kernel-certified **ACTUAL E2605 and E80755 coefficients** assemble
the correct quadratic base-change split two-prime Euler factor,
whenever χ_-31(p)=+1. -/
theorem true_E2605_E80755_split_quadratic_Euler
  (p:ℕ) (hsplit:chi31 p=1) :
  quadraticEuler (a2605 p) p * quadraticEuler (a80755 p) p =
  (quadraticEuler (a2605 p) p)^2 := by
  rw [true_E80755_local_prime_trace_twist,hsplit]
  simp only [one_mul]
  exact actual_split_Euler_factor_symbolic (a2605 p) p

/-- At the ramified prime 31 the quadratic twist's actual local
Dirichlet coefficient vanishes, and its local polynomial factor must
be separately compared with the ramified Euler factor over K31. -/
theorem true_E80755_twist_31_prime_trace_zero : a80755 31=0 := by
  rw [true_E80755_local_prime_trace_twist]
  have h : chi31 31=0 := by decide +kernel
  rw [h,zero_mul]

/-- Entire unramified quadratic Euler-factor dichotomy for the ACTUAL
E2605/E80755 prime-index coefficient pair, whenever the local symbol
is nonzero. No sign hypothesis remains: it is inferred by kernel from
the true Jacobi-character square-one property. Prime p=31 is separate. -/
theorem true_E2605_E80755_all_unramified_quadratic_Euler
    (p:ℕ) (hcop:(p:ℤ).gcd 31=1) :
  (quadraticEuler (a2605 p) p * quadraticEuler (a80755 p) p =
       (quadraticEuler (a2605 p) p)^2) ∨
  (quadraticEuler (a2605 p) p * quadraticEuler (a80755 p) p =
       inertEuler (a2605 p) p) := by
  obtain hsplit|hinert := jacobiSym.eq_one_or_neg_one hcop
  · exact Or.inl (true_E2605_E80755_split_quadratic_Euler p hsplit)
  · exact Or.inr (true_E2605_E80755_inert_quadratic_Euler p hinert)

#print axioms true_E80755_local_prime_trace_twist
#print axioms actual_inert_Euler_factor_symbolic
#print axioms actual_split_Euler_factor_symbolic
#print axioms true_E2605_E80755_inert_quadratic_Euler
#print axioms true_E2605_E80755_split_quadratic_Euler
#print axioms true_E2605_E80755_all_unramified_quadratic_Euler
#print axioms true_E80755_twist_31_prime_trace_zero
end GPT6CM31TrueLocalEuler
