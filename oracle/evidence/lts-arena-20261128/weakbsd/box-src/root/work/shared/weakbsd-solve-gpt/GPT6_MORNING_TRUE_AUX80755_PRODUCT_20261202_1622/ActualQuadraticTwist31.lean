import AuxProductOrder
import Twist80755Actual
import OddSquarefreeCoeff
import Mathlib
/-!
Full coefficient-level identity for actual ORIGINAL two elliptic curves,
E2605 and E80755, at ALL integer indices, including primes of bad
reduction, actual LFunction coefficients, not a surrogate character.

New hard bridge to the actual quadratic K=Q(sqrt(-31)) basechange: the
Dirichlet-character twist by 31 of real E2605 equals actual E80755,
since the source elliptic curve E1 has CM by Z[i]. This does NOT yet
assert the full Hasse-Weil L(E/K,s) Euler-product factorization; that
needs actual number-field local reduction coefficient theory.
-/
namespace GPT6ActualAuxProduct
open FearlessSquarefreeAnalytic
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

/-- Actual 2605 is squarefree; 31 is prime and coprime to2605. -/
private theorem squarefree_2605 : Squarefree 2605 := by
  decide +kernel

/-- For every positive integer n, original 80755 Hasse-Weil
coefficient equals genuine quadratic Dirichlet twist by 31 of
original 2605. No finite checking, follows from integral quadratic
Jacobi symbol multiplicativity and universal CM coefficients. -/
theorem actual_E80755_coeff_exact_CM31_quadratic_twist (n:ℕ) :
  ((W 80755).LFunction n:ℂ) =
    (jacobiSym (n:ℤ) 31:ℂ) * ((W 2605).LFunction n:ℂ) := by
  by_cases hn:n=0
  · subst n
    simp
  · have h80755 := GPT62AuxTwist.coeff_odd_squarefree 80755
      (by decide) GPT62AuxTwist.squarefree_80755 (by decide) n hn
    have h2605 := FearlessSquarefreeCoeff.En_family_coeff_sqfree 2605
      (by decide) squarefree_2605 (by decide) n hn
    change (W 80755).LFunction n = _ at h80755
    change (W 2605).LFunction n = _ at h2605
    rw [h80755,h2605]
    change (((jacobiSym (n:ℤ) 80755:ℤ) * E32Q.LFunction n:ℤ):ℂ) =
      (jacobiSym (n:ℤ) 31:ℂ) *
        (((jacobiSym (n:ℤ) 2605:ℤ) * E32Q.LFunction n:ℤ):ℂ)
    have hs : jacobiSym (n:ℤ) 80755 =
      jacobiSym (n:ℤ) 31 * jacobiSym (n:ℤ) 2605 := by
      rw [show (80755:ℕ)=31*2605 by decide, jacobiSym.mul_right]
    rw [hs]
    push_cast
    ring

#print axioms actual_E80755_coeff_exact_CM31_quadratic_twist
end GPT6ActualAuxProduct
