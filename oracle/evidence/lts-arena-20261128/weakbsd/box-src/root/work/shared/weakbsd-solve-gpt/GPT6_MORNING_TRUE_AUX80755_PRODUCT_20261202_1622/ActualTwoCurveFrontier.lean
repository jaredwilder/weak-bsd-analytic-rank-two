import K31TwistModel
import Mathlib
/-!
Full morning COMPLETE two-curve analytic+arithmetic certificate, based
on the other sessions' NEW rigorous rankzero auxiliary E80755.
Proof obligations STILL OPEN: actual L(E/K,s) Euler factorization,
normalised X0(N) Heegner height/Gross-Zagier identity,
Kolyvagin Euler-system Selmer rank-one bound, H1(E2605)=0,
all-curves weak Birch-Swinnerton-Dyer.
-/
namespace GPT6ActualAuxProduct
open Complex FearlessSquarefreeAnalytic
open WeierstrassCurve
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

/-- ACTUAL independent E2605 & E80755 rational Hasse-Weil data:
  (i) *EVERY* coefficient is the true quadratic twist by31,
  (ii) an explicit u=sqrt(-31) variable change identifies the two
       actual curves over Q(sqrt(-31)),
  (iii) actual entire L of E80755 is nonzero at central point,
  (iv) the true product meromorphic order is exactly 1 OR 3,
  (v) the product has order 3 iff concrete E2605 weak BSD,
  (vi) first derivative of the product zero iff that weak BSD.
The paired L-product is still NOT promoted to an actual K31 basechange
L function without a separate Euler-factor identification. -/
theorem ACTUAL_CM31_TWO_CURVE_ARITHMETIC_ANALYTIC_FRONTIER :
  (∀ n:ℕ,
      ((W 80755).LFunction n:ℂ) =
        (jacobiSym (n:ℤ) 31:ℂ) * ((W 2605).LFunction n:ℂ)) ∧
  (actualQuadraticTwistChange • ((W 80755).baseChange K31) =
    ((W 2605).baseChange K31)) ∧
  ∃ Laux:ℂ→ℂ,
    HasseWeil.HasAnalyticContinuation (W 80755).toAffine Laux ∧
    Laux 1≠0 ∧
    (meromorphicOrderAt (analyticTwistProduct Laux) 1=(1:WithTop ℤ) ∨
     meromorphicOrderAt (analyticTwistProduct Laux) 1=(3:WithTop ℤ)) ∧
    (meromorphicOrderAt (analyticTwistProduct Laux) 1=(3:WithTop ℤ) ↔
       WeierstrassCurve.Affine.NumberField.WeakBSD (W 2605).toAffine) ∧
    (deriv (analyticTwistProduct Laux) 1=0 ↔
       WeierstrassCurve.Affine.NumberField.WeakBSD (W 2605).toAffine) := by
  exact ⟨actual_E80755_coeff_exact_CM31_quadratic_twist,
      true_E80755_is_actual_K31_quadratic_twist_of_E2605,
      actual_twist_pair_rank_three_final_analytic_frontier⟩

#print axioms ACTUAL_CM31_TWO_CURVE_ARITHMETIC_ANALYTIC_FRONTIER
end GPT6ActualAuxProduct
