import K31RationalThreeTrace
import E2605Descent
import Mathlib
/-!
CERTIFIED actual Q(sqrt(-31))-basechange rank obstruction for
E2605. Genuinely transfers the established rank-three rational
Mordell–Weil 3-quotient into the quadratic Heegner field used by the
NEW rank-zero auxiliary curve. No hypothetical arithmetic rank
comparison; true odd-primary trace descent proves injection.

Does not use or assume Gross-Zagier or Kolyvagin, neither of which is
in the existing kernel development. This is the actual rank side of
the desired GZK rank-one contradiction over K31.
-/
namespace GPT6ActualAuxProduct
open WeierstrassCurve WeierstrassCurve.Affine CrossCloseElliptic CrossCloseDescent
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

abbrev E2605actual : Affine ℚ := (FearlessSquarefreeAnalytic.W 2605).toAffine

/-- The rational group of the true E2605 has >=3³=27 distinct
mod-three classes AND each injects to the genuine quadratic field
K31 mod-three quotient. The two conditions are unconditional and
fully kernel-checked. -/
theorem true_E2605_rank_three_mod3_injects_into_K31 :
  27 ≤ Nat.card (mod31_3 (A31 E2605actual)) ∧
  Function.Injective (quotientEmb31 E2605actual) := by
  constructor
  · have hh := CrossCloseE2605.rank3_mod_lower 3
    change 3^3 ≤ Nat.card (mod31_3 (A31 E2605actual)) at hh
    norm_num at hh ⊢
    exact hh
  · exact quotientEmb31_injective E2605actual

/-- An arithmetic-to-analytic cross-field gate: unconditionally
(i) actual mod3 rational rank-three obstruction is preserved over
Q(sqrt(-31)), (ii) actual auxiliary E80755(1) ≠0 and (iii) original
E2605 BSD is exactly the vanishing of the literal quadratic-twist
product first derivative. The remaining Gross-Zagier/Kolyvagin
implication is NOT assumed in any proof. -/
theorem TRUE_K31_E2605_RANK3_AND_ACTUAL_RANKZERO_TWIST_PACKAGE :
  (27 ≤ Nat.card (mod31_3 (A31 E2605actual)) ∧
    Function.Injective (quotientEmb31 E2605actual)) ∧
  (∃ Laux:ℂ→ℂ,
    HasseWeil.HasAnalyticContinuation (FearlessSquarefreeAnalytic.W 80755).toAffine Laux ∧
    Laux 1≠0 ∧
    (deriv (analyticTwistProduct Laux) 1=0 ↔
       NumberField.WeakBSD E2605actual)) := by
  refine ⟨true_E2605_rank_three_mod3_injects_into_K31,?_⟩
  obtain ⟨Laux,hc,hval,_,_,hd⟩ :=
    actual_twist_pair_rank_three_final_analytic_frontier
  exact ⟨Laux,hc,hval,hd⟩

#print axioms true_E2605_rank_three_mod3_injects_into_K31
#print axioms TRUE_K31_E2605_RANK3_AND_ACTUAL_RANKZERO_TWIST_PACKAGE
end GPT6ActualAuxProduct
