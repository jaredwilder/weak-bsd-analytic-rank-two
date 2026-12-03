import E34Lower
import E34ExactAlgebraicAnalyticCurveBridge
import FearlessMomentClose
open Complex E34Local2 FearlessSquarefreeCoeff
namespace E34RankComparison
theorem native_rank_le_analytic :
    (Module.finrank ℤ (EnQ 34).toAffine.Point : ℕ∞) ≤
      analyticOrderAt actualE34AnalyticL 1 := by
  rw [E34ComplexPeriod.true_original_E34_analytic_model_algebraic_rank_two]
  exact E34Lower.analytic_rank_ge_two
theorem exact_remaining_gate (h : iteratedDeriv 2 actualE34AnalyticL 1 ≠ 0) :
    WeierstrassCurve.Affine.NumberField.WeakBSD (EnQ 34).toAffine := by
  have ha := true_E34_actual_HasseWeil_has_analytic_continuation.1 1
  have hhi := FearlessMomentClose.upper_from_moment actualE34AnalyticL 2 2 ha le_rfl h
  have ho : analyticOrderAt actualE34AnalyticL 1 = 2 := le_antisymm hhi E34Lower.analytic_rank_ge_two
  refine ⟨actualE34AnalyticL,true_E34_actual_HasseWeil_has_analytic_continuation.hasMeromorphicContinuation,?_⟩
  rw [ha.meromorphicOrderAt_eq,ho,E34ComplexPeriod.true_original_E34_analytic_model_algebraic_rank_two]
  rfl
#print axioms native_rank_le_analytic
#print axioms exact_remaining_gate
end E34RankComparison
