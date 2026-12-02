import GPTConsolidatedAnalytic
import GPTAbsoluteConvergenceAudit

/-! Audited existing arithmetic and analytic groundwork, with exact remaining obligations. -/
namespace GPTConsolidatedFinal
open GPTConsolidatedAnalytic

theorem absolute_convergence_all : AbsoluteConvergence := GPTAbsoluteConvergence

theorem continuation_from_matching_forms (h : ModularityBridge) :
    ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
      ∃ L : ℂ → ℂ, HasseWeil.HasAnalyticContinuation E L :=
  continuation_of_modularity absolute_convergence_all h

theorem whole_from_modularity_rank (h : ModularityBridge) (hr : CentralRankLaw) :
    type_of% @WeierstrassCurve.Affine.Rat.weakBSD :=
  whole_from_modularity_and_rank absolute_convergence_all h hr

#print axioms absolute_convergence_all
#print axioms continuation_from_matching_forms
#print axioms whole_from_modularity_rank
end GPTConsolidatedFinal
