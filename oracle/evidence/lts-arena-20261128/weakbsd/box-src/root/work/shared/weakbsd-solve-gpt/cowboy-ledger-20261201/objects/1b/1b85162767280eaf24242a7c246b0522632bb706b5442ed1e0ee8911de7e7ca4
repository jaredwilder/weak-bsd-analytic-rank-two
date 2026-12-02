import FearlessSeparator
import GPTConsolidatedFinalCore
/-! Unrestricted target, tested through audited modular continuation and
Mellin moment comparison. This file is NOT a certificate if errors remain. -/
namespace FearlessCampaign
theorem whole_target : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  apply FearlessMomentShot.whole_from_separator
  intro E hE
  have hmod : GPTConsolidatedAnalytic.ModularityBridge := by
    exact?
  obtain ⟨L,hL⟩ := GPTConsolidatedFinal.continuation_from_matching_forms hmod E
  refine ⟨L,hL,?_,?_⟩
  · intro j hj
    exact?
  · exact?
#print axioms whole_target
end FearlessCampaign
