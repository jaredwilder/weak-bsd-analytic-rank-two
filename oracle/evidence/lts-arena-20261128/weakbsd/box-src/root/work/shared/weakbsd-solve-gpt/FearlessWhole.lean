import FormalConjectures.Millennium.BSD
import Mathlib
/-! Full-target attempt, not a certificate unless the checker and axiom audit pass. -/
namespace FearlessBSD
theorem whole_attempt : type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  intro E hE
  change ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L ∧
    meromorphicOrderAt L 1 = Module.finrank ℤ E.Point
  -- Search for the canonical entire continuation with two independent rank bounds.
  have hc : ∃ L : ℂ → ℂ, HasseWeil.HasAnalyticContinuation E L ∧
      (Module.finrank ℤ E.Point : ℕ∞) ≤ analyticOrderAt L 1 ∧
      analyticOrderAt L 1 ≤ (Module.finrank ℤ E.Point : ℕ∞) := by
    exact?
  obtain ⟨L, hL, hlo, hhi⟩ := hc
  refine ⟨L, hL.hasMeromorphicContinuation, ?_⟩
  rw [(hL.1 1).meromorphicOrderAt_eq, le_antisymm hhi hlo]
  rfl
#print axioms whole_attempt
end FearlessBSD
