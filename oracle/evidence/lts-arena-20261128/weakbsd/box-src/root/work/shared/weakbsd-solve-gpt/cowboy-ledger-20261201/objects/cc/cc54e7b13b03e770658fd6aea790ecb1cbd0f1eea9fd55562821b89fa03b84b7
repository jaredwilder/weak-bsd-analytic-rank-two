import EllipticLogDerivative
import EllipticTenth
import ExactRankBridge
/-!
SOLVE III FINAL WHOLE-TARGET SHOT. This is the frozen full target,
not any specialized curve. The novel uniform zero-free half-plane and
global holomorphic log are known; no rank comparison is assumed.
The missing hypotheses must be actually derived or the checker fails.
-/
namespace GPT6Campaign3
set_option maxHeartbeats 60000

theorem frozen_exact_target :
    type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  intro E hE
  have hFarRightNonzero : E.LSeries (4:ℂ) ≠ 0 :=
    elliptic_LSeries_nonzero_four E (4:ℂ) (by norm_num)
  have hFarRightLog := elliptic_logarithmic_derivative_right
    E (5:ℂ) (by norm_num)
  have hMod : ∃ (L : ℂ → ℂ),
      HasseWeil.HasAnalyticContinuation E L := by
    exact?
  obtain ⟨L,hL⟩ := hMod
  obtain ⟨r, hr⟩ :=
    GPT6WeakBSD.rat_finite_analytic_order_of_continuation E L hL
  have hRank : r = Module.finrank ℤ E.Point := by
    exact?
  exact ⟨L,hL.hasMeromorphicContinuation, by rw [hr,hRank]⟩

#print axioms frozen_exact_target
end GPT6Campaign3
