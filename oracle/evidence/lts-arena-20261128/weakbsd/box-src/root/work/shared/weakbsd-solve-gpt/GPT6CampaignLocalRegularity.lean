import GPT6Step02FullAnalyticBridge
import Mathlib
/-!
SOLVE campaign: isolate the precise analyticity needed at the central point.
No analytic continuation existence hypothesis is proved or assumed as an axiom;
the statement is a genuine theorem conditional on its given L.
-/
namespace GPT6Campaign
open Complex

theorem elliptic_center_natural_order_of_local_analytic
    (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (L : ℂ → ℂ)
    (hL : HasseWeil.HasMeromorphicContinuation E L)
    (hAt : AnalyticAt ℂ L 1) :
    ∃ n : ℕ, meromorphicOrderAt L 1 = n := by
  have hn : meromorphicOrderAt L 1 ≠ ⊤ :=
    GPT6WeakBSD.rat_meromorphic_continuation_finite_central_order E L hL
  have hAn : analyticOrderAt L 1 ≠ ⊤ := by
    intro ht
    apply hn
    rw [hAt.meromorphicOrderAt_eq, ht]
    rfl
  cases horder : analyticOrderAt L 1 with
  | top => exact False.elim (hAn horder)
  | coe n =>
      refine ⟨n, ?_⟩
      rw [hAt.meromorphicOrderAt_eq, horder]
      rfl

theorem exact_R3_H1_from_central_regular_continuation
    (h : ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
      ∃ (L : ℂ → ℂ),
        HasseWeil.HasMeromorphicContinuation E L ∧ AnalyticAt ℂ L 1) :
    ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
      ∃ (L : ℂ → ℂ) (n : ℕ),
      HasseWeil.HasMeromorphicContinuation E L ∧
        meromorphicOrderAt L 1 = n := by
  intro E hE
  obtain ⟨L, hL, hAt⟩ := h E
  obtain ⟨n, hn⟩ :=
    elliptic_center_natural_order_of_local_analytic E L hL hAt
  exact ⟨L, n, hL, hn⟩

#print axioms elliptic_center_natural_order_of_local_analytic
#print axioms exact_R3_H1_from_central_regular_continuation
end GPT6Campaign
