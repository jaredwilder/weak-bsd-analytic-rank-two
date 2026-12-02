import GPT6Step02FullAnalyticBridge
import Mathlib
/-!
SOLVE campaign: for every rational elliptic E, the normalized Euler
coefficient and independent absolute convergence force any meromorphic
continuation to have a NONTRIVIAL GERM at EVERY complex point.
No modularity theorem or BSD axiom is invoked.
-/
namespace GPT6Campaign
open Complex

theorem elliptic_meromorphic_continuation_nontrivial_all_points
    (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (L : ℂ → ℂ) (hL : HasseWeil.HasMeromorphicContinuation E L) :
    ∀ z : ℂ, meromorphicOrderAt L z ≠ ⊤ := by
  apply (hL.1.exists_meromorphicOrderAt_ne_top_iff_forall).mp
  exact ⟨1, GPT6WeakBSD.rat_meromorphic_continuation_finite_central_order E L hL⟩

theorem elliptic_meromorphic_order_independent_of_choice
    (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (L L' : ℂ → ℂ)
    (hL : HasseWeil.HasMeromorphicContinuation E L)
    (hL' : HasseWeil.HasMeromorphicContinuation E L')
    (z : ℂ) :
    meromorphicOrderAt L z = meromorphicOrderAt L' z := by
  exact meromorphicOrderAt_congr (hL.unique hL' z)

#print axioms elliptic_meromorphic_continuation_nontrivial_all_points
#print axioms elliptic_meromorphic_order_independent_of_choice
end GPT6Campaign
