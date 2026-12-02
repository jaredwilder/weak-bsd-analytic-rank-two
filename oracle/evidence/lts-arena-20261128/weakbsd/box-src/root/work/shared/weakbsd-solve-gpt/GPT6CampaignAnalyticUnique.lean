import FormalConjectures.Millennium.BSD
import Mathlib
/-!
SOLVE campaign: uniqueness of an *entire* Hasse-Weil continuation
as an actual function, not merely a punctured-neighborhood germ.
No use of admitted modularity or BSD.
-/
namespace GPT6Campaign
open Complex

theorem elliptic_analytic_continuation_unique
    {K : Type*} [Field K] [NumberField K]
    (E : WeierstrassCurve K) (L L' : ℂ → ℂ)
    (hL : HasseWeil.HasAnalyticContinuation E L)
    (hL' : HasseWeil.HasAnalyticContinuation E L') :
    L = L' := by
  have ha : AnalyticOnNhd ℂ L Set.univ := fun z _ => hL.1 z
  have ha' : AnalyticOnNhd ℂ L' Set.univ := fun z _ => hL'.1 z
  have he : L =ᶠ[nhds (2 : ℂ)] L' := by
    filter_upwards [(Complex.isOpen_re_gt (3/2)).mem_nhds
      (by norm_num : (3/2 : ℝ) < (2 : ℂ).re)] with s hs
    exact (hL.2 s hs).trans (hL'.2 s hs).symm
  exact ha.eq_of_eventuallyEq ha' he

theorem elliptic_analytic_continuation_iteratedDeriv_unique
    {K : Type*} [Field K] [NumberField K]
    (E : WeierstrassCurve K) (L L' : ℂ → ℂ)
    (hL : HasseWeil.HasAnalyticContinuation E L)
    (hL' : HasseWeil.HasAnalyticContinuation E L')
    (n : ℕ) :
    iteratedDeriv n L 1 = iteratedDeriv n L' 1 := by
  rw [elliptic_analytic_continuation_unique E L L' hL hL']

#print axioms elliptic_analytic_continuation_unique
#print axioms elliptic_analytic_continuation_iteratedDeriv_unique
end GPT6Campaign
