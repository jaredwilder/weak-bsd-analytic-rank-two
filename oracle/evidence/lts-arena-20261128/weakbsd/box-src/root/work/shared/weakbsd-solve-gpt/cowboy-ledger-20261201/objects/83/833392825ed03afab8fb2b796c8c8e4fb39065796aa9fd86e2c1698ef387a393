import EllipticLogDerivative
import FormalConjectures.Millennium.BSD
import Mathlib
/-!
SOLVE campaign III: exact identification of the missing part of the full
weak BSD theorem once a genuine entire Hasse-Weil continuation has
been supplied for every E/Q. Unlike a one-way conditional,
this is an IFF with the *full frozen target*.
This does not prove existence of a continuation or the rank law.
-/
namespace GPT6Campaign3
open Complex

def EntireContinuationOverQ : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ∃ (L : ℂ → ℂ), HasseWeil.HasAnalyticContinuation E L

def UniversalCentralRankLaw : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (L : ℂ → ℂ),
    HasseWeil.HasAnalyticContinuation E L →
    analyticOrderAt L 1 = Module.finrank ℤ E.Point

theorem frozen_weakBSD_iff_universal_central_rank_given_continuation
    (hMod : EntireContinuationOverQ) :
    (type_of% @WeierstrassCurve.Affine.Rat.weakBSD) ↔
      UniversalCentralRankLaw := by
  constructor
  · intro hBSD E hE L hL
    obtain ⟨L',hL',hr⟩ := hBSD E
    have hc : meromorphicOrderAt L 1 =
        Module.finrank ℤ E.Point := by
      rwa [meromorphicOrderAt_congr
        (hL.hasMeromorphicContinuation.unique hL' 1)]
    rw [(hL.1 1).meromorphicOrderAt_eq] at hc
    change (analyticOrderAt L 1).map (Nat.cast : ℕ → ℤ) =
      ((Module.finrank ℤ E.Point : ℤ) : WithTop ℤ) at hc
    rw [← ENat.map_natCast (Nat.cast : ℕ → ℤ)
      (Module.finrank ℤ E.Point), ENat.map_natCast_inj] at hc
    exact hc
  · intro hRank E hE
    obtain ⟨L,hL⟩ := hMod E
    refine ⟨L,hL.hasMeromorphicContinuation,?_⟩
    rw [(hL.1 1).meromorphicOrderAt_eq, hRank E L hL]
    rfl

#print axioms frozen_weakBSD_iff_universal_central_rank_given_continuation
end GPT6Campaign3
