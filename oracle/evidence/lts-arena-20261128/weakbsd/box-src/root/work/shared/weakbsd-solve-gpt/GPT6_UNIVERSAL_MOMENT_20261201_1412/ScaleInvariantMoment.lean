import FrickeMomentTarget
import HeatOrderScale
import Mathlib
/-!
Any-real-positive-scale rigidity of the exact elliptic Mellin heat-moment
tower, for ALL rational Weierstrass curves and arbitrary Mordell-Weil rank.
This bridges numerical witnesses at the self-dual Fricke scale to the
canonical Euler-series scale without an unproved normalization assumption.
Rapidity is explicitly required at both scales; it follows from a known
heat-pair or full modularity witness when available.
-/
namespace GPT6UniversalHeatMoment
open Complex MeasureTheory Set
set_option maxHeartbeats 10000000

/-- The actual Mordell-Weil-rank logarithmic moment tower at ANY scale c
is exactly equivalent to the analytic order of the true heat Mellin
transform, assuming its rapid decay. -/
theorem momentOrderAt_iff_mellin_order
    (E : WeierstrassCurve ℚ) (c : ℝ)
    (hr : FearlessJet.Rapid (FearlessUniversalMellin.heat E c)) :
    MomentOrderAt E c ↔
      analyticOrderAt (mellin (FearlessUniversalMellin.heat E c)) 1 =
        Module.finrank ℤ E.toAffine.Point := by
  let r : ℕ := Module.finrank ℤ E.toAffine.Point
  have hd : Differentiable ℂ (mellin (FearlessUniversalMellin.heat E c)) :=
    FearlessJet.mellin_entire _ hr
  have hOrder := analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (hd.analyticAt 1) (n:=r)
  rw [hOrder]
  change ((∀ j < r, MomentAt E c j = 0) ∧ MomentAt E c r ≠ 0) ↔
    ((∀ j < r, iteratedDeriv j (mellin (FearlessUniversalMellin.heat E c)) 1=0) ∧
      iteratedDeriv r (mellin (FearlessUniversalMellin.heat E c)) 1 ≠0)
  constructor
  · rintro ⟨hbelow,hfirst⟩
    constructor
    · intro j hj
      rw [FearlessJet.central_jet _ hr j]
      exact hbelow j hj
    · rw [FearlessJet.central_jet _ hr r]
      exact hfirst
  · rintro ⟨hbelow,hfirst⟩
    constructor
    · intro j hj
      change (∫ t in Ioi (0:ℝ), Real.log t^j •
         FearlessUniversalMellin.heat E c t) = 0
      rw [←FearlessJet.central_jet _ hr j]
      exact hbelow j hj
    · change (∫ t in Ioi (0:ℝ), Real.log t^r •
         FearlessUniversalMellin.heat E c t) ≠ 0
      rw [←FearlessJet.central_jet _ hr r]
      exact hfirst

/-- Exact general E/Q rank moment order is INDEPENDENT of the positive
Mellin heat scale, when both actual heat kernels have analytic moments.
This is not a BSD proof: the rank moment order is the assertion preserved. -/
theorem actual_BSD_moment_order_scale_invariant
    (E : WeierstrassCurve ℚ) (c₁ c₂ : ℝ)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hRapid₁ : FearlessJet.Rapid (FearlessUniversalMellin.heat E c₁))
    (hRapid₂ : FearlessJet.Rapid (FearlessUniversalMellin.heat E c₂)) :
    MomentOrderAt E c₁ ↔ MomentOrderAt E c₂ := by
  have heq : analyticOrderAt (mellin (FearlessUniversalMellin.heat E c₁)) 1 =
      analyticOrderAt (mellin (FearlessUniversalMellin.heat E c₂)) 1 :=
    GPT6Close.elliptic_heat_mellin_order_scale E c₁ c₂ hc₁ hc₂
      (FearlessJet.mellin_entire _ hRapid₂)
  rw [momentOrderAt_iff_mellin_order E c₁ hRapid₁,
      momentOrderAt_iff_mellin_order E c₂ hRapid₂,heq]

#print axioms momentOrderAt_iff_mellin_order
#print axioms actual_BSD_moment_order_scale_invariant
end GPT6UniversalHeatMoment
