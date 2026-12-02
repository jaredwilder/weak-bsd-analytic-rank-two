import HeatScale
import FearlessSquarefreeMoments
import Mathlib
/-!
SOLVE campaign: the central analytic order of the actual elliptic
Mellin heat transform is INDEPENDENT OF ITS POSITIVE SCALE.
This removes the most serious normalization ambiguity between the
self-dual interval certificate at c0 and the canonical Mellin
continuation at c=2*pi. The result is equality of EXACT analytic orders
and carries no BSD/GZK assumption.
-/
namespace GPT6Close
open Complex

theorem elliptic_heat_mellin_order_scale
    (W : WeierstrassCurve ℚ) (c₁ c₂ : ℝ)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hEntire₂ : Differentiable ℂ
      (mellin (FearlessUniversalMellin.heat W c₂))) :
    analyticOrderAt
      (mellin (FearlessUniversalMellin.heat W c₁)) 1 =
    analyticOrderAt
      (mellin (FearlessUniversalMellin.heat W c₂)) 1 := by
  let a : ℝ := c₁/c₂
  have ha : 0 < a := div_pos hc₁ hc₂
  let g : ℂ → ℂ := fun z => (a:ℂ)^(-z)
  have han : AnalyticAt ℂ g 1 := by
    exact (differentiable_id.neg.const_cpow
      (Or.inl (Complex.ofReal_ne_zero.mpr ha.ne'))).analyticAt 1
  have han0 : g 1 ≠ 0 := by
    change (a:ℂ)^(-(1:ℂ)) ≠ 0
    rw [Complex.cpow_def_of_ne_zero
      (Complex.ofReal_ne_zero.mpr ha.ne')]
    exact Complex.exp_ne_zero _
  have hid : mellin (FearlessUniversalMellin.heat W c₁) =
      g * mellin (FearlessUniversalMellin.heat W c₂) := by
    funext s
    exact (elliptic_heat_mellin_scale W c₁ c₂ hc₁ hc₂ s)
  rw [hid, analyticOrderAt_mul han (hEntire₂.analyticAt 1),
    han.analyticOrderAt_eq_zero.mpr han0]
  simp

#print axioms elliptic_heat_mellin_order_scale
end GPT6Close
