import RationalExpSharpCore
import Mathlib
/-!
SOLVE campaign: first actual E2605 original 617-panel witness node
at t=1. The source's exact 10^35 fixed-point exp q_lower/q_upper
now become a true theorem about the real elliptic Fourier base,
through one-sided alternating Taylor polynomials and pure ℚ arithmetic.
-/
namespace GPT6WitnessBridge
open GPT6Strike
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

theorem E2605_first_exp_base_rational :
    ValidExpSharpQNode (1:ℚ)
      (99957371048720478553493042014910196/10^35:ℚ)
      (99957371058716215658864876725519763/10^35:ℚ) 0 := by
  norm_num [ValidExpSharpQNode, cLowerQ, cUpperQ,
    expTaylor34Q, expTaylor33Q, Finset.sum_range_succ]

theorem E2605_first_exp_actual :
    (99957371048720478553493042014910196/10^35:ℝ) ≤
      FearlessSeriesBracket.q FearlessExplicit2605.C 1 ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C 1 ≤
      (99957371058716215658864876725519763/10^35:ℝ) := by
  have hh := validExpSharpQNode_sound (1:ℚ)
    (99957371048720478553493042014910196/10^35:ℚ)
    (99957371058716215658864876725519763/10^35:ℚ)
    0 E2605_first_exp_base_rational
  simpa only [pow_zero,pow_one,Rat.cast_div,Rat.cast_natCast,Rat.cast_pow,Rat.cast_ofNat,Rat.cast_one] using hh

#print axioms E2605_first_exp_base_rational
#print axioms E2605_first_exp_actual
end GPT6WitnessBridge
