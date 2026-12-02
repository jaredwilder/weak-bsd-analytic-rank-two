import RationalExpSharpCore
import Mathlib
/-!
SOLVE campaign: the original 10^35 fixedpoint certificates for all
E2605 exponential q values can be checked as *finite rational powers*.
The kernel-sound theorem below combines one-sided analytic Taylor
bounds with a two-inequality exact rational arithmetic receipt,
giving a true enclosure for actual exp(-C*t).
-/
namespace GPT6WitnessBridge
open GPT6Strike
set_option maxRecDepth 20000
set_option maxHeartbeats 10000000

theorem validExpSharpQNode_interval_sound
    (t a b qlo qhi : ℚ) (k:ℕ)
    (hValid : ValidExpSharpQNode t a b k)
    (hRound : qlo ≤ a^(2^k) ∧ b^(2^k) ≤ qhi) :
    (qlo:ℝ) ≤ FearlessSeriesBracket.q FearlessExplicit2605.C (t:ℝ) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (t:ℝ) ≤ (qhi:ℝ) := by
  have hh := validExpSharpQNode_sound t a b k hValid
  have hL : (qlo:ℝ) ≤ (a:ℝ)^(2^k) := by
    have h := (Rat.cast_le (K := ℝ)).mpr hRound.1
    simpa only [Rat.cast_pow] using h
  have hU : (b:ℝ)^(2^k) ≤ (qhi:ℝ) := by
    have h := (Rat.cast_le (K := ℝ)).mpr hRound.2
    simpa only [Rat.cast_pow] using h
  exact ⟨hL.trans hh.1,hh.2.trans hU⟩

#print axioms validExpSharpQNode_interval_sound
end GPT6WitnessBridge
