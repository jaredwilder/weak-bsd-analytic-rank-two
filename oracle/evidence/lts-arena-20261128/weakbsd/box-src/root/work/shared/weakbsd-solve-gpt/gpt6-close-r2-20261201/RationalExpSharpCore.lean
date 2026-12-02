import RationalExpCore
import ExpAlternatingSharp
import Mathlib
/-!
SOLVE campaign: 618 original positive/negative Fourier heat nodes
use the exact one-sided 34-term and 33-term alternating bounds without
sacrificing a fixedpoint unit to symmetric Taylor errors. This theorem
proves the REAL exp(-C*t) enclosure from a purely decidable ℚ
certificate, matching original FearlessGridWitness.py exactly.
-/
namespace GPT6WitnessBridge
open GPT6Strike Real Finset
set_option maxRecDepth 20000
set_option maxHeartbeats 10000000

def expTaylor33Q (x:ℚ):ℚ :=
  ∑ m ∈ Finset.range 33, x^m/(m.factorial:ℚ)

theorem expTaylor33Q_cast (x:ℚ):
    (expTaylor33Q x:ℝ) = expTaylor33 (x:ℝ) := by
  simp only [expTaylor33Q, expTaylor33]
  push_cast
  rfl

def ValidExpSharpQNode (t a b:ℚ) (k:ℕ) : Prop :=
  0 ≤ t ∧ 0 ≤ a ∧
  0 ≤ cUpperQ*t/(2:ℚ)^k ∧
  cUpperQ*t/(2:ℚ)^k ≤ 1 ∧
  0 ≤ cLowerQ*t/(2:ℚ)^k ∧
  cLowerQ*t/(2:ℚ)^k ≤ 1 ∧
  a ≤ expTaylor34Q (-(cUpperQ*t/(2:ℚ)^k)) ∧
  expTaylor33Q (-(cLowerQ*t/(2:ℚ)^k)) ≤ b

/-- 100% ONE-SIDED sound rational exponential kernel.
For any valid sharp rational tuple, the actual elliptic heat's
q(C,t)=exp(-C*t) lies between the stated rational powers. -/
theorem validExpSharpQNode_sound (t a b:ℚ) (k:ℕ)
    (h:ValidExpSharpQNode t a b k) :
    (a:ℝ)^(2^k) ≤
       FearlessSeriesBracket.q FearlessExplicit2605.C (t:ℝ) ∧
    FearlessSeriesBracket.q FearlessExplicit2605.C (t:ℝ) ≤
       (b:ℝ)^(2^k) := by
  rcases h with ⟨ht,ha,hxu0,hxu1,hxl0,hxl1,hlo,hhi⟩
  let xu : ℝ := ((cUpperQ*t/(2:ℚ)^k:ℚ):ℝ)
  let xl : ℝ := ((cLowerQ*t/(2:ℚ)^k:ℚ):ℝ)
  have hxu0r : 0 ≤ xu := by
    change (0:ℝ) ≤ ((cUpperQ*t/(2:ℚ)^k:ℚ):ℝ)
    simpa only [Rat.cast_zero] using (Rat.cast_le (K := ℝ)).mpr hxu0
  have hxu1r : xu ≤ 1 := by
    change ((cUpperQ*t/(2:ℚ)^k:ℚ):ℝ) ≤ 1
    simpa only [Rat.cast_one] using (Rat.cast_le (K := ℝ)).mpr hxu1
  have hxl0r : 0 ≤ xl := by
    change (0:ℝ) ≤ ((cLowerQ*t/(2:ℚ)^k:ℚ):ℝ)
    simpa only [Rat.cast_zero] using (Rat.cast_le (K := ℝ)).mpr hxl0
  have hxl1r : xl ≤ 1 := by
    change ((cLowerQ*t/(2:ℚ)^k:ℚ):ℝ) ≤ 1
    simpa only [Rat.cast_one] using (Rat.cast_le (K := ℝ)).mpr hxl1
  obtain ⟨hxuLow,_⟩ := exp_neg_alternating33_34_sharp xu hxu0r hxu1r
  obtain ⟨_,hxlHigh⟩ := exp_neg_alternating33_34_sharp xl hxl0r hxl1r
  have hloR : (a:ℝ) ≤ Real.exp (-xu) := by
    have harg : ((-(cUpperQ*t/(2:ℚ)^k):ℚ):ℝ) = -xu := by simp [xu]
    have hR : (a:ℝ) ≤ (expTaylor34Q (-(cUpperQ*t/(2:ℚ)^k)):ℝ) := by
      exact (Rat.cast_le (K := ℝ)).mpr hlo
    rw [expTaylor34Q_cast, harg] at hR
    exact hR.trans hxuLow
  have hhiR : Real.exp (-xl) ≤ (b:ℝ) := by
    have harg : ((-(cLowerQ*t/(2:ℚ)^k):ℚ):ℝ) = -xl := by simp [xl]
    have hR : (expTaylor33Q (-(cLowerQ*t/(2:ℚ)^k)):ℝ) ≤ (b:ℝ) := by
      exact (Rat.cast_le (K := ℝ)).mpr hhi
    rw [expTaylor33Q_cast, harg] at hR
    exact hxlHigh.trans hR
  have huArg : xu =
     (4263804/10000000000:ℝ) * (t:ℝ) / (2:ℝ)^k := by
    dsimp [xu,cUpperQ]
    push_cast
    ring
  have hlArg : xl =
     (4263803/10000000000:ℝ) * (t:ℝ) / (2:ℝ)^k := by
    dsimp [xl,cLowerQ]
    push_cast
    ring
  have hU := GPT6Strike.exp_neg_interval_from_squaring
     ((4263804/10000000000:ℝ)*(t:ℝ))
     (a:ℝ) (Real.exp (-xu)) k
     (by exact_mod_cast ha)
     (by simpa only [huArg] using hloR)
     (by simp only [huArg]; exact le_rfl)
  have hL := GPT6Strike.exp_neg_interval_from_squaring
     ((4263803/10000000000:ℝ)*(t:ℝ))
     (Real.exp (-xl)) (b:ℝ) k
     (Real.exp_pos _).le
     (by simp only [hlArg]; exact le_rfl)
     (by simpa only [hlArg] using hhiR)
  have hScale := GPT6Strike.E2605_real_q_between_rational_scales
    (t:ℝ) (by exact_mod_cast ht)
  exact ⟨hU.1.trans hScale.1,hScale.2.trans hL.2⟩

#print axioms expTaylor33Q_cast
#print axioms validExpSharpQNode_sound
end GPT6WitnessBridge
