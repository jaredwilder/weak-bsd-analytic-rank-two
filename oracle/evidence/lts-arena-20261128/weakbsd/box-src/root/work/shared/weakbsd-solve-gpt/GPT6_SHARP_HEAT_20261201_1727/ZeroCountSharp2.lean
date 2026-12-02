import SharpHeat2
import UniversalZeroCap
/-!
Sharp all-curve sign-variation control: for every rational
elliptic curve, the ACTUAL real Hasse-Weil heat series has no roots
at or beyond t=2/c. In particular any c>=2 gives the EXACT zeroCount
on (1,infinity) as 0. Previous team result required c>=64.
-/
namespace GPT6SharpHeat
open FearlessSignVariation FearlessUniversalMomentBound

theorem actual_heat_positive_ct_two
    (E : WeierstrassCurve ℚ) (c t : ℝ)
    (hc : 0 < c) (ht : 0 < t) (hct : 2 ≤ c*t) :
    0 < FearlessUniversalMomentBound.F E c t := by
  change 0 < (FearlessUniversalMellin.heat E c t).re
  exact every_rational_elliptic_complex_heat_positive_ct_two E c t hc ht hct

theorem zero_count_eq_zero_of_scale_ge_two
    (E : WeierstrassCurve ℚ) (c : ℝ) (hc : 2 ≤ c) :
    FearlessSignVariation.zeroCount E c = 0 := by
  haveI : IsEmpty {t : ℝ // 1 < t ∧
      FearlessUniversalMomentBound.F E c t = 0} := ⟨fun t => by
    have hc0 : 0 < c := by linarith
    have ht0 : 0 < t.val := by linarith [t.property.1]
    have hct : 2 ≤ c*t.val := by
      nlinarith [mul_nonneg (show 0 ≤ c by linarith)
        (sub_nonneg.mpr (le_of_lt t.property.1))]
    have hp := actual_heat_positive_ct_two E c t.val hc0 ht0 hct
    exact (ne_of_gt hp) t.property.2⟩
  unfold FearlessSignVariation.zeroCount
  simp

#print axioms actual_heat_positive_ct_two
#print axioms zero_count_eq_zero_of_scale_ge_two
end GPT6SharpHeat
