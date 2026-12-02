import SharpHeat
import RankCrossingRoute
/-!
21x sharpening of Claude's sign-variation / finite crossing program:
the TRUE actual elliptic heat F(E,c,t) is >0 for all t>=3/c.
For c>=3, the actual half-heat has ZERO roots on t>1,
so the zeroCount invariant is literally zero. Previous verified
large-scale control only covered c>=64.
A theorem about all rational elliptic curves, no Fricke/BSD premise.
-/
namespace GPT6SharpHeat
open FearlessSignVariation FearlessUniversalMomentBound
open FearlessUniversalFricke

theorem actual_heat_positive_ct_three
    (E : WeierstrassCurve ℚ) (c t : ℝ)
    (hc : 0 < c) (ht : 0 < t) (hct : 3 ≤ c*t) :
    0 < FearlessUniversalMomentBound.F E c t := by
  change 0 < (FearlessUniversalMellin.heat E c t).re
  exact every_rational_elliptic_complex_heat_positive_ct_three E c t hc ht hct

theorem zero_count_eq_zero_of_scale_ge_three
    (E : WeierstrassCurve ℚ) (c : ℝ) (hc : 3 ≤ c) :
    FearlessSignVariation.zeroCount E c = 0 := by
  haveI : IsEmpty {t : ℝ // 1 < t ∧
      FearlessUniversalMomentBound.F E c t = 0} := ⟨fun t => by
    have hc0 : 0 < c := by linarith
    have ht0 : 0 < t.val := by linarith [t.property.1]
    have hct : 3 ≤ c*t.val := by
      nlinarith [mul_nonneg (show 0 ≤ c by linarith)
        (sub_nonneg.mpr (le_of_lt t.property.1))]
    have hp := actual_heat_positive_ct_three E c t.val hc0 ht0 hct
    exact (ne_of_gt hp) t.property.2⟩
  unfold FearlessSignVariation.zeroCount
  simp

#print axioms actual_heat_positive_ct_three
#print axioms zero_count_eq_zero_of_scale_ge_three
end GPT6SharpHeat
