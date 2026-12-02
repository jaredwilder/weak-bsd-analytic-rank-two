import ActualEulerTail
import GeometricTailMono
import E2605ActualCoefficientSmoke
/-!
Real infinite Fourier-series positivity criterion: when q is at most
1/1000, the entire quadratic-geometric tail after the leading n=1
coefficient is strictly smaller than q. This is a genuine infinite
estimate, not a finite numerical check.
-/
namespace GPT6SignedBridge
open FearlessSeriesBracket GPT6CloseActualEuler GPT6FixedPoint

theorem quadratic_tail_lt_q_of_small_q (r : ℝ)
    (hr : 0 < r) (hrSmall : r ≤ (1/1000:ℝ)) :
    FearlessSeriesBracket.tail r 2 < r := by
  have hNon : 0 ≤ r := hr.le
  have hDen : 0 < 1-r := by linarith
  have hBase : (9/10:ℝ) ≤ 1-r := by linarith
  have hCubeBase := pow_le_pow_left₀
      (by norm_num : (0:ℝ) ≤ 9/10) hBase 3
  have hDen2 : (1/2:ℝ) ≤ (1-r)^2 := by
    have hSq := pow_le_pow_left₀
      (by norm_num : (0:ℝ) ≤ 9/10) hBase 2
    nlinarith
  have hDen3 : (1/2:ℝ) ≤ (1-r)^3 := by nlinarith
  have hb1 : 4/(1-r) ≤ (8:ℝ) := by
    apply (div_le_iff₀ hDen).mpr
    nlinarith
  have hb2 : 4*r/(1-r)^2 ≤ (1:ℝ) := by
    apply (div_le_iff₀ (pow_pos hDen 2)).mpr
    nlinarith
  have hsquare : r^2 ≤ (1/1000:ℝ)*r := by
    nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hrSmall)]
  have hb3 : r*(1+r)/(1-r)^3 ≤ (1:ℝ) := by
    apply (div_le_iff₀ (pow_pos hDen 3)).mpr
    nlinarith
  have hbracket : 4/(1-r)+4*r/(1-r)^2+
      r*(1+r)/(1-r)^3 ≤ (10:ℝ) := by linarith
  have hSqPos : 0 ≤ r^2 := sq_nonneg r
  have hBound : FearlessSeriesBracket.tail r 2 ≤ 10*r^2 := by
    unfold FearlessSeriesBracket.tail
    norm_num
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left hbracket hSqPos
  have hStrict : 10*r^2 < r := by
    nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hrSmall)]
  exact hBound.trans_lt hStrict

#print axioms quadratic_tail_lt_q_of_small_q
end GPT6SignedBridge
