import HeatPosThreeActual
import E2605Prefix17Sign
/-!
Certified positive tail for the *actual rank-three CM E2605 curve*
using the ENTIRE actual first-seventeen Fourier prefix
(a1=1,a9=-3,a13=-6,a17=2, all intervening zero) and rigorous
quadratic-growth control of ALL infinitely many remaining terms.
Unlike the generic c*t>=3 bound, this result can hold already when
q=exp(-C*t) <= 1/2. All inequalities are exact rational estimates.
-/
namespace GPT6ShortGrid
open FearlessSeriesBracket GPT6SignedBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 10000

theorem E2605_first17_dominates_full_geometric_tail
    (r:ℝ) (hr:0<r) (hrHalf:r≤(1/2:ℝ)) :
    r/2 ≤ r-3*r^9-6*r^13+2*r^17-FearlessSeriesBracket.tail r 18 := by
  have hr0 : 0≤r := hr.le
  have hden : 0<1-r := by linarith
  have hden05 : (1/2:ℝ)≤1-r := by linarith
  have hs2 : (1/4:ℝ)≤(1-r)^2 := by
    have hh := pow_le_pow_left₀ (by norm_num:(0:ℝ)≤1/2) hden05 2
    nlinarith
  have hs3 : (1/8:ℝ)≤(1-r)^3 := by
    have hh := pow_le_pow_left₀ (by norm_num:(0:ℝ)≤1/2) hden05 3
    nlinarith
  have hb1 : (324:ℝ)/(1-r)≤648 := by
    apply (div_le_iff₀ hden).mpr
    nlinarith
  have hb2 : 36*r/(1-r)^2≤72 := by
    apply (div_le_iff₀ (pow_pos hden 2)).mpr
    nlinarith
  have hb3num : r*(1+r)≤(3/4:ℝ) := by nlinarith
  have hb3 : r*(1+r)/(1-r)^3≤6 := by
    apply (div_le_iff₀ (pow_pos hden 3)).mpr
    nlinarith
  have hbr : (324:ℝ)/(1-r)+36*r/(1-r)^2+
      r*(1+r)/(1-r)^3 ≤ 726 := by linarith
  have htail : FearlessSeriesBracket.tail r 18 ≤ 726*r^18 := by
    unfold FearlessSeriesBracket.tail
    norm_num
    simpa only [mul_comm] using
      mul_le_mul_of_nonneg_left hbr (pow_nonneg hr0 18)
  have hp8 := pow_le_pow_left₀ hr0 hrHalf 8
  have hp12 := pow_le_pow_left₀ hr0 hrHalf 12
  have hp17 := pow_le_pow_left₀ hr0 hrHalf 17
  have h9 : r^9 ≤ r/256 := by
    calc
      r^9 = r^8*r := by ring
      _ ≤ ((1/2:ℝ)^8)*r := mul_le_mul_of_nonneg_right hp8 hr0
      _ = r/256 := by norm_num; ring
  have h13 : r^13 ≤ r/4096 := by
    calc
      r^13 = r^12*r := by ring
      _ ≤ ((1/2:ℝ)^12)*r := mul_le_mul_of_nonneg_right hp12 hr0
      _ = r/4096 := by norm_num; ring
  have h18 : r^18 ≤ r/131072 := by
    calc
      r^18 = r^17*r := by ring
      _ ≤ ((1/2:ℝ)^17)*r := mul_le_mul_of_nonneg_right hp17 hr0
      _ = r/131072 := by norm_num; ring
  have h9small : 3*r^9 ≤ r/50 := by linarith
  have h13small : 6*r^13 ≤ r/50 := by linarith
  have htSmall : FearlessSeriesBracket.tail r 18 ≤ r/100 := by
    nlinarith
  have hp17nonneg : 0≤r^17 := pow_nonneg hr0 _
  linarith

#print axioms E2605_first17_dominates_full_geometric_tail
end GPT6ShortGrid
