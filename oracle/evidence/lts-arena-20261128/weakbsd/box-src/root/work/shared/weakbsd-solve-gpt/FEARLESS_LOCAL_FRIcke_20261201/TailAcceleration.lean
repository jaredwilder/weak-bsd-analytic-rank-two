import SharpLinearHeat
/-! Quantify the rigorous tail improvement, not an asserted runtime speedup. -/
namespace FearlessLinearHasse
open FearlessSeriesBracket FearlessUniversalMomentBound FearlessExplicitUniversalBound
set_option maxHeartbeats 10000000

theorem tail_reduction_factor (r:ℝ) (N:ℕ) (hN:0<N) (hr:0≤r) (hr1:r<1) :
    tail2 r N ≤ (2/(N:ℝ))*tail r N := by
  have hn : (0:ℝ)<N := by exact_mod_cast hN
  have hd : 0<1-r := by linarith
  have hbase : (N:ℝ)/(1-r)+r/(1-r)^2 ≤
      ((N:ℝ)^2/(1-r)+2*N*r/(1-r)^2+r*(1+r)/(1-r)^3)/(N:ℝ) := by
    apply (le_div_iff₀ hn).mpr
    have hpos : 0≤(N:ℝ)*r/(1-r)^2 := by positivity
    have hpos' : 0≤r*(1+r)/(1-r)^3 := by positivity
    calc
      _ = (N:ℝ)^2/(1-r)+N*r/(1-r)^2 := by ring
      _ ≤ _ := by
        rw [show 2*(N:ℝ)*r/(1-r)^2 = (N:ℝ)*r/(1-r)^2+(N:ℝ)*r/(1-r)^2 by ring]
        linarith
  unfold tail2 tail
  calc
    _ ≤ 2*r^N*(((N:ℝ)^2/(1-r)+2*N*r/(1-r)^2+r*(1+r)/(1-r)^3)/(N:ℝ)) :=
      mul_le_mul_of_nonneg_left hbase (by positivity)
    _ = _ := by ring

theorem tail5000_factor (r:ℝ) (hr:0≤r) (hr1:r<1) :
    tail2 r 5001 ≤ tail r 5001 / 2500 := by
  apply (tail_reduction_factor r 5001 (by decide) hr hr1).trans
  have hnon : 0≤tail r 5001 := by unfold tail; positivity
  calc
    _ ≤ (1/2500:ℝ)*tail r 5001 := mul_le_mul_of_nonneg_right (by norm_num) hnon
    _ = _ := by ring

theorem all_curves_5000_certified_tail (E:WeierstrassCurve ℚ) (c t:ℝ)
    (hc:0<c) (ht:0<t) :
    |F E c t-(∑ k ∈ Finset.range 5000,a E k*q c t^(k+1))|
      ≤ tail (q c t) 5001/2500 := by
  apply (true_linear_fourier_tail E c t hc ht 5000).trans
  apply tail5000_factor _ (Real.exp_pos _).le
  change Real.exp (-(c*t))<1
  rw [←Real.exp_zero]
  exact Real.exp_lt_exp.mpr (neg_lt_zero.mpr (mul_pos hc ht))

#print axioms tail_reduction_factor
#print axioms tail5000_factor
#print axioms all_curves_5000_certified_tail
end FearlessLinearHasse
