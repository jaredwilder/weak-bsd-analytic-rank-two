import LinearZeroFree
import ZeroFreeComplexTime
/-!
ALL rational elliptic curves, genuine full complex Hasse-Weil Fourier
heat is NONZERO throughout c*Re(w)>=7/4, using kernel-proven *linear*
all-curve Hasse bound 2n and exact exp(-7/4)≤9/50. This improves the
earlier all-complex-time cutoff >=2.
Entire COMPLEX q disk |z|<=9/50 has Re(D_E(z)) >=43/1681 >0.
Unconditional, no BSD/Fricke/GZK assumption.
-/
namespace GPT6HasseDisk
open Complex

theorem exp_neg_quarter_le_25_32 :
    Real.exp (-(1/4:ℝ)) ≤ (25/32:ℝ) := by
  let r : ℝ := Real.exp (-(1/4:ℝ))
  have hr : 0 < r := Real.exp_pos _
  have hs : r^2 = Real.exp (-(1/2:ℝ)) := by
    dsimp [r]
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num
  have hb : r^2 ≤ (61/100:ℝ) := by
    rw [hs]
    exact GPT6SharpHeat.exp_neg_half_le_sixtyone_hundred
  nlinarith

theorem exp_neg_seven_quarters_le_nine_fifty :
    Real.exp (-(7/4:ℝ)) ≤ (9/50:ℝ) := by
  have heq : Real.exp (-(7/4:ℝ)) =
      (Real.exp (-(1/2:ℝ)))^3 * Real.exp (-(1/4:ℝ)) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    norm_num
  rw [heq]
  calc
    _ ≤ (61/100:ℝ)^3 * (25/32:ℝ) :=
      mul_le_mul
        (pow_le_pow_left₀ (Real.exp_pos _).le
          GPT6SharpHeat.exp_neg_half_le_sixtyone_hundred 3)
        exp_neg_quarter_le_25_32
        (Real.exp_pos _).le (by norm_num)
    _ ≤ (9/50:ℝ) := by norm_num

theorem exp_neg_le_nine_fifty_of_seven_quarters
    (x:ℝ) (hx:(7/4:ℝ) ≤ x) :
    Real.exp (-x) ≤ (9/50:ℝ) :=
  (Real.exp_le_exp.mpr (neg_le_neg hx)).trans
    exp_neg_seven_quarters_le_nine_fifty

theorem actual_elliptic_D_complex_right_halfplane_linear_Hasse
    (E:WeierstrassCurve ℚ) (z:ℂ)
    (hz: ‖z‖ ≤ (9/50:ℝ)) :
    (43/1681:ℝ) ≤ (GPT6ComplexZeroFree.D E z).re := by
  have hr0 : 0 ≤ ‖z‖ := norm_nonneg z
  have hr1 : ‖z‖ < 1/4 := by linarith
  have hden : 0 < 1-‖z‖ := by linarith
  have hsq : 0 < (1-‖z‖)^2 := sq_pos_of_pos hden
  have hlower : (41/50:ℝ) ≤ 1-‖z‖ := by linarith
  have hsqmin : (41/50:ℝ)^2 ≤ (1-‖z‖)^2 := by nlinarith
  have hb := actual_elliptic_complex_linear_tail E z hr1
  have hq : 2/(1-‖z‖)^2-2 ≤ (1638/1681:ℝ) := by
    have hh : 2/(1-‖z‖)^2 ≤ (5000/1681:ℝ) := by
      apply (div_le_iff₀ hsq).mpr
      nlinarith
    linarith
  have hr := Complex.abs_re_le_norm (GPT6ComplexZeroFree.D E z - 1)
  have he : |(GPT6ComplexZeroFree.D E z).re-1| ≤
      (1638/1681:ℝ) := by
    simpa using hr.trans (hb.trans hq)
  linarith [(abs_le.mp he).1]

theorem actual_all_rational_elliptic_complex_heat_nonzero_ct_seven_quarters
    (E:WeierstrassCurve ℚ) (c:ℝ) (w:ℂ)
    (hct: (7/4:ℝ) ≤ c*w.re) :
    GPT6ComplexZeroFree.complexTimeHeat E c w ≠ 0 := by
  let z : ℂ := Complex.exp (-((c:ℂ)*w))
  have hz : ‖z‖ ≤ (9/50:ℝ) := by
    have hre : ((-((c:ℂ)*w)):ℂ).re = -(c*w.re) := by
      simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
    have hn : ‖z‖ = Real.exp (-(c*w.re)) := by
      simp only [z, Complex.norm_exp, hre]
    rw [hn]
    exact exp_neg_le_nine_fifty_of_seven_quarters (c*w.re) hct
  have hn : z≠0 := Complex.exp_ne_zero _
  intro hzero
  unfold GPT6ComplexZeroFree.complexTimeHeat at hzero
  exact hn ((actual_original_fourier_disk_zero_iff_zero_linear_Hasse
    E z hz).mp hzero)

#print axioms exp_neg_seven_quarters_le_nine_fifty
#print axioms actual_elliptic_D_complex_right_halfplane_linear_Hasse
#print axioms actual_all_rational_elliptic_complex_heat_nonzero_ct_seven_quarters
end GPT6HasseDisk
