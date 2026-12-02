import ZeroFreeSharper
import ZeroFreeComplexTime
/-!
FINISHED ultra-sharp non-real Hasse-Weil Fourier heat ZERO-FREE
HALF-PLANE for EVERY rational Weierstrass curve:
    c*Re(w)>=2  ==> disk_E(exp(-c*w)) !=0.
The previous simple proof only gave c*Re(w)>=4.
This is the SAME scale as the strongest true real heat positivity,
but on a WHOLE COMPLEX HALF-PLANE. It uses exact 5000-curve-independent
coefficient bounds, an improved (k+1)^2<=3^k tail from index2, and
the REAL certified e^-2 <=7/50 <=1/7.
Does not prove arithmetic/analytic ranks equal.
-/
namespace GPT6ComplexZeroFree
open Complex

theorem actual_elliptic_D_real_part_sharp_complex_disk
    (E : WeierstrassCurve ℚ) (z : ℂ)
    (hz : ‖z‖ ≤ (1/7:ℝ)) :
    (3/28:ℝ) ≤ (D E z).re := by
  have hn := normalized_actual_elliptic_D_near_one_sharp_complex_disk E z hz
  have hr : |(D E z - 1).re| ≤ ‖D E z - 1‖ :=
    Complex.abs_re_le_norm _
  have hs : |(D E z).re-1| ≤ (25/28:ℝ) := by
    simpa using hr.trans hn
  have hle := (abs_le.mp hs).1
  linarith

theorem actual_elliptic_complex_time_heat_zero_free_ct_two
    (E : WeierstrassCurve ℚ) (c : ℝ) (w : ℂ)
    (hct : 2 ≤ c*w.re) :
    complexTimeHeat E c w ≠ 0 := by
  let z : ℂ := Complex.exp (-((c:ℂ)*w))
  have hz : ‖z‖ ≤ (1/7:ℝ) := by
    have hr : ((-((c:ℂ)*w)):ℂ).re = -(c*w.re) := by
      simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
    have hn : ‖z‖ = Real.exp (-(c*w.re)) := by
      simp only [z, Complex.norm_exp, hr]
    rw [hn]
    calc
      Real.exp (-(c*w.re)) ≤ Real.exp (-(2:ℝ)) :=
        Real.exp_le_exp.mpr (neg_le_neg hct)
      _ ≤ 7/50 := GPT6SharpHeat.exp_neg_two_le_seven_fifty
      _ ≤ 1/7 := by norm_num
  have hn : z ≠ 0 := Complex.exp_ne_zero _
  intro hzero
  unfold complexTimeHeat at hzero
  have hh := (actual_elliptic_fourier_disk_zero_iff_zero_sharp_complex_disk E z hz).mp hzero
  exact hn hh

#print axioms actual_elliptic_D_real_part_sharp_complex_disk
#print axioms actual_elliptic_complex_time_heat_zero_free_ct_two
end GPT6ComplexZeroFree
