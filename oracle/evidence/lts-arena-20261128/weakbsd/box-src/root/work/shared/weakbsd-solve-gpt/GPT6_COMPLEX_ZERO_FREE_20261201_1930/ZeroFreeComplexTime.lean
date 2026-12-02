import ZeroFreeRightHalfPlane
/-!
ALL-RATIONAL-ELLIPTIC NONREAL COMPLEX TIME: every actual Fourier/heat
function is NONZERO throughout a whole right complex half-plane,
not just on the positive real time axis, with explicit scale.
If c>0 and Re(w)*c >=4, then z=exp(-c*w) lies in the proved actual
complex zero-free disk |z|<=1/9; exponential is never zero.
This is a genuine holomorphic nonvanishing domain, an ingredient for
a future complex-argument/Jensen/contour proof, not a BSD rank theorem.
-/
namespace GPT6ComplexZeroFree
open Complex

noncomputable def complexTimeHeat (E : WeierstrassCurve ℚ)
    (c : ℝ) (w : ℂ) : ℂ :=
  FearlessUniversalFourier.disk E (Complex.exp (-((c:ℂ)*w)))

theorem actual_elliptic_complex_time_heat_zero_free_halfplane
    (E : WeierstrassCurve ℚ) (c : ℝ) (w : ℂ)
    (hc : 0 < c) (hw : 4 ≤ c*w.re) :
    complexTimeHeat E c w ≠ 0 := by
  let z : ℂ := Complex.exp (-((c:ℂ)*w))
  have hz : ‖z‖ ≤ (1/9:ℝ) := by
    have hr : ((-((c:ℂ)*w)):ℂ).re = -(c*w.re) := by
      simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
    have hn : ‖z‖ = Real.exp (-(c*w.re)) := by
      simp only [z, Complex.norm_exp, hr]
    have hExpTwo := GPT6SharpHeat.exp_neg_two_le_seven_fifty
    have hExpFour : Real.exp (-(4:ℝ)) ≤ (1/9:ℝ) := by
      have hh : Real.exp (-(4:ℝ)) = Real.exp (-(2:ℝ))^2 := by
        rw [←Real.exp_nat_mul]
        congr 1
        norm_num
      rw [hh]
      have hquad := pow_le_pow_left₀ (Real.exp_pos _).le hExpTwo 2
      nlinarith
    rw [hn]
    exact (Real.exp_le_exp.mpr (neg_le_neg hw)).trans hExpFour
  have hn : z ≠ 0 := Complex.exp_ne_zero _
  intro hzero
  unfold complexTimeHeat at hzero
  have hh := (actual_elliptic_fourier_disk_zero_iff_zero_small_complex_disk E z hz).mp hzero
  exact hn hh

#print axioms actual_elliptic_complex_time_heat_zero_free_halfplane
end GPT6ComplexZeroFree
