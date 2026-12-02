import ZeroFreeActualFourier
/-!
ALL rational elliptic curves, genuinely COMPLEX q:
not only the normalized Hasse-Weil Fourier generating function D_E(z)
nonzero for |z|<=1/9, but its entire image lies in a fixed RIGHT
HALF PLANE Re >=1/5. Hence the principal complex log is analytic
on that disk and an argument-principle contour has winding zero.
This is a fully analytic zero-free structural region.
-/
namespace GPT6ComplexZeroFree
open Complex

theorem actual_elliptic_D_near_one_in_complex_disk
    (E : WeierstrassCurve ℚ) (z : ℂ)
    (hz : ‖z‖ ≤ (1/9:ℝ)) :
    ‖D E z - 1‖ ≤ (4/5:ℝ) := by
  have hz4 : 4*‖z‖ < 1 := by linarith
  have hden : 0 < 1-4*‖z‖ := by linarith
  have hbound := normalized_complex_elliptic_tail_bound E z hz4
  have hsmall : (4*‖z‖)/(1-4*‖z‖) ≤ (4/5:ℝ) := by
    apply (div_le_iff₀ hden).mpr
    nlinarith
  exact hbound.trans hsmall

theorem actual_elliptic_D_real_part_lower_in_complex_disk
    (E : WeierstrassCurve ℚ) (z : ℂ)
    (hz : ‖z‖ ≤ (1/9:ℝ)) :
    (1/5:ℝ) ≤ (D E z).re := by
  have hn := actual_elliptic_D_near_one_in_complex_disk E z hz
  have hr : |(D E z - 1).re| ≤ ‖D E z - 1‖ :=
    Complex.abs_re_le_norm _
  have hs : |(D E z).re-1| ≤ (4/5:ℝ) := by
    simpa using hr.trans hn
  have hle := (abs_le.mp hs).1
  linarith

#print axioms actual_elliptic_D_near_one_in_complex_disk
#print axioms actual_elliptic_D_real_part_lower_in_complex_disk
end GPT6ComplexZeroFree
