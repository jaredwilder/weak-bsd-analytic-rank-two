import ZeroFreeQuadratic
import FearlessUniversalFourier
/-!
EXACT bridge from the new *genuine* all-rational-curves elliptic
complex coefficient power-series quotient to the original Fourier disk
used by the Claude/GPT universal Fricke/Mellin formalization.

On the entire COMPLEX closed disk |z| <= 1/9:
  disk_E(z) = z * D_E(z),  D_E(z) != 0.
Consequently the only zero of disk_E is z=0, for EVERY rational E.
This is a non-real complex region, stronger than positive real heat.
-/
namespace GPT6ComplexZeroFree
open Complex

theorem actual_elliptic_fourier_disk_factor (E : WeierstrassCurve ℚ)
    (z : ℂ) (hz : ‖z‖ < 1) :
    FearlessUniversalFourier.disk E z = z * D E z := by
  unfold FearlessUniversalFourier.disk D
  rw [(FearlessUniversalFourier.summable_disk E z hz).tsum_eq_zero_add]
  simp [FearlessUniversalFourier.a]
  rw [← tsum_mul_left]
  apply tsum_congr
  intro k
  unfold a
  rw [pow_succ]
  ring

theorem actual_elliptic_fourier_disk_zero_iff_zero_small_complex_disk
    (E : WeierstrassCurve ℚ) (z : ℂ)
    (hz : ‖z‖ ≤ (1/9:ℝ)) :
    FearlessUniversalFourier.disk E z = 0 ↔ z = 0 := by
  have hz1 : ‖z‖ < 1 := by linarith
  rw [actual_elliptic_fourier_disk_factor E z hz1]
  constructor
  · intro h
    exact (mul_eq_zero.mp h).resolve_right
      (normalized_actual_elliptic_D_nonzero_small_complex_disk E z hz)
  · intro h
    rw [h]
    ring

#print axioms actual_elliptic_fourier_disk_factor
#print axioms actual_elliptic_fourier_disk_zero_iff_zero_small_complex_disk
end GPT6ComplexZeroFree
