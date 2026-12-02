import LinearZeroFreeComplexTime
import FearlessUniversalFricke
/-!
NEW TRUE Hasse-Weil Mellin-heat QUANTITATIVE LOWER BOUND FOR ALL E/Q.
Connects the all-complex zero-free Hasse disk directly back to
the EXACT FearlessUniversalMellin.heat used in the original weakBSD
Mellin/Fricke formalization.

At c,t>0, c*t>=7/4:
  Re(heat_E(c,t)) >= (43/1681)*exp(-c*t) > 0.
No conditional Fricke law, modularity, or GZK.
This is strict positivity of full original complex Hasse-Weil heat,
with an explicit absolute quantitative margin (not just nonzero).
-/
namespace GPT6HasseDisk
open Complex

theorem actual_elliptic_Mellin_heat_real_quantitative_lower
    (E:WeierstrassCurve ℚ) (c t:ℝ)
    (hc:0<c) (ht:0<t) (hct:(7/4:ℝ)≤c*t) :
    (43/1681:ℝ) * Real.exp (-(c*t)) ≤
      (FearlessUniversalMellin.heat E c t).re := by
  let q : ℝ := Real.exp (-(c*t))
  have hq : 0<q := Real.exp_pos _
  have hqbd : q ≤ (9/50:ℝ) :=
    exp_neg_le_nine_fifty_of_seven_quarters (c*t) hct
  have hz : ‖(q:ℂ)‖ ≤ (9/50:ℝ) := by
    simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hq] using hqbd
  have hz1 : ‖(q:ℂ)‖ < 1 := by linarith
  have hD := actual_elliptic_D_complex_right_halfplane_linear_Hasse
    E (q:ℂ) hz
  have hRep : (FearlessUniversalMellin.heat E c t).re =
      q*(GPT6ComplexZeroFree.D E (q:ℂ)).re := by
    have hheat : FearlessUniversalMellin.heat E c t =
        FearlessUniversalFourier.disk E (q:ℂ) := by
      simpa only [FearlessUniversalFricke.heat, q] using
        FearlessUniversalFricke.heat_disk E c t hc ht
    rw [hheat]
    rw [GPT6ComplexZeroFree.actual_elliptic_fourier_disk_factor E
      (q:ℂ) hz1]
    simp
  rw [hRep]
  change (43/1681:ℝ)*q ≤ _
  simpa only [mul_comm] using mul_le_mul_of_nonneg_left hD hq.le

theorem actual_elliptic_Mellin_heat_strictly_positive_ct_seven_quarters
    (E:WeierstrassCurve ℚ) (c t:ℝ)
    (hc:0<c) (ht:0<t) (hct:(7/4:ℝ)≤c*t) :
    0 < (FearlessUniversalMellin.heat E c t).re := by
  have h := actual_elliptic_Mellin_heat_real_quantitative_lower
    E c t hc ht hct
  have hp : (0:ℝ) <
      (43/1681:ℝ)*Real.exp (-(c*t)) :=
    mul_pos (by norm_num) (Real.exp_pos _)
  linarith

#print axioms actual_elliptic_Mellin_heat_real_quantitative_lower
#print axioms actual_elliptic_Mellin_heat_strictly_positive_ct_seven_quarters
end GPT6HasseDisk
