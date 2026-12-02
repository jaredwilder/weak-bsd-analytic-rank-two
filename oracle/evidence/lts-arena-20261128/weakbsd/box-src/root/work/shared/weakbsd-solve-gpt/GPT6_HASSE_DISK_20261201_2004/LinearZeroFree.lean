import ZeroFreeSharper
import JensenDisk
/-!
NEW SHARP COMPLEX ZERO-FREE DISK FOR EVERY RATIONAL ELLIPTIC CURVE.
Uses actual published peer's kernel-proven *linear Hasse* coefficient
bound |a_n(E)|<=2n for all n, not wasteful n^2.
The actual *infinite COMPLEX* normalized Hasse-Weil Fourier quotient
D_E(z) satisfies ||D_E(z)-1|| <= 2/(1-|z|)^2 - 2
for complex |z|<=9/50 (indeed all |z|<1/4).

Since 3*(1-9/50)^2 > 2, the RHS is <1 on the ENTIRE
complex radius 9/50 disk. Thus D_E(z) !=0 and the ORIGINAL Fourier
disk has only its forced zero at z=0. No BSD or modularity.
-/
namespace GPT6HasseDisk
open Complex Finset
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000

theorem peer_normalized_series_same (E:WeierstrassCurve ℚ) (z:ℂ):
    GPT6ComplexZeroFree.D E z = FearlessJensen.D E z := rfl

theorem actual_elliptic_complex_linear_tail
    (E:WeierstrassCurve ℚ) (z:ℂ)
    (hz: ‖z‖ < 1/4) :
    ‖GPT6ComplexZeroFree.D E z-1‖ ≤ 2/(1-‖z‖)^2-2 := by
  let r : ℝ := ‖z‖
  have hr : 0 ≤ r := norm_nonneg z
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hs := FearlessJensen.D_summable E z hr1
  have hmaj := FearlessJensen.majorant_summable r hr hr1
  have hsum : (∑'k:ℕ,2*((k:ℝ)+2)*r^(k+1))=2/(1-r)^2-2 := by
    have hh := hmaj.tsum_eq_zero_add
    rw [FearlessJensen.majorant_sum r hr hr1] at hh
    simp only [Nat.cast_zero,pow_zero,zero_add,one_mul] at hh
    have hshift : (∑'k:ℕ,2*((k:ℝ)+2)*r^(k+1)) =
        (∑'k:ℕ,2*((↑(k+1):ℝ)+1)*r^(k+1)) := by
      apply tsum_congr
      intro k
      push_cast
      ring
    rw [hshift]
    linarith only [hh]
  have hss : Summable (fun k:ℕ=>
      FearlessJensen.A E (k+1)*z^(k+1)) :=
    (summable_nat_add_iff 1).mpr hs
  have hmm : Summable (fun k:ℕ=>2*((k:ℝ)+2)*r^(k+1)) :=
    (summable_nat_add_iff 1).mpr hmaj |>.congr (by
      intro k
      push_cast
      ring)
  have heq : FearlessJensen.D E z - 1 =
      ∑' k:ℕ, FearlessJensen.A E (k+1)*z^(k+1) := by
    have h := hs.tsum_eq_zero_add
    unfold FearlessJensen.D at h ⊢
    rw [h]
    simp [FearlessJensen.A_zero]
  have hle (k:ℕ) :
      ‖FearlessJensen.A E (k+1)*z^(k+1)‖ ≤
      2*((k:ℝ)+2)*r^(k+1) := by
    rw [norm_mul,norm_pow]
    have h := FearlessJensen.A_norm E (k+1)
    have hh: ‖FearlessJensen.A E (k+1)‖ ≤
        2*((k:ℝ)+2) := by
      convert h using 1 <;> push_cast <;> ring
    exact mul_le_mul_of_nonneg_right hh (by positivity)
  rw [peer_normalized_series_same, heq]
  calc
    ‖∑'k:ℕ,FearlessJensen.A E (k+1)*z^(k+1)‖
      ≤ ∑'k:ℕ, ‖FearlessJensen.A E (k+1)*z^(k+1)‖ :=
      norm_tsum_le_tsum_norm hss.norm
    _ ≤ ∑'k:ℕ,2*((k:ℝ)+2)*r^(k+1) :=
      hss.norm.tsum_le_tsum hle hmm
    _ = _ := hsum

theorem actual_elliptic_D_ne_zero_linear_Hasse_disk
    (E:WeierstrassCurve ℚ) (z:ℂ)
    (hz: ‖z‖ ≤ (9/50:ℝ)) :
    GPT6ComplexZeroFree.D E z ≠ 0 := by
  have hr0 : 0 ≤ ‖z‖ := norm_nonneg z
  have hr1 : ‖z‖ < 1/4 := by linarith
  have hden : 0 < 1-‖z‖ := by linarith
  have hsq : 0 < (1-‖z‖)^2 := sq_pos_of_pos hden
  have hbound := actual_elliptic_complex_linear_tail E z hr1
  have hlower : (41/50:ℝ) ≤ 1-‖z‖ := by linarith
  have hsqmin : (41/50:ℝ)^2 ≤ (1-‖z‖)^2 := by nlinarith
  have hsmall : 2/(1-‖z‖)^2 -2 < 1 := by
    have h : 2/(1-‖z‖)^2 < (3:ℝ) := by
      apply (div_lt_iff₀ hsq).mpr
      nlinarith
    linarith
  intro hzero
  have hn : ‖GPT6ComplexZeroFree.D E z-1‖=1 := by
    rw [hzero]
    norm_num
  linarith

theorem actual_original_fourier_disk_zero_iff_zero_linear_Hasse
    (E:WeierstrassCurve ℚ) (z:ℂ)
    (hz:‖z‖ ≤ (9/50:ℝ)):
    FearlessUniversalFourier.disk E z=0 ↔ z=0 := by
  have hz1 : ‖z‖ < 1 := by linarith
  rw [GPT6ComplexZeroFree.actual_elliptic_fourier_disk_factor E z hz1]
  constructor
  · intro h
    exact (mul_eq_zero.mp h).resolve_right
      (actual_elliptic_D_ne_zero_linear_Hasse_disk E z hz)
  · intro h
    rw [h]
    ring

#print axioms actual_elliptic_complex_linear_tail
#print axioms actual_elliptic_D_ne_zero_linear_Hasse_disk
#print axioms actual_original_fourier_disk_zero_iff_zero_linear_Hasse
end GPT6HasseDisk
