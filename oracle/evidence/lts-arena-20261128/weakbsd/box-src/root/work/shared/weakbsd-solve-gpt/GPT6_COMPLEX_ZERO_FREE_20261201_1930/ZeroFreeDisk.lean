import JensenDisk
import SharpHeat2
/-!
EXPERIMENTAL mathematical lane: entire COMPLEX zero-free disk of the
actual elliptic L-function Fourier power-series quotient D_E(z)=F_E(z)/z.
The real positive heat bound ct>=2 is already proven elsewhere;
this aims for complex |z|<=9/50. No modularity, Fricke, or BSD.
-/
namespace GPT6ZeroFree
open FearlessJensen
open Complex Finset
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000

private theorem coef_tail_tsum (E : WeierstrassCurve ℚ)
    (z : ℂ) (hz : ‖z‖ < 1) :
    D E z - 1 = ∑' k : ℕ, A E (k+1)*z^(k+1) := by
  have hs := D_summable E z hz
  have heq := hs.tsum_eq_zero_add
  unfold D at heq ⊢
  rw [← heq]
  simp [A_zero]
  ring

private theorem linear_tail_norm_bound (E : WeierstrassCurve ℚ)
    (z : ℂ) (hz : ‖z‖ < 1) :
    ‖D E z-1‖ ≤ 2/(1-‖z‖)^2 - 2 := by
  let r : ℝ := ‖z‖
  have hr : 0 ≤ r := norm_nonneg z
  have hs : Summable (fun k : ℕ => A E (k+1)*z^(k+1)) := by
    have hh := D_summable E z hz
    exact (summable_nat_add_iff 1).mpr hh
  have hm := majorant_summable r hr hz
  have hmTail : Summable (fun k : ℕ => 2*((k:ℝ)+2)*r^(k+1)) := by
    have hs' := (summable_nat_add_iff 1).mpr hm
    simpa only [Nat.cast_add, Nat.cast_one, show ∀ k : ℕ,
      (↑(k+1):ℝ)+1=(k:ℝ)+2 by intro k;push_cast;ring] using hs'
  have hmaj : ∀ k : ℕ,
    ‖A E (k+1)*z^(k+1)‖ ≤ 2*((k:ℝ)+2)*r^(k+1) := by
    intro k
    rw [norm_mul, norm_pow]
    have hb := A_norm E (k+1)
    have hbr : ‖A E (k+1)‖ ≤ 2*((k:ℝ)+2) := by
      convert hb using 1 <;> push_cast <;> ring
    exact mul_le_mul_of_nonneg_right hbr (by positivity)
  have heq : (∑'k : ℕ, 2*((k:ℝ)+2)*r^(k+1)) =
      2/(1-r)^2-2 := by
    have h0 := hm.tsum_eq_zero_add
    have hfull := majorant_sum r hr hz
    rw [hfull] at h0
    simpa only [Nat.cast_add, Nat.cast_one, pow_zero,
      mul_one, zero_add] using h0.symm
  calc
    ‖D E z-1‖ = ‖∑' k : ℕ, A E (k+1)*z^(k+1)‖ := by rw [coef_tail_tsum E z hz]
    _ ≤ ∑'k : ℕ, ‖A E (k+1)*z^(k+1)‖ :=
      norm_tsum_le_tsum_norm hs.norm
    _ ≤ ∑'k : ℕ, 2*((k:ℝ)+2)*r^(k+1) :=
      hs.norm.tsum_le_tsum hmaj hmTail
    _ = _ := heq

theorem elliptic_Fourier_quotient_ne_zero_in_complex_disk
    (E : WeierstrassCurve ℚ) (z : ℂ)
    (hz : ‖z‖ ≤ (9/50:ℝ)) :
    D E z ≠ 0 := by
  have hr0 : 0 ≤ ‖z‖ := norm_nonneg z
  have hr1 : ‖z‖ < 1 := by linarith
  have hden : 0 < 1-‖z‖ := by linarith
  have hsq : 0 < (1-‖z‖)^2 := sq_pos_of_pos hden
  have hbound := linear_tail_norm_bound E z hr1
  have hsmall : 2/(1-‖z‖)^2-2 < 1 := by
    apply (div_lt_iff₀ hsq).mpr
    nlinarith
  intro hzero
  have hn : ‖D E z-1‖ = 1 := by rw [hzero]; norm_num
  linarith

#print axioms elliptic_Fourier_quotient_ne_zero_in_complex_disk
end GPT6ZeroFree
