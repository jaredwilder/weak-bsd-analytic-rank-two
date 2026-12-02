import ZeroFreeActualFourier
/-!
EXACT improved universal COMPLEX zero-free disk for the ACTUAL
elliptic Fourier generating function using only the verified n^2
coefficient bound, NO modularity or BSD.
New idea: isolate k=1, with coefficient ≤4, and bound (k+1)^2≤3^k
for all k≥2, not the wasteful ≤4^k uniform bound.
Result: |z|≤1/7 => ‖D_E(z)-1‖≤25/28<1, for EVERY rational E.
-/
namespace GPT6ComplexZeroFree
open Complex Finset
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

theorem nat_square_le_three_pow_of_two_le
    (n : ℕ) (hn : 2 ≤ n) :
    ((n:ℝ)+1)^2 ≤ (3:ℝ)^n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
    have hh : ((n:ℝ)+2)^2 ≤ 3*((n:ℝ)+1)^2 := by
      nlinarith [sq_nonneg ((n:ℝ)-2)]
    have hi : ((n:ℝ)+2)^2 ≤ 3*(3:ℝ)^n :=
      hh.trans (mul_le_mul_of_nonneg_left ih (by norm_num))
    convert hi using 1 <;> push_cast <;> ring

theorem actual_coefficient_three_geometric_of_two_le
    (E : WeierstrassCurve ℚ) (n : ℕ) (hn : 2 ≤ n) :
    ‖a E n‖ ≤ (3:ℝ)^n := by
  have hh : ‖a E n‖ ≤ ((n:ℝ)+1)^2 := by
    rw [a, Complex.norm_intCast]
    simpa only [Nat.cast_add, Nat.cast_one] using
      FearlessGlobal.elliptic_coefficient_bound E (n+1)
  exact hh.trans (nat_square_le_three_pow_of_two_le n hn)

theorem normalized_complex_elliptic_sharp_tail_bound
    (E : WeierstrassCurve ℚ) (z : ℂ)
    (hz : 4*‖z‖ < 1) :
    ‖D E z - 1‖ ≤ 4*‖z‖ +
      (3*‖z‖)^2/(1-3*‖z‖) := by
  let r : ℝ := ‖z‖
  let y : ℝ := 3*r
  have hy : 0 ≤ y := by dsimp [y,r]; positivity
  have hy1 : y < 1 := by dsimp [y,r]; linarith [norm_nonneg z]
  have hgeo : Summable (fun k : ℕ => y^k) :=
    summable_geometric_of_lt_one hy hy1
  have hs := normalized_elliptic_power_series_summable E z hz
  have hs1 : Summable (fun k : ℕ => a E (k+1)*z^(k+1)) :=
    (summable_nat_add_iff 1).mpr hs
  have hs2 : Summable (fun k : ℕ => a E (k+2)*z^(k+2)) :=
    (summable_nat_add_iff 2).mpr hs
  have hgeoshift : Summable (fun k : ℕ => y^(k+2)) :=
    (summable_nat_add_iff 2).mpr hgeo
  have hD : D E z -1 = a E 1 * z + ∑'k:ℕ, a E (k+2)*z^(k+2) := by
    have h0 := hs.tsum_eq_zero_add
    have h1 := hs1.tsum_eq_zero_add
    unfold D at h0 ⊢
    rw [h0, h1]
    simp [coef_zero]
  have hcomp (k:ℕ) :
      ‖a E (k+2)*z^(k+2)‖ ≤ y^(k+2) := by
    calc
      _ = ‖a E (k+2)‖*‖z‖^(k+2) := by rw [norm_mul,norm_pow]
      _ ≤ (3:ℝ)^(k+2)*‖z‖^(k+2) :=
        mul_le_mul_of_nonneg_right
          (actual_coefficient_three_geometric_of_two_le E (k+2) (by omega))
          (by positivity)
      _ = y^(k+2) := by simp [y, r, mul_pow]
  have hsum : (∑'k:ℕ,y^(k+2)) = y^2/(1-y) := by
    have h0 := hgeo.tsum_eq_zero_add
    have hgeoshift1 : Summable (fun k : ℕ => y^(k+1)) :=
      (summable_nat_add_iff 1).mpr hgeo
    have h1 := hgeoshift1.tsum_eq_zero_add
    rw [tsum_geometric_of_lt_one hy hy1] at h0
    simp only [pow_zero] at h0
    have hd : 1-y ≠ 0 := by linarith
    have h1' : (∑'k:ℕ,y^(k+1)) = y + (∑'k:ℕ,y^(k+2)) := by
      simpa [Nat.add_assoc] using h1
    have he : (∑'k:ℕ,y^(k+2)) = (1-y)⁻¹ - 1 - y := by
      linarith only [h0,h1']
    rw [he]
    field_simp
    ring
  have hfirst : ‖a E 1*z‖ ≤ 4*r := by
    rw [norm_mul]
    have hh := actual_coefficient_quadratic_to_geometric E 1
    norm_num at hh
    simpa only [pow_one] using
      mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ ‖z‖)
  calc
    ‖D E z-1‖ = ‖a E 1*z+ ∑'k:ℕ,a E (k+2)*z^(k+2)‖ := by rw [hD]
    _ ≤ ‖a E 1*z‖+‖∑'k:ℕ,a E (k+2)*z^(k+2)‖ := norm_add_le _ _
    _ ≤ 4*r + (∑'k:ℕ,‖a E (k+2)*z^(k+2)‖) := by
      apply add_le_add
      · exact hfirst
      · exact norm_tsum_le_tsum_norm hs2.norm
    _ ≤ 4*r+ (∑'k:ℕ,y^(k+2)) :=
      add_le_add_right (hs2.norm.tsum_le_tsum hcomp hgeoshift) (4*r)
    _ = 4*r + y^2/(1-y) := by rw [hsum]
    _ = _ := by rfl

theorem normalized_actual_elliptic_D_near_one_sharp_complex_disk
    (E : WeierstrassCurve ℚ) (z : ℂ)
    (hz : ‖z‖ ≤ (1/7:ℝ)) :
    ‖D E z -1‖ ≤ (25/28:ℝ) := by
  have hz4 : 4*‖z‖ < 1 := by linarith
  have hden : 0 < 1-3*‖z‖ := by linarith
  have hbound := normalized_complex_elliptic_sharp_tail_bound E z hz4
  have hprod : 0 ≤ (1-7*‖z‖)*(25-12*‖z‖) :=
    mul_nonneg (by linarith) (by linarith)
  have hq : (3*‖z‖)^2/(1-3*‖z‖) ≤ 25/28-4*‖z‖ := by
    apply (div_le_iff₀ hden).mpr
    nlinarith [hprod]
  linarith

theorem actual_elliptic_fourier_disk_zero_iff_zero_sharp_complex_disk
    (E : WeierstrassCurve ℚ) (z : ℂ)
    (hz : ‖z‖ ≤ (1/7:ℝ)) :
    FearlessUniversalFourier.disk E z = 0 ↔ z = 0 := by
  have hz1 : ‖z‖ < 1 := by linarith
  rw [actual_elliptic_fourier_disk_factor E z hz1]
  constructor
  · intro h
    have hn : D E z ≠ 0 := by
      intro hz0
      have hh := normalized_actual_elliptic_D_near_one_sharp_complex_disk E z hz
      rw [hz0] at hh
      norm_num at hh
    exact (mul_eq_zero.mp h).resolve_right hn
  · intro h
    rw [h]
    ring

#print axioms nat_square_le_three_pow_of_two_le
#print axioms normalized_complex_elliptic_sharp_tail_bound
#print axioms normalized_actual_elliptic_D_near_one_sharp_complex_disk
#print axioms actual_elliptic_fourier_disk_zero_iff_zero_sharp_complex_disk
end GPT6ComplexZeroFree
