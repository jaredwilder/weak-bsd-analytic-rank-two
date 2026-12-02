import SharpHeat2
/-!
NEW genuinely COMPLEX zero-free disk for the ACTUAL all-rational-curves
elliptic Fourier L-function coefficient generating power series.
For every rational Weierstrass E and every complex z with |z|<=1/9,
the normalized genuine L-series D_E(z) = sum a_(k+1) z^k stays inside
the open complex unit disk centered at 1; therefore it has NO ZERO.

Uses only proven actual universal n^2 coefficient bound, an exact
2^k domination of (k+1), and the absolutely convergent geometric
series. All q complex (not merely real positive!). No BSD/GZK/Fricke.
-/
namespace GPT6ComplexZeroFree
open Complex Finset
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000

noncomputable def a (E : WeierstrassCurve ℚ) (k : ℕ) : ℂ :=
  (E.LFunction (k+1):ℂ)

noncomputable def D (E : WeierstrassCurve ℚ) (z : ℂ) : ℂ :=
  ∑' k : ℕ, a E k * z^k

theorem coef_zero (E : WeierstrassCurve ℚ) : a E 0 = 1 := by
  simp only [a, zero_add]
  norm_num [WeierstrassCurve.LFunction_isMultiplicative E |>.map_one]

theorem nat_square_le_four_pow (k : ℕ) :
    ((k:ℝ)+1)^2 ≤ (4:ℝ)^k := by
  have hh : ((k:ℝ)+1) ≤ (2:ℝ)^k := by
    exact_mod_cast k.lt_two_pow_self.succ_le
  have hsq := pow_le_pow_left₀
    (by positivity : 0 ≤ (k:ℝ)+1) hh 2
  have hpow : ((2:ℝ)^k)^2 = (4:ℝ)^k := by
    calc
      ((2:ℝ)^k)^2 = (2:ℝ)^(k*2) := by rw [pow_mul]
      _ = (2:ℝ)^(2*k) := by rw [Nat.mul_comm]
      _ = ((2:ℝ)^2)^k := by rw [pow_mul]
      _ = (4:ℝ)^k := by norm_num
  simpa only [hpow] using hsq

theorem actual_coefficient_quadratic_to_geometric
    (E : WeierstrassCurve ℚ) (k : ℕ) :
    ‖a E k‖ ≤ (4:ℝ)^k := by
  have h :
      ‖a E k‖ ≤ ((k:ℝ)+1)^2 := by
    rw [a, Complex.norm_intCast]
    simpa only [Nat.cast_add, Nat.cast_one] using
      FearlessGlobal.elliptic_coefficient_bound E (k+1)
  exact h.trans (nat_square_le_four_pow k)

theorem normalized_elliptic_power_series_summable
    (E : WeierstrassCurve ℚ) (z : ℂ)
    (hz : 4*‖z‖ < 1) :
    Summable (fun k : ℕ => a E k*z^k) := by
  have hgeom : Summable (fun k : ℕ => (4*‖z‖)^k) :=
    summable_geometric_of_lt_one (by positivity) hz
  apply Summable.of_norm_bounded hgeom
  intro k
  calc
    ‖a E k*z^k‖ = ‖a E k‖*‖z‖^k := by rw [norm_mul, norm_pow]
    _ ≤ (4:ℝ)^k*‖z‖^k :=
      mul_le_mul_of_nonneg_right
        (actual_coefficient_quadratic_to_geometric E k) (by positivity)
    _ = (4*‖z‖)^k := by rw [mul_pow]

theorem normalized_complex_elliptic_tail_bound
    (E : WeierstrassCurve ℚ) (z : ℂ)
    (hz : 4*‖z‖ < 1) :
    ‖D E z - 1‖ ≤ (4*‖z‖)/(1-4*‖z‖) := by
  let r : ℝ := ‖z‖
  let y : ℝ := 4*r
  have hy : 0 ≤ y := by dsimp [y,r]; positivity
  have hy1 : y < 1 := hz
  have hgeo : Summable (fun k : ℕ => y^k) :=
    summable_geometric_of_lt_one hy hy1
  have hs := normalized_elliptic_power_series_summable E z hz
  have hshift : Summable (fun k : ℕ => a E (k+1)*z^(k+1)) :=
    (summable_nat_add_iff 1).mpr hs
  have hgeoshift : Summable (fun k : ℕ => y^(k+1)) :=
    (summable_nat_add_iff 1).mpr hgeo
  have hD : D E z - 1 = ∑'k : ℕ, a E (k+1)*z^(k+1) := by
    have hh := hs.tsum_eq_zero_add
    unfold D at hh ⊢
    rw [hh]
    simp [coef_zero]
  have hcomp (k:ℕ) :
      ‖a E (k+1)*z^(k+1)‖ ≤ y^(k+1) := by
    calc
      _ = ‖a E (k+1)‖*‖z‖^(k+1) := by rw [norm_mul,norm_pow]
      _ ≤ (4:ℝ)^(k+1)*‖z‖^(k+1) :=
        mul_le_mul_of_nonneg_right
          (actual_coefficient_quadratic_to_geometric E (k+1))
          (by positivity)
      _ = y^(k+1) := by simp [y, r, mul_pow]
  have hsum : (∑'k : ℕ, y^(k+1)) = y/(1-y) := by
    have hh := hgeo.tsum_eq_zero_add
    rw [tsum_geometric_of_lt_one hy hy1] at hh
    simp only [pow_zero] at hh
    have hd : 1-y ≠ 0 := by linarith
    have he : (∑' k : ℕ, y^(k+1)) = (1-y)⁻¹-1 := by linarith only [hh]
    rw [he]
    field_simp
    ring
  calc
    ‖D E z - 1‖ = ‖∑'k:ℕ,a E (k+1)*z^(k+1)‖ := by rw [hD]
    _ ≤ ∑'k:ℕ,‖a E (k+1)*z^(k+1)‖ :=
      norm_tsum_le_tsum_norm hshift.norm
    _ ≤ ∑'k:ℕ,y^(k+1) := hshift.norm.tsum_le_tsum hcomp hgeoshift
    _ = y/(1-y) := hsum

theorem normalized_actual_elliptic_D_nonzero_small_complex_disk
    (E : WeierstrassCurve ℚ) (z : ℂ)
    (hz : ‖z‖ ≤ (1/9:ℝ)) :
    D E z ≠ 0 := by
  have hz4 : 4*‖z‖ < 1 := by linarith
  have hden : 0 < 1-4*‖z‖ := by linarith
  have hbound := normalized_complex_elliptic_tail_bound E z hz4
  have hsmall : (4*‖z‖)/(1-4*‖z‖) ≤ (4/5:ℝ) := by
    apply (div_le_iff₀ hden).mpr
    nlinarith
  intro hzero
  have heq : ‖D E z - 1‖ = 1 := by rw [hzero]; norm_num
  linarith

#print axioms normalized_actual_elliptic_D_nonzero_small_complex_disk
end GPT6ComplexZeroFree
