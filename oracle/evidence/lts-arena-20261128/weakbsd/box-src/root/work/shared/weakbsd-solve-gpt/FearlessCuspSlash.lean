import FearlessCuspGrowth
namespace FearlessCuspSlash
open Complex UpperHalfPlane Filter Set MeasureTheory Asymptotics
open Matrix SpecialLinearGroup
open scoped Topology Manifold ModularForm CongruenceSubgroup MatrixGroups
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000

noncomputable def A (E : WeierstrassCurve ℚ) : ℝ :=
  2*FearlessCuspGrowth.absMass E/(2*Real.pi)^(7/4:ℝ)

theorem A_nonneg (E : WeierstrassCurve ℚ) : 0 ≤ A E := by
  unfold A
  positivity [FearlessCuspGrowth.absMass_nonneg E]

theorem growth (E : WeierstrassCurve ℚ) (z : ℍ) :
    ‖FearlessUniversalFourier.fourier E z‖ ≤ A E/z.im^(7/4:ℝ) := by
  have h := FearlessCuspGrowth.fourier_growth E z
  rw [Real.mul_rpow (by positivity : 0≤2*Real.pi) z.im_pos.le] at h
  unfold A
  rwa [div_div]

theorem slash_growth (E : WeierstrassCurve ℚ) (g : SL(2,ℤ)) (z : ℍ) :
    ‖(FearlessUniversalFourier.fourier E ∣[(2:ℤ)] g) z‖ ≤
      A E * ‖denom (mapGL ℝ g) z‖^(3/2:ℝ)/z.im^(7/4:ℝ) := by
  let d := ‖denom (mapGL ℝ g) z‖
  have hd : 0 < d := norm_pos_iff.mpr (denom_ne_zero _ _)
  have hy := z.im_pos
  have h := growth E (g • z)
  have him : (g • z).im = z.im/d^2 := by
    change ((mapGL ℝ g) • z).im = _
    rw [UpperHalfPlane.im_smul_eq_div_normSq,← Complex.sq_norm]
    simp [d]
  rw [him,Real.div_rpow hy.le (by positivity)] at h
  rw [ModularForm.SL_slash_apply,norm_mul,norm_zpow]
  change ‖FearlessUniversalFourier.fourier E (g • z)‖ * d^(-2:ℤ) ≤ _
  simp only [_root_.zpow_neg, zpow_ofNat]
  calc
    _ ≤ (A E/(z.im^(7/4:ℝ)/(d^2)^(7/4:ℝ)))*(d^2)⁻¹ :=
      mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by
      have hpow : (d^2)^(7/4:ℝ)=d^(7/2:ℝ) := by
        rw [← Real.rpow_natCast,← Real.rpow_mul hd.le]
        norm_num
      rw [hpow,div_div_eq_mul_div]
      have hpow2 : d^(7/2:ℝ)=d^(3/2:ℝ)*d^2 := by
        rw [← Real.rpow_natCast,← Real.rpow_add hd]
        norm_num
      rw [hpow2]
      field_simp
      ring

theorem denom_strip (g : GL (Fin 2) ℝ) (H : ℝ) (hH : 0≤H) (z : ℍ)
    (hx : |z.re| ≤ H) (hy : 1≤z.im) :
    ‖denom g z‖ ≤ (|g 1 0| * (H+1)+|g 1 1|)*z.im := by
  have hnorm : ‖(z:ℂ)‖ ≤ (H+1)*z.im := by
    have h := Complex.norm_le_abs_re_add_abs_im (z:ℂ)
    change ‖(z:ℂ)‖ ≤ |z.re|+|z.im| at h
    rw [abs_of_pos z.im_pos] at h
    change ‖(z:ℂ)‖ ≤ |z.re|+z.im at h
    nlinarith [mul_nonneg hH (sub_nonneg.mpr hy)]
  unfold denom
  apply (norm_add_le _ _).trans
  rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
  have h : ‖(z:ℂ)‖ * |g 1 0| ≤ ((H+1)*z.im)* |g 1 0| :=
    mul_le_mul_of_nonneg_right hnorm (abs_nonneg _)
  nlinarith [mul_nonneg (abs_nonneg (g 1 1)) (sub_nonneg.mpr hy)]

#print axioms growth
#print axioms slash_growth
#print axioms denom_strip
end FearlessCuspSlash
