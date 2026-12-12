import TwistSum
import E2605GaussNonzero
import NativeAnalytic
namespace BSDTwist
open Complex DirichletCharacter GPT6HardGZK UpperHalfPlane
open scoped MatrixGroups ModularForm
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

theorem f32_disk (z:ℂ) (hz:0<z.im) :
    f32 z=FearlessUniversalFourier.disk E32Q (Function.Periodic.qParam 1 z) := by
  have hh := (B257.f32_coeff_eq_E32 z hz).tsum_eq
  change (∑' k:ℕ, B257.linkE32 (k+1)*L41.qe (k+1) z)=f32 z at hh
  rw [←hh]
  unfold FearlessUniversalFourier.disk
  have hq : ‖Function.Periodic.qParam 1 z‖<1 := by
    rw [Function.Periodic.norm_qParam,div_one]
    exact Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  have hs:=FearlessUniversalFourier.summable_disk E32Q _ hq
  rw [hs.tsum_eq_zero_add]
  have h0 : FearlessUniversalFourier.a E32Q 0 = 0 := by simp [FearlessUniversalFourier.a]
  rw [h0,zero_mul,zero_add]
  apply tsum_congr
  intro k
  unfold B257.linkE32 L41.qe Function.Periodic.qParam
  simp only [FearlessUniversalFourier.a,Complex.ofReal_one,div_one]
  rw [←Complex.exp_nat_mul]
  congr 2
  ring

theorem q_shift (z:ℂ) (r:ZMod 2605) :
    Function.Periodic.qParam 1 (z+(r.val:ℂ)/2605) =
      Function.Periodic.qParam 1 z*ZMod.stdAddChar r := by
  rw [ZMod.stdAddChar_apply,ZMod.toCircle_apply]
  unfold Function.Periodic.qParam
  simp only [ofReal_one,div_one]
  rw [←Complex.exp_add]
  congr 1
  ring

theorem exact_twist (z:ℂ) (hz:0<z.im) :
    twistForm 2605 χ2605 z = gaussSum χ2605 ZMod.stdAddChar *
      FearlessUniversalFourier.disk (FearlessSquarefreeAnalytic.W 2605) (Function.Periodic.qParam 1 z) := by
  unfold twistForm
  have hq : ‖Function.Periodic.qParam 1 z‖<1 := by
    rw [Function.Periodic.norm_qParam,div_one]
    exact Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  rw [←actual_E2605_fourier_equals_Gauss_twisted_E32 _ hq]
  apply Finset.sum_congr rfl
  intro r hr
  change χ2605 r * f32 (z+(r.val:ℂ)/((2605:ℕ):ℂ)) = _
  have him : 0 < (z+(r.val:ℂ)/((2605:ℕ):ℂ)).im := by
    simpa only [Complex.add_im,Complex.div_im,Complex.natCast_im,zero_mul,mul_zero,sub_zero,zero_div,add_zero] using hz
  rw [f32_disk _ him]
  congr 2
  exact q_shift z r

theorem native_transform (a b c d:ℤ) (hdet:a*d-b*c=1) (hc:(217152800:ℤ)∣c)
    (z:ℂ) (hz:0<z.im) (hgz:0<(((a:ℂ)*z+b)/((c:ℂ)*z+d)).im) :
    FearlessUniversalFourier.disk (FearlessSquarefreeAnalytic.W 2605)
      (Function.Periodic.qParam 1 (((a:ℂ)*z+b)/((c:ℂ)*z+d))) =
    ((c:ℂ)*z+d)^2*FearlessUniversalFourier.disk (FearlessSquarefreeAnalytic.W 2605)
      (Function.Periodic.qParam 1 z) := by
  have h:=twist_modular 2605 χ2605 actual_twist_character_square_one a b c d hdet (by exact hc) z hz
  rw [exact_twist _ hgz,exact_twist _ hz] at h
  apply mul_left_cancel₀ actual_E2605_gauss_sum_ne_zero
  calc
    _ = _ := h
    _ = _ := by ring

#print axioms f32_disk
#print axioms exact_twist
#print axioms native_transform
end
end BSDTwist
