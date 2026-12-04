import FrozenR2Fam
import E2605ActualFourier
namespace BSDTwist
open Complex DirichletCharacter GPT6HardGZK
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000

theorem f32_int_period (z:ℂ) (k:ℤ) : f32 (z+k)=f32 z := by
  rw [f32_eq_g2,show (4:ℂ)*(z+k)=4*z+((4*k:ℤ):ℂ) by push_cast; ring,g2_add_int,←f32_eq_g2]
  rw [zpow_mul]
  have hi : I^(4:ℤ)=1 := by norm_num [Complex.I_pow_four]
  rw [hi,one_zpow,one_mul]

theorem twist_term (m:ℤ) (hm:m≠0) (a b t d r:ℤ)
    (hdet:a*d-b*(32*m^2*t)=1) (z:ℂ) (hz:0<z.im) :
    f32 (((a:ℂ)*z+b)/(((32*m^2*t:ℤ):ℂ)*z+d)+(r:ℂ)/m) =
      ((((32*m^2*t:ℤ):ℂ)*z+d)^2) * f32 (z+((r*d^2:ℤ):ℂ)/m) := by
  let c:ℤ := 32*m^2*t
  let A:ℤ := a+r*32*m*t
  let D:ℤ := d-32*m*t*(r*d^2)
  let B:ℤ := b-r*d*b*32*m*t-r^2*32*t*d^2
  have hd:A*D-B*c=1 := by
    dsimp [A,D,B,c]
    linear_combination (1-r*32*m*t*d)*hdet
  have hC:32∣c := ⟨m^2*t,by unfold c;ring⟩
  let w:ℂ := z+((r*d^2:ℤ):ℂ)/m
  have hw:0<w.im := by
    dsimp [w]
    have h : (((r*d^2:ℤ):ℂ)/(m:ℂ)).im=0 := by simp only [Complex.div_im,Complex.intCast_im,zero_mul,mul_zero,sub_zero,zero_div]
    rw [h,add_zero]
    exact hz
  have hh:=f32_Gamma0_32 A B c D hd hC w hw
  have hden : (c:ℂ)*w+D=(c:ℂ)*z+d := by
    dsimp [c,w,D]; push_cast; field_simp; ring
  have hdC : (a:ℂ)*d-(b:ℂ)*(c:ℂ)=1 := by exact_mod_cast hdet
  have hden0 : (c:ℂ)*z+d≠0 := by
    intro he
    have him:=congrArg Complex.im he
    simp [Complex.mul_im] at him
    have hc0:c=0 := him.resolve_right (ne_of_gt hz)
    rw [hc0,Int.cast_zero,zero_mul,zero_add] at he
    rw [hc0,Int.cast_zero,mul_zero,sub_zero,he,mul_zero] at hdC
    exact zero_ne_one hdC
  have hnum : ((A:ℂ)*w+B)/((c:ℂ)*z+d) =
      ((a:ℂ)*z+b)/((c:ℂ)*z+d)+(r:ℂ)/m := by
    have hhnum : (A:ℂ)*w+B = (a:ℂ)*z+b+((r:ℂ)/m)*((c:ℂ)*z+d) := by
      dsimp [A,B,c,w] at ⊢
      push_cast
      have hdetC : (a:ℂ)*d-(b:ℂ)*(32*(m:ℂ)^2*t)=1 := by exact_mod_cast hdet
      field_simp
      linear_combination (r:ℂ)*(d:ℂ)*hdetC
    rw [hhnum,add_div,mul_div_cancel_right₀ _ hden0]
  rw [hden,hnum] at hh
  exact hh

#print axioms f32_int_period
#print axioms twist_term
end
end BSDTwist
