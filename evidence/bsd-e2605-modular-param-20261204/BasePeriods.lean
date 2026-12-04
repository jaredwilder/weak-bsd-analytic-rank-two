import GaussianPeriods
namespace BSDTwist
open Complex
noncomputable section
set_option maxHeartbeats 8000000
def J (z:ℂ) := G (4*z)
theorem J_deriv (z:ℂ) (hz:0<z.im) : HasDerivAt J (4*f32 z) z := by
  have hp : 0 < (4*z).im := by simp; linarith
  have H := (G_deriv _ hp).comp z ((hasDerivAt_id z).const_mul 4)
  rw [←f32_eq_g2,mul_one,mul_comm (f32 z) 4] at H
  exact H
theorem J_period_int (z:ℂ) (hz:0<z.im) (k:ℤ) : J (z+k)=J z := by
  unfold J
  rw [show 4*(z+k)=4*z+((4*k:ℤ):ℂ) by push_cast; ring,G_add_int _ (by simp; linarith) _,zpow_mul]
  have hi : I^(4:ℤ)=1 := by norm_num [Complex.I_pow_four]
  rw [hi,one_zpow,one_mul]
theorem J_period (a b c d:ℤ) (hd:a*d-b*c=1) (hc:32∣c)
    (z:ℂ) (hz:0<z.im) : GP (J ((a*z+b)/(c*z+d))-J z) := by
  obtain ⟨k,rfl⟩:=hc
  obtain ⟨q,hq,H⟩:=A_lawG_all _ a (4*b) (4*k) d (by linear_combination hd) le_rfl
  have h := H (4*z) (by simp; linarith)
  have he : 4*((a*z+b)/(((32*k:ℤ):ℂ)*z+d)) =
      ((a:ℂ)*(4*z)+((4*b:ℤ):ℂ))/(((2*(4*k):ℤ):ℂ)*(4*z)+d) := by
    rw [mul_div_assoc']
    congr 1 <;> push_cast <;> ring
  have hi : I^(a*(4*b-4*k))=1 := by
    rw [show a*(4*b-4*k)=4*(a*(b-k)) by ring,zpow_mul]
    norm_num [Complex.I_pow_four]
  rw [hi,one_mul,←he] at h
  unfold J
  rw [h,add_sub_cancel_left]
  exact hq
theorem J_shift_reduce (m:ℕ) [NeZero m] (s:ℤ) (z:ℂ) (hz:0<z.im) :
    J (z+(s:ℂ)/(m:ℂ))=J (z+((s:ZMod m).val:ℂ)/(m:ℂ)) := by
  have he:((s:ZMod m).val:ℤ)=s%(m:ℤ) := ZMod.val_intCast s
  have h : s = ((s:ZMod m).val:ℤ)+(m:ℤ)*(s/(m:ℤ)) := by rw [he]; exact (Int.emod_add_mul_ediv s (m:ℤ)).symm
  have hc : (s:ℂ)=((s:ZMod m).val:ℂ)+(m:ℂ)*((s/(m:ℤ):ℤ):ℂ) := by exact_mod_cast h
  have hm:(m:ℂ)≠0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  rw [hc,add_div,mul_comm (m:ℂ),mul_div_cancel_right₀ _ hm,←add_assoc,J_period_int]
  simpa only [Complex.add_im,Complex.div_im,Complex.natCast_im,zero_mul,mul_zero,sub_zero,zero_div,add_zero] using hz
#print axioms J_deriv
#print axioms J_period
#print axioms J_shift_reduce
end
end BSDTwist
