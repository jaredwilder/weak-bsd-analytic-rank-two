import E34Central
open Complex E34ManinCertificate
namespace E34Fricke
def chi (a : Fin 136) : ℤ := quadraticCharacter136 a.val
def p (a : Fin 136) : Fin 136 := ![0,135,2,45,4,27,6,97,8,15,10,37,12,115,14,9,16,17,18,93,20,123,22,65,24,87,26,5,28,75,30,57,32,103,34,101,36,11,38,129,40,63,42,117,44,3,46,81,48,111,50,51,52,59,54,89,56,31,58,53,60,107,62,41,64,23,66,69,68,67,70,113,72,95,74,29,76,83,78,105,80,47,82,77,84,85,86,25,88,55,90,133,92,19,94,73,96,7,98,125,100,35,102,33,104,79,106,61,108,131,110,49,112,71,114,13,116,43,118,119,120,127,122,21,124,99,126,121,128,39,130,109,132,91,134,1] a
def d (a : Fin 136) : ℤ := -(p a).val
def b (a : Fin 136) : ℤ := ((a.val : ℤ) * d a - 1) / 136
theorem p_inv : Function.Involutive p := by
  change ∀ a : Fin 136, p (p a) = a
  decide +kernel
theorem chi_p (a : Fin 136) : chi (p a) = chi a := by
  have h : ∀ a : Fin 136, chi (p a) = chi a := by decide +kernel
  exact h a
theorem cert : ∀ a : Fin 136, chi a ≠ 0 →
    (a.val : ℤ) * d a - b a * 136 = 1 ∧
    ((a.val : ℤ) * (4 * b a - 17)) % 4 = ((p a).val : ℤ) % 4 := by decide +kernel
def pe : Equiv.Perm (Fin 136) := ⟨p,p,p_inv,p_inv⟩
theorem transform (a B D : ℤ) (hd : a * D - B * 136 = 1) (w : ℂ) (hw : 0 < w.im) :
    f32 ((a * w + B) / (136 * w + D)) =
       I ^ (a * (4 * B - 17)) * (136 * w + D)^2 * f32 w := by
  have hL := lawG_all _ a (4*B) 17 D (by linear_combination hd) le_rfl
  have hw4 : 0 < (4*w).im := by simp; linarith
  have H := hL (4*w) hw4
  have e : (4 : ℂ) * ((a*w+B)/(136*w+D)) =
      ((a:ℂ)*(4*w)+((4*B:ℤ):ℂ))/(((2*(17:ℤ):ℤ):ℂ)*(4*w)+D) := by
    push_cast
    rw [show (34:ℂ)*(4*w)+D = 136*w+D by ring, mul_div_assoc']
    congr 1
    ring
  rw [f32_eq_g2,e,H,← f32_eq_g2 w]
  push_cast
  ring
theorem term (a : Fin 136) (ha : chi a ≠ 0) (z : ℂ) (hz : 0 < z.im) :
    f32 (-1/(136^2*z)+(a.val:ℂ)/136) =
    I^((p a).val:ℤ)*(136*z)^2*f32 (z+((p a).val:ℂ)/136) := by
  have hd := (cert a ha).1
  have h := transform a.val (b a) (d a) hd (z+((p a).val:ℂ)/136) (by simpa using hz)
  have hz0 : z ≠ 0 := by intro h; subst z; simp at hz
  have hden : 136*(z+((p a).val:ℂ)/136)+(d a:ℂ) = 136*z := by unfold d; push_cast; ring
  have hdC : (a.val:ℂ)*(d a:ℂ)-(b a:ℂ)*136=1 := by exact_mod_cast hd
  have hnum : ((a.val:ℂ)*(z+((p a).val:ℂ)/136)+(b a:ℂ))/(136*z) =
      -1/(136^2*z)+(a.val:ℂ)/136 := by
    have hd' : (a.val:ℂ)*((p a).val:ℂ)+(b a:ℂ)*136 = -1 := by
      unfold d at hdC
      push_cast at hdC
      linear_combination -hdC
    field_simp
    linear_combination hd'
  push_cast at h
  rw [hden,hnum] at h
  rw [FearlessEvenFE.Ipow_mod4 _, (cert a ha).2, ← FearlessEvenFE.Ipow_mod4] at h
  exact h
#print axioms term
noncomputable def W (z : ℂ) : ℂ := ∑ a : Fin 136, (chi a:ℂ) * f32 (z+(a.val:ℂ)/136)
noncomputable def V (z : ℂ) : ℂ := ∑ a : Fin 136, (chi a:ℂ) * I^(a.val:ℤ) * f32 (z+(a.val:ℂ)/136)
theorem W_transform (z : ℂ) (hz : 0 < z.im) :
    W (-1/(136^2*z)) = (136*z)^2 * V z := by
  unfold W V
  rw [Finset.mul_sum]
  apply Fintype.sum_equiv pe
  intro a
  change (chi a:ℂ)*f32 (-1/(136^2*z)+(a.val:ℂ)/136) =
    (136*z)^2*((chi (p a):ℂ)*I^((p a).val:ℤ)*f32 (z+((p a).val:ℂ)/136))
  rw [chi_p]
  by_cases ha : chi a = 0
  · simp [ha]
  · rw [term a ha z hz]
    ring
def q (a : Fin 136) : Fin 136 := ⟨(a.val+34)%136, by omega⟩
def qi (a : Fin 136) : Fin 136 := ⟨(a.val+102)%136, by omega⟩
def qe : Equiv.Perm (Fin 136) := ⟨q,qi,by intro a; apply Fin.ext; simp [q,qi]; omega,by intro a; apply Fin.ext; simp [q,qi]; omega⟩
def sgn (a : Fin 136) : ℤ := if a.val%4=1 then -1 else 1
theorem chi_q : ∀ a : Fin 136, chi (q a) = sgn a * chi a := by decide +kernel
theorem chi_odd : ∀ a : Fin 136, chi a ≠ 0 → a.val%4=1 ∨ a.val%4=3 := by decide +kernel
theorem f32_period (z : ℂ) : f32 (z+1) = f32 z := by
  rw [f32_eq_g2,show (4:ℂ)*(z+1)=4*z+((4:ℤ):ℂ) by push_cast; ring,g2_add_int,← f32_eq_g2]
  norm_num [Complex.I_pow_four]
theorem shift (a : Fin 136) (z : ℂ) :
    f32 (z+((q a).val:ℂ)/136) = I*f32 (z+(a.val:ℂ)/136) := by
  have he : (q a).val = (a.val+34)%136 := rfl
  by_cases h : a.val+34 < 136
  · rw [he,Nat.mod_eq_of_lt h]
    push_cast
    rw [show z+((a.val:ℂ)+34)/136 = (z+(a.val:ℂ)/136)+1/4 by ring,f32_quarter]
  · have hh : (a.val+34)%136 = a.val+34-136 := by omega
    rw [he,hh,Nat.cast_sub (by omega)]
    push_cast
    have H := f32_period (z+((a.val:ℂ)+34-136)/136)
    rw [show z+((a.val:ℂ)+34-136)/136+1 = (z+(a.val:ℂ)/136)+1/4 by ring, f32_quarter] at H
    exact H.symm
theorem V_neg (z : ℂ) : V z = - W z := by
  unfold V W
  rw [← Finset.sum_neg_distrib]
  apply Fintype.sum_equiv qe
  intro a
  change (chi a:ℂ)*I^(a.val:ℤ)*f32 (z+(a.val:ℂ)/136) =
    -((chi (q a):ℂ)*f32 (z+((q a).val:ℂ)/136))
  rw [chi_q,shift]
  by_cases ha : chi a = 0
  · simp [ha]
  · have hh := chi_odd a ha
    rw [FearlessEvenFE.Ipow_mod4]
    rcases hh with hh | hh
    · have h : (a.val:ℤ)%4=1 := by exact_mod_cast hh
      rw [h]
      simp [sgn,hh] <;> ring
    · have h : (a.val:ℤ)%4=3 := by exact_mod_cast hh
      rw [h]
      have hI : I^(3:ℤ) = -I := by rw [show (3:ℤ)=((3:ℕ):ℤ) by rfl,zpow_natCast]; calc
        I^3 = I^2*I := by ring
        _ = -I := by rw [I_sq]; ring
      rw [hI]
      simp [sgn,hh] <;> ring
theorem W_fricke (z : ℂ) (hz : 0 < z.im) :
    W (-1/(136^2*z)) = -(136*z)^2 * W z := by
  rw [W_transform z hz,V_neg]
  ring
#print axioms W_fricke
open E34ComplexPeriod FearlessUniversalMellin
theorem W_ray (t : ℝ) (ht : 0 < t) :
    W (I*t) = gaussSum actualQuadraticCharacter136 ZMod.stdAddChar *
      heat (FearlessSquarefreeCoeff.EnQ 34) (2*Real.pi) t := by
  rw [E34Central.actual_heat_eq_ray]
  rw [L41.twist_ray136 B257.linkE32 L41.f32 B257.f32_coeff_eq_E32 t ht]
  unfold W chi
  rw [Fin.sum_univ_eq_sum_range (fun a : ℕ => (quadraticCharacter136 a:ℂ)*f32 (I*t+(a:ℂ)/136)) 136]
  apply Finset.sum_congr rfl
  intro a ha
  have ha' : a < 136 := Finset.mem_range.mp ha
  rw [actualQuadraticCharacter136_correct,ZMod.val_natCast_of_lt ha']
  congr 1
  change f32 (I*t+(a:ℂ)/136) = f32 (((((a:ℝ)/136):ℝ):ℂ)+I*t)
  push_cast
  ring
theorem native_heat_fricke (t : ℝ) (ht : 0 < t) :
    heat (FearlessSquarefreeCoeff.EnQ 34) (2*Real.pi) (1/(136^2*t)) =
      (136^2*(t:ℂ)^2)*heat (FearlessSquarefreeCoeff.EnQ 34) (2*Real.pi) t := by
  have H := W_fricke (I*t) (by simpa using ht)
  have he : -1/(136^2*(I*(t:ℂ))) = I*((1/(136^2*t):ℝ):ℂ) := by
    push_cast
    field_simp [I_ne_zero,ne_of_gt ht]
    linear_combination -I_sq
  rw [he,W_ray _ (by positivity),W_ray _ ht] at H
  have hi : -(136*(I*(t:ℂ)))^2 = 136^2*(t:ℂ)^2 := by
    calc
      -(136*(I*(t:ℂ)))^2 = -(136^2*(t:ℂ)^2)*I^2 := by ring
      _ = _ := by rw [I_sq]; ring
  rw [hi] at H
  apply mul_left_cancel₀ actualQuadraticCharacter136_gauss_nonzero
  calc
    _ = _ := H
    _ = _ := by ring
#print axioms W_ray
#print axioms native_heat_fricke
open E34Local2 MeasureTheory Set
noncomputable def F (t : ℝ) := heat (FearlessSquarefreeCoeff.EnQ 34) (2*Real.pi) (t/136)
theorem F_inv (t : ℝ) (ht : 0 < t) : F t⁻¹ = (t:ℂ)^2 * F t := by
  unfold F
  have H := native_heat_fricke (t/136) (by positivity)
  have he : 1 / (136^2*(t/136)) = t⁻¹/136 := by field_simp [ne_of_gt ht]
  rw [he] at H
  push_cast at H
  convert H using 1 <;> ring
theorem completed_FE (s : ℂ) : mellin F s = mellin F (2-s) := by
  have H : mellin (fun t => F t⁻¹) (-s) = mellin (fun t => (t:ℂ)^(2:ℂ) • F t) (-s) := by
    unfold mellin
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    dsimp only
    rw [F_inv t ht,show (2:ℂ)=((2:ℕ):ℂ) by norm_num,cpow_natCast]
    rfl
  rw [mellin_comp_inv,neg_neg,mellin_cpow_smul,add_comm (-s) 2] at H
  exact H
theorem completed_entire : Differentiable ℂ (mellin F) := by
  have h : mellin F = fun s => ((1/136:ℝ):ℂ)^(-s) * mellin (heat (FearlessSquarefreeCoeff.EnQ 34) (2*Real.pi)) s := by
    funext s
    unfold F
    simp_rw [div_eq_mul_inv]
    simpa [smul_eq_mul] using mellin_comp_mul_right (heat (FearlessSquarefreeCoeff.EnQ 34) (2*Real.pi)) s (a := (136:ℝ)⁻¹) (by positivity)
  rw [h]
  exact ((differentiable_id.neg.const_cpow (Or.inl (by norm_num)))).mul true_E34_actual_HasseWeil_heat_Mellin_entire
theorem completed_deriv_zero : deriv (mellin F) 1 = 0 := by
  have h := (completed_entire 1).hasDerivAt
  have hinner : HasDerivAt (fun s : ℂ => 2-s) (-1) 1 := by simpa using (hasDerivAt_id (1:ℂ)).const_sub 2
  have houter : HasDerivAt (mellin F) (deriv (mellin F) 1) ((fun s : ℂ => 2-s) 1) := by
    change HasDerivAt (mellin F) (deriv (mellin F) 1) (2-1)
    rw [show (2:ℂ)-1=1 by norm_num]
    exact h
  have hc := houter.comp 1 hinner
  have hfun : (fun s : ℂ => mellin F (2-s)) = mellin F := by funext s; exact (completed_FE s).symm
  have hc' : HasDerivAt (fun s : ℂ => mellin F (2-s)) (deriv (mellin F) 1 * (-1)) 1 := by
    exact hc
  rw [hfun] at hc'
  have he := hc'.deriv
  linear_combination he / 2
#print axioms completed_FE
#print axioms completed_deriv_zero
end E34Fricke
