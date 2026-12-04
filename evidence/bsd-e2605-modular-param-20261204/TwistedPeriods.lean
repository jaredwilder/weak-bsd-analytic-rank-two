import BasePeriods
namespace BSDTwist
open Complex DirichletCharacter GPT6HardGZK
noncomputable section
set_option maxHeartbeats 8000000
theorem J_twist_term (m:ℤ) (hm:m≠0) (a b t d r:ℤ)
    (hdet:a*d-b*(32*m^2*t)=1) (z:ℂ) (hz:0<z.im) :
    GP (J (((a:ℂ)*z+b)/(((32*m^2*t:ℤ):ℂ)*z+d)+(r:ℂ)/m) - J (z+((r*d^2:ℤ):ℂ)/m)) := by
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
  have hh:=J_period A B c D hd hC w hw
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

theorem gp_int_mul (k:ℤ) {x:ℂ} (hx:GP x) : GP ((k:ℂ)*x) := by
  obtain ⟨a,b,rfl⟩:=hx
  exact ⟨k*a,k*b,by push_cast; ring⟩
theorem gp_sum {α:Type*} (s:Finset α) (f:α→ℂ) (h:∀ a∈s, GP (f a)) : GP (∑ a∈s,f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using gp_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact gp_add (h a (Finset.mem_insert_self _ _)) (ih (fun b hb=>h b (Finset.mem_insert_of_mem hb)))
def U (z:ℂ) : ℂ := ∑ r:ZMod 2605, χ2605 r*J (z+(r.val:ℂ)/((2605:ℕ):ℂ))
theorem U_period (a b c d:ℤ) (hdet:a*d-b*c=1) (hc:(217152800:ℤ)∣c)
    (z:ℂ) (hz:0<z.im) : GP (U (((a:ℂ)*z+b)/((c:ℂ)*z+d))-U z) := by
  obtain ⟨t,ht⟩:=hc
  subst c
  have hdet' : a*d-b*(32*(2605:ℤ)^2*t)=1 := by convert hdet using 1 <;> ring
  have had:(a:ZMod 2605)*(d:ZMod 2605)=1 := by
    have hh := congrArg (fun x:ℤ=>(x:ZMod 2605)) hdet'
    push_cast at hh
    have hzero : (217152800:ZMod 2605)=0 := by decide
    simpa [hzero] using hh
  let e : Equiv.Perm (ZMod 2605) :=
    { toFun := fun r=>r*(d:ZMod 2605)^2
      invFun := fun r=>r*(a:ZMod 2605)^2
      left_inv := by
        intro r
        change r*(d:ZMod 2605)^2*(a:ZMod 2605)^2=r
        rw [mul_assoc,←mul_pow,mul_comm (d:ZMod 2605) (a:ZMod 2605),had,one_pow,mul_one]
      right_inv := by
        intro r
        change r*(a:ZMod 2605)^2*(d:ZMod 2605)^2=r
        rw [mul_assoc,←mul_pow,had,one_pow,mul_one] }
  have hu : IsUnit (d:ZMod 2605) := ⟨Units.mkOfMulEqOne (d:ZMod 2605) (a:ZMod 2605) (by rwa [mul_comm]),rfl⟩
  have hcd:χ2605 (d:ZMod 2605)^2=1 := by
    rw [←MulChar.pow_apply' _ (by decide:(2:ℕ)≠0),actual_twist_character_square_one,MulChar.one_apply hu]
  have hre : U z = ∑ r:ZMod 2605, χ2605 (e r)*J (z+((e r).val:ℂ)/((2605:ℕ):ℂ)) := by
    unfold U
    exact Fintype.sum_equiv e.symm _ _ (by intro r; simp)
  rw [hre]
  unfold U
  rw [←Finset.sum_sub_distrib]
  apply gp_sum
  intro r hr
  have he : (((r.val:ℤ)*d^2:ℤ):ZMod 2605)=e r := by
    change (((r.val:ℤ)*d^2:ℤ):ZMod 2605)=r*(d:ZMod 2605)^2
    push_cast
    rw [ZMod.natCast_zmod_val]
  have hchar:χ2605 (e r)=χ2605 r := by
    change χ2605 (r*(d:ZMod 2605)^2)=χ2605 r
    rw [map_mul,map_pow,hcd,mul_one]
  rw [hchar,←mul_sub]
  have H:=J_twist_term 2605 (by norm_num) a b t d (r.val:ℤ) hdet' z hz
  have hs:=J_shift_reduce 2605 ((r.val:ℤ)*d^2) z hz
  rw [he] at hs
  push_cast at H hs
  rw [hs] at H
  have hχ : χ2605 r = (jacobiSym (r.val:ℤ) 2605:ℂ) := by
    have h := chi2605_eq_jacobi_all_integers (r.val:ℤ)
    push_cast at h
    simpa only [ZMod.natCast_zmod_val] using h
  rw [hχ]
  apply gp_int_mul
  convert H using 1 <;> norm_num <;> ring
#print axioms U_period
end
end BSDTwist
