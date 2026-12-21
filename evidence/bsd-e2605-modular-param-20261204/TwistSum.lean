import TwistLaw
namespace BSDTwist
open Complex DirichletCharacter GPT6HardGZK
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000

variable (m:ℕ) [NeZero m]
def twistForm (χ:DirichletCharacter ℂ m) (z:ℂ) :=
  ∑ r:ZMod m,χ r*f32 (z+(r.val:ℂ)/(m:ℂ))

theorem shift_reduce (s:ℤ) (z:ℂ) :
    f32 (z+(s:ℂ)/(m:ℂ))=f32 (z+((s:ZMod m).val:ℂ)/(m:ℂ)) := by
  have he:((s:ZMod m).val:ℤ)=s%(m:ℤ) := ZMod.val_intCast s
  have h : s = ((s:ZMod m).val:ℤ)+(m:ℤ)*(s/(m:ℤ)) := by rw [he]; exact (Int.emod_add_mul_ediv s (m:ℤ)).symm
  have hc : (s:ℂ)=((s:ZMod m).val:ℂ)+(m:ℂ)*((s/(m:ℤ):ℤ):ℂ) := by exact_mod_cast h
  have hm:(m:ℂ)≠0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  rw [hc,add_div,mul_comm (m:ℂ),mul_div_cancel_right₀ _ hm,←add_assoc,f32_int_period]

theorem twist_modular (χ:DirichletCharacter ℂ m) (hχ:χ^2=1)
    (a b c d:ℤ) (hdet:a*d-b*c=1) (hc:(32*(m:ℤ)^2)∣c)
    (z:ℂ) (hz:0<z.im) :
    twistForm m χ (((a:ℂ)*z+b)/((c:ℂ)*z+d)) =
      ((c:ℂ)*z+d)^2*twistForm m χ z := by
  obtain ⟨t,ht⟩:=hc
  subst c
  have had:(a:ZMod m)*(d:ZMod m)=1 := by
    have hh := congrArg (fun x:ℤ=>(x:ZMod m)) hdet
    push_cast at hh
    simpa using hh
  let e : Equiv.Perm (ZMod m) :=
    { toFun := fun r=>r*(d:ZMod m)^2
      invFun := fun r=>r*(a:ZMod m)^2
      left_inv := by
        intro r
        change r*(d:ZMod m)^2*(a:ZMod m)^2=r
        rw [mul_assoc,←mul_pow,mul_comm (d:ZMod m) (a:ZMod m),had,one_pow,mul_one]
      right_inv := by
        intro r
        change r*(a:ZMod m)^2*(d:ZMod m)^2=r
        rw [mul_assoc,←mul_pow,had,one_pow,mul_one] }
  have hu : IsUnit (d:ZMod m) := ⟨Units.mkOfMulEqOne (d:ZMod m) (a:ZMod m) (by rwa [mul_comm]),rfl⟩
  have hcd:χ (d:ZMod m)^2=1 := by
    rw [←MulChar.pow_apply' _ (by decide:(2:ℕ)≠0),hχ,MulChar.one_apply hu]
  unfold twistForm
  rw [Finset.mul_sum]
  apply Fintype.sum_equiv e
  intro r
  have hm:(m:ℤ)≠0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have he : (((r.val:ℤ)*d^2:ℤ):ZMod m)=e r := by
    change (((r.val:ℤ)*d^2:ℤ):ZMod m)=r*(d:ZMod m)^2
    push_cast
    rw [ZMod.natCast_zmod_val]
  have hchar:χ (e r)=χ r := by
    change χ (r*(d:ZMod m)^2)=χ r
    rw [map_mul,map_pow,hcd,mul_one]
  rw [hchar]
  have hh:=twist_term (m:ℤ) hm a b t d (r.val:ℤ) hdet z hz
  push_cast at hh
  push_cast
  rw [hh]
  have hshift:=shift_reduce m ((r.val:ℤ)*d^2) z
  rw [he] at hshift
  push_cast at hshift
  rw [hshift]
  ring

#print axioms shift_reduce
#print axioms twist_modular
end
end BSDTwist
