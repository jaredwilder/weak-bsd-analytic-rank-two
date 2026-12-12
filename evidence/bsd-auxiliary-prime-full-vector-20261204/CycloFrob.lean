import ResidueLocal
namespace BSDCyclo
open NumberField Polynomial
open scoped NumberField Pointwise
set_option maxHeartbeats 1500000
variable {L : Type*} [Field L] [Algebra ℚ L] [IsGalois ℚ L] [IsAlgClosed L]

theorem root4_integral (z:L) (hz:z^2 = -1) : IsIntegral ℤ z := by
  refine ⟨X^2+C (1:ℤ),monic_X_pow_add (lt_of_le_of_lt degree_C_le (by norm_num)),?_⟩
  simp [hz]

theorem root3_integral (z:L) (hz:z^2+z+1=0) : IsIntegral ℤ z := by
  refine ⟨X^2+(X+C (1:ℤ)),monic_X_pow_add (lt_of_le_of_lt (degree_add_le _ _) (by simp)),?_⟩
  simpa [add_assoc] using hz

theorem cast_nonzero (p : ℕ) [Fact p.Prime] (P : Ideal (𝓞 L)) [P.IsPrime]
    (hu:P.under ℤ = Ideal.span {(p:ℤ)}) (n:ℕ) (hn:0<n) (hlt:n<p) :
    (n:𝓞 L ⧸ P) ≠ 0 := by
  letI : CharP (𝓞 L ⧸ P) p := BSDAbsolute.residue_charP P p hu
  intro h
  exact (not_le_of_gt hlt) (Nat.le_of_dvd hn ((CharP.cast_eq_zero_iff _ p n).mp h))

theorem frob_root4 (p:ℕ) [Fact p.Prime] (hp:3<p) (P:Ideal (𝓞 L)) [P.IsPrime]
    (hu:P.under ℤ=Ideal.span {(p:ℤ)}) (g:L ≃ₐ[ℚ] L) (hf:IsArithFrobAt ℤ g P)
    (z:L) (hz:z^2= -1) (hg:g z= -z) : p%4=3 := by
  let w:𝓞 L := ⟨z,root4_integral z hz⟩
  have hw:w^2= -1 := by
    apply RingOfIntegers.ext
    simp only [RingOfIntegers.coe_eq_algebraMap,map_pow,map_neg,map_one]
    exact hz
  have hgw:g • w = -w := by
    apply RingOfIntegers.ext
    exact hg
  let t:=Ideal.Quotient.mk P w
  have ht:t^2= -1 := by
    dsimp [t]
    rw [←map_pow,hw,map_neg,map_one]
  have ht0:t≠0 := by
    intro h
    rw [h,zero_pow (by decide : (2:ℕ)≠0)] at ht
    exact one_ne_zero (neg_eq_zero.mp ht.symm)
  have ht4:t^4=1 := by rw [show (4:ℕ)=2*2 by decide,pow_mul,ht]; ring
  have h := BSDAbsolute.residue_frob_power P p hu g hf w
  rw [hgw,map_neg] at h
  change -t=t^p at h
  obtain ⟨j,hj⟩ := (Fact.out:p.Prime).odd_of_ne_two (by omega)
  have ho : p%2=1 := by omega
  by_contra hn
  have hm:p%4=1 := by omega
  have he:p=4*(p/4)+1 := by omega
  have htp:t^p=t := by
    rw [he,pow_add,pow_mul,ht4,one_pow,pow_one,one_mul]
  have hz':(2:𝓞 L ⧸ P)*t=0 := by
    have hh := h.trans htp
    linear_combination -hh
  exact ht0 ((mul_eq_zero.mp hz').resolve_left (by exact_mod_cast cast_nonzero p P hu 2 (by decide) (by omega)))

theorem frob_root3 (p:ℕ) [Fact p.Prime] (hp:3<p) (P:Ideal (𝓞 L)) [P.IsPrime]
    (hu:P.under ℤ=Ideal.span {(p:ℤ)}) (g:L ≃ₐ[ℚ] L) (hf:IsArithFrobAt ℤ g P)
    (z:L) (hz:z^2+z+1=0) (hg:g z=z^2) : p%3=2 := by
  let w:𝓞 L := ⟨z,root3_integral z hz⟩
  have hw:w^2+w+1=0 := by
    apply RingOfIntegers.ext
    simp only [RingOfIntegers.coe_eq_algebraMap,map_pow,map_add,map_one,map_zero]
    exact hz
  have hgw:g • w = w^2 := by
    apply RingOfIntegers.ext
    simp only [RingOfIntegers.coe_eq_algebraMap,map_pow]
    exact hg
  let t:=Ideal.Quotient.mk P w
  have ht:t^2+t+1=0 := by
    have h := congrArg (Ideal.Quotient.mk P) hw
    simpa only [map_pow,map_add,map_one,map_zero] using h
  have ht3:t^3=1 := by linear_combination (t-1)*ht
  have ht0:t≠0 := by
    intro h
    rw [h,zero_pow (by decide : (3:ℕ)≠0)] at ht3
    exact zero_ne_one ht3
  have ht1:t≠1 := by
    intro h
    rw [h] at ht
    norm_num at ht
    exact (cast_nonzero p P hu 3 (by decide) hp) (by exact_mod_cast ht)
  have h := BSDAbsolute.residue_frob_power P p hu g hf w
  rw [hgw,map_pow] at h
  change t^2=t^p at h
  have hmod:p%3≠0 := by
    intro hm
    have hd:3∣p := Nat.dvd_of_mod_eq_zero hm
    rcases (Nat.dvd_prime (Fact.out:p.Prime)).mp hd with hh|hh <;> omega
  by_contra hn
  have hm:p%3=1 := by omega
  have he:p=3*(p/3)+1 := by omega
  have htp:t^p=t := by rw [he,pow_add,pow_mul,ht3,one_pow,pow_one,one_mul]
  have hh:t*(t-1)=0 := by linear_combination h.trans htp
  exact ht1 (sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left ht0))

#print axioms frob_root4
#print axioms frob_root3
end BSDCyclo
