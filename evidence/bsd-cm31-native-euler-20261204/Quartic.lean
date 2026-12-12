import PureGauss
namespace BSDPure
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 3000000
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] (a b : F)
variable [Fact (∀ r:F,r^2 ≠ a+b*r)] [Fintype (K a b)]

theorem card_quad : Fintype.card (K a b) = (Fintype.card F)^2 := by
  rw [Fintype.card_congr (QuadraticAlgebra.equivProd a b),Fintype.card_prod,pow_two]

theorem exists_generator_nat (L:Type*) [Field L] [Fintype L] :
    ∃ g:Lˣ, orderOf g=Fintype.card L-1 ∧ ∀ x:Lˣ,∃ n:ℕ,g^n=x := by
  classical
  obtain ⟨g,hg⟩:=IsCyclic.exists_generator (α:=Lˣ)
  refine ⟨g,?_,?_⟩
  · rw [orderOf_eq_card_of_forall_mem_zpowers hg,Nat.card_eq_fintype_card,Fintype.card_units]
  · intro x
    exact (mem_powers_iff_mem_zpowers.mpr (hg x))

theorem base_fourth_power (h4:4 ∣ Fintype.card F+1) (x:F) (hx:x≠0) :
    ∃ z:K a b,z^4=(⟨x,0⟩:K a b) := by
  let f : F→+* K a b := algebraMap F (K a b)
  have hfx : f x ≠ 0 := (map_ne_zero f).mpr hx
  let u := Units.mk0 (f x) hfx
  obtain ⟨g,hg,hgen⟩ := exists_generator_nat (K a b)
  obtain ⟨n,hn⟩ := hgen u
  have hpow : u^(Fintype.card F-1)=1 := by
    apply Units.ext
    change (f x)^(Fintype.card F-1)=1
    rw [←map_pow,FiniteField.pow_card_sub_one_eq_one x hx,map_one]
  rw [←hn,←pow_mul] at hpow
  have hd := orderOf_dvd_of_pow_eq_one hpow
  rw [hg,card_quad a b,show (Fintype.card F)^2-1=(Fintype.card F-1)*(Fintype.card F+1) by
    have hc:=Fintype.one_lt_card (α:=F)
    rw [pow_two,Nat.sub_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one]
    omega] at hd
  rw [mul_comm n] at hd
  have hn' := Nat.dvd_of_mul_dvd_mul_left (Nat.sub_pos_of_lt (Fintype.one_lt_card (α:=F))) hd
  obtain ⟨m,hm⟩:=h4.trans hn'
  refine ⟨(g:K a b)^m,?_⟩
  rw [←pow_mul,mul_comm m 4,←hm,←Units.val_pow_eq_pow_val,hn]
  rfl

theorem quartic_trivial_base (χ:MulChar (K a b) ℂ) (hχ:χ^4=1)
    (h4:4 ∣ Fintype.card F+1) :
    ∀ x:F,x≠0→χ (⟨x,0⟩:K a b)=1 := by
  intro x hx
  obtain ⟨z,hz⟩:=base_fourth_power a b h4 x hx
  have hz0:z≠0 := by
    intro he
    rw [he,zero_pow (by decide : (4:ℕ)≠0)] at hz
    exact hx (congrArg QuadraticAlgebra.re hz).symm
  rw [←hz,map_pow,←MulChar.pow_apply' _ (by decide : (4:ℕ)≠0),hχ,
      MulChar.one_apply (isUnit_iff_ne_zero.mpr hz0)]

theorem char_eq_of_generator {L:Type*} [Field L] [Fintype L]
    (χ η:MulChar L ℂ) (g:Lˣ) (hg:∀ x:Lˣ,∃ n:ℕ,g^n=x) (he:χ g=η g) :
    χ=η := by
  apply MulChar.ext
  intro x
  obtain ⟨n,hn⟩:=hg x
  rw [←hn,Units.val_pow_eq_pow_val,map_pow,map_pow,he]

theorem quadratic_unique {L:Type*} [Field L] [Fintype L] [DecidableEq L]
    (χ η:MulChar L ℂ) (hc:χ^2=1) (he:η^2=1) (hnc:χ≠1) (hne:η≠1) :
    χ=η := by
  obtain ⟨g,_,hg⟩:=exists_generator_nat L
  have hneg (ζ:MulChar L ℂ) (h:ζ^2=1) (hn:ζ≠1) : ζ g= -1 := by
    have hh : ζ g^2=1 := by
      rw [←MulChar.pow_apply_coe,h,MulChar.one_apply_coe]
    have hmul:(ζ g-1)*(ζ g+1)=0 := by linear_combination hh
    rcases mul_eq_zero.mp hmul with h1|h1
    · exfalso
      apply hn
      exact char_eq_of_generator ζ 1 g hg (by rw [sub_eq_zero.mp h1,MulChar.one_apply_coe])
    · exact eq_neg_of_add_eq_zero_left h1
  exact char_eq_of_generator χ η g hg ((hneg χ hc hnc).trans (hneg η he hne).symm)

theorem quartic_exists (h4:4 ∣ Fintype.card F+1) :
    ∃ χ:MulChar (K a b) ℂ, orderOf χ=4 := by
  apply MulChar.exists_mulChar_orderOf _ _ Complex.isPrimitiveRoot_I
  rw [card_quad a b,show (Fintype.card F)^2-1=(Fintype.card F-1)*(Fintype.card F+1) by
    have hc:=Fintype.one_lt_card (α:=F)
    rw [pow_two,Nat.sub_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one]
    omega]
  exact dvd_mul_of_dvd_right h4 _

#print axioms base_fourth_power
#print axioms quartic_trivial_base
#print axioms quadratic_unique
#print axioms quartic_exists
end
end BSDPure
