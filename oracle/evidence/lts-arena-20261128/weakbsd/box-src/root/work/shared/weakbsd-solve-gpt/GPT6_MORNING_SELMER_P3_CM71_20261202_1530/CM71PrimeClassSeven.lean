import CM71NormDomain
import Mathlib
/-!
CERTIFIED TRUE -71 ORDER-SEVEN IDEAL CLASS, not merely seven reduced
binary quadratic forms or a symbolic cyclic orbit. Supplies one
actual element of order 7 in ClassGroup of integral quadratic order.
Does NOT by itself prove entire class-group cardinal equals seven,
Galois Heegner reciprocity or Gross–Zagier/Kolyvagin descent.
-/
namespace MorningCM71PrimeSeven
open GPT6AlternateCM71
open scoped nonZeroDivisors
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

private theorem hP_not_top : P2≠(⊤:Ideal CMOrder71) := by
  intro htop
  have hw : Ideal.span {omega71+10} = (⊤:Ideal CMOrder71) := by
    rw [←true_CM71_prime2_seventh_power_principal,htop]
    simp
  have hu : IsUnit (omega71+10) := (Ideal.span_singleton_eq_top).mp hw
  obtain ⟨y,hy⟩ := isUnit_iff_exists_inv.mp hu
  have hn := congrArg norm71 hy
  rw [norm71_mul,norm71_plus_ten] at hn
  have h1 : norm71 (1:CMOrder71)=1 := by
    norm_num [norm71,QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]
  rw [h1] at hn
  have hnny := norm71_nonnegative y
  omega

private theorem norm71_pow (x:CMOrder71) (n:ℕ) :
  norm71 (x^n)=(norm71 x)^n := by
  induction n with
  | zero => norm_num [norm71,QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]
  | succ n ih => rw [pow_succ,norm71_mul,ih,pow_succ]

/-- The actual prime above 2 of O_-71 is nonprincipal. Any hypothetical
principal generator x would have norm 1 or 2 from P^7=(10+omega);
norm 1 makes P top, norm 2 is arithmetically impossible. -/
theorem true_CM71_prime2_not_principal :
    ¬∃ x:CMOrder71, P2=Ideal.span {x} := by
  rintro ⟨x,hx⟩
  have heq : Ideal.span {x^7}=Ideal.span {omega71+10} := by
    calc
      Ideal.span {x^7}=(Ideal.span {x})^7 :=
        (Ideal.span_singleton_pow x 7).symm
      _ = P2^7 := by rw [hx]
      _ = Ideal.span {omega71+10} := true_CM71_prime2_seventh_power_principal
  have hw : omega71+10 ∈ Ideal.span {x^7} := by
    rw [heq]
    exact Ideal.mem_span_singleton_self _
  obtain ⟨y,hy⟩ := Ideal.mem_span_singleton'.mp hw
  have hnorm : (norm71 x)^7*norm71 y=128 := by
    have hh := congrArg norm71 hy
    rw [norm71_mul,norm71_pow,norm71_plus_ten] at hh
    simpa [mul_comm] using hh
  have hxp : 0<norm71 x := by
    have hnn := norm71_nonnegative x
    by_contra ht
    have hz : norm71 x=0 := by omega
    simp [hz] at hnorm
  have hyp : 0<norm71 y := by
    have hnn := norm71_nonnegative y
    by_contra ht
    have hz : norm71 y=0 := by omega
    simp [hz] at hnorm
  have hxsmall : norm71 x ≤ 2 := by
    by_contra h
    have hxge : 3≤norm71 x := by omega
    have hpow: (3:ℤ)^7≤(norm71 x)^7 :=
      pow_le_pow_left₀ (by norm_num : 0≤(3:ℤ)) hxge 7
    have hpnonneg : 0≤(norm71 x)^7 := pow_nonneg (norm71_nonnegative _) _
    have hprod : (norm71 x)^7 ≤ (norm71 x)^7*norm71 y := by
      nlinarith [mul_nonneg hpnonneg (by omega : 0≤norm71 y-1)]
    norm_num at hpow
    omega
  have hx1or2 : norm71 x=1 ∨ norm71 x=2 := by omega
  rcases hx1or2 with h1|h2
  · have hu:IsUnit x := norm71_unit_of_one x h1
    have htop : P2=(⊤:Ideal CMOrder71) := by
      rw [hx]
      exact (Ideal.span_singleton_eq_top).mpr hu
    exact hP_not_top htop
  · exact norm71_not_two x h2

abbrev CM71Frac := FractionRing CMOrder71
abbrev CM71FracIdeal := FractionalIdeal (nonZeroDivisors CMOrder71) CM71Frac

private theorem fractional_principal_seven_isUnit :
  IsUnit (((Ideal.span {omega71+10}:Ideal CMOrder71):CM71FracIdeal)) := by
  apply isUnit_iff_exists_inv.mpr
  refine ⟨(((Ideal.span {omega71+10}:Ideal CMOrder71):CM71FracIdeal))⁻¹,?_⟩
  exact FractionalIdeal.coe_ideal_span_singleton_mul_inv CM71Frac plus_ten_nonzero

private theorem fractional_P2_isUnit :
  IsUnit ((P2:Ideal CMOrder71):CM71FracIdeal) := by
  apply (isUnit_pow_iff (by norm_num : (7:ℕ)≠0)).mp
  have h : (((P2:Ideal CMOrder71):CM71FracIdeal)^7)=
    (((Ideal.span {omega71+10}:Ideal CMOrder71):CM71FracIdeal)) := by
    rw [←FractionalIdeal.coeIdeal_pow,true_CM71_prime2_seventh_power_principal]
  rw [h]
  exact fractional_principal_seven_isUnit

noncomputable def primeClass71 : ClassGroup CMOrder71 :=
  ClassGroup.mk CM71Frac fractional_P2_isUnit.unit

private theorem primeClass71_not_one : primeClass71≠1 := by
  intro h
  have hI : ((fractional_P2_isUnit.unit:CM71FracIdeal)) =
      ((P2:Ideal CMOrder71):CM71FracIdeal) := rfl
  have hh := (ClassGroup.mk_eq_one_of_coe_ideal hI).mp h
  exact true_CM71_prime2_not_principal (by
    obtain ⟨x,_,hx⟩ := hh
    exact ⟨x,hx⟩)

private theorem primeClass71_pow_seven_one : primeClass71^7=1 := by
  unfold primeClass71
  rw [←map_pow]
  have hI : (((fractional_P2_isUnit.unit)^7:CM71FracIdealˣ):CM71FracIdeal)=
    (((Ideal.span {omega71+10}:Ideal CMOrder71):CM71FracIdeal)) := by
    change (((P2:Ideal CMOrder71):CM71FracIdeal)^7)=_
    rw [←FractionalIdeal.coeIdeal_pow,true_CM71_prime2_seventh_power_principal]
  apply (ClassGroup.mk_eq_one_of_coe_ideal hI).mpr
  exact ⟨omega71+10,plus_ten_nonzero,rfl⟩

/-- ACTUAL Mathlib `ClassGroup` of O_-71 has a nontrivial exact
order-7 element; more than simply seven reduced quadratic form labels. -/
theorem true_CM71_prime_ideal_class_exact_order_seven :
  orderOf primeClass71=7 :=
    orderOf_eq_prime primeClass71_pow_seven_one primeClass71_not_one

#print axioms true_CM71_prime2_not_principal
#print axioms fractional_P2_isUnit
#print axioms primeClass71_not_one
#print axioms primeClass71_pow_seven_one
#print axioms true_CM71_prime_ideal_class_exact_order_seven
end MorningCM71PrimeSeven
