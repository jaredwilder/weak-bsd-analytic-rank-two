import PrimeSevenFoundation
import Mathlib
/-!
Genuine seventh-power principal identity P^7=(10+omega) in the
actual integral quadratic order of discriminant -71, not a
finite Gauss-form count. The crucial nontrivial monomial identity
is found by exact lattice HNF+LLL but proved by Lean ring arithmetic.
-/
namespace GPT6CM71Class
open GPT6AlternateCM71
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

abbrev alpha : O := 10+omega

/-- Genuine root omega→118 modulo128, because 118²−118+18=0 mod128.
This is the chosen *seventh-order* Hensel lift of the prime P above2. -/
private theorem root128 : ((118:ZMod 128)^2-(118:ZMod 128)+18)=0 := by decide +kernel

def eval128 : O →+* ZMod 128 where
  toFun z := (z.re:ZMod 128)+(118:ZMod 128)*(z.im:ZMod 128)
  map_zero' := by simp
  map_one' := by simp [QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]
  map_add' x y := by
    change (((x+y).re:ℤ):ZMod 128)+
       (118:ZMod 128)*(((x+y).im:ℤ):ZMod 128) = _
    rw [QuadraticAlgebra.re_add,QuadraticAlgebra.im_add]
    push_cast
    ring
  map_mul' x y := by
    change (((x*y).re:ℤ):ZMod 128)+
       (118:ZMod 128)*(((x*y).im:ℤ):ZMod 128) = _
    rw [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul]
    push_cast
    linear_combination -((x.im:ZMod 128)*(y.im:ZMod 128))*root128

private theorem eval128_int (n:ℤ) : eval128 (n:O)=(n:ZMod 128) := by
  simp [eval128]
private theorem eval128_omega : eval128 omega=(118:ZMod 128) := rfl

/-- Honest norm 128 generator alpha=10+omega. -/
theorem alpha_conjugate_norm : alpha*(11-omega)=(128:O) := by
  decide +kernel

theorem alpha_nonzero : alpha≠0 := by
  intro h
  have hh := (norm71_eq_zero_iff_zero alpha).mpr h
  have hn : norm71 alpha=128 := by decide +kernel
  omega

private theorem eval128_alpha : eval128 alpha=0 := by
  change (10:ZMod 128)+118=0
  decide

/-- The order-128 modular kernel is EXACTLY principal (10+omega),
not just contained in that ideal. -/
theorem kernel128_eq_alpha : RingHom.ker eval128=Ideal.span {alpha} := by
  apply le_antisymm
  · intro z hz
    change eval128 z=0 at hz
    change (z.re:ZMod 128)+(118:ZMod 128)*(z.im:ZMod 128)=0 at hz
    have hc : ((z.re+118*z.im:ℤ):ZMod 128)=0 := by
      push_cast
      exact hz
    obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hc
    let I:Ideal O := Ideal.span {alpha}
    have hα : alpha∈I := Ideal.mem_span_singleton_self _
    have h128:(128:O)∈I := by
      rw [←alpha_conjugate_norm]
      have hh := I.mul_mem_left (11-omega) hα
      rw [mul_comm,alpha_conjugate_norm] at hh
      exact hh
    have hω : omega-118∈I := by
      have hh := I.sub_mem hα h128
      convert hh using 1
      simp [alpha]; ring
    have hzval : z = (k:O)*(128:O) + (z.im:O)*(omega-118) := by
      apply QuadraticAlgebra.ext
      · simp only [QuadraticAlgebra.re_add,QuadraticAlgebra.re_mul]
        simp [omega,omega71,QuadraticAlgebra.re_ofNat,
          QuadraticAlgebra.im_ofNat,QuadraticAlgebra.re_intCast,
          QuadraticAlgebra.im_intCast]
        omega
      · simp only [QuadraticAlgebra.im_add,QuadraticAlgebra.im_mul]
        simp [omega,omega71,QuadraticAlgebra.re_ofNat,
          QuadraticAlgebra.im_ofNat,QuadraticAlgebra.re_intCast,
          QuadraticAlgebra.im_intCast]
    rw [hzval]
    exact I.add_mem (I.mul_mem_left _ h128) (I.mul_mem_left _ hω)
  · apply Ideal.span_le.mpr
    intro z hz
    simp only [Set.mem_singleton_iff] at hz
    subst z
    exact eval128_alpha

private theorem P_map_le_even :
  P.map eval128 ≤ Ideal.span {(2:ZMod 128)} := by
  apply Ideal.map_le_iff_le_comap.mpr
  intro z hz
  obtain ⟨k,hk⟩ := (p_mem_iff z).mp hz
  change eval128 z ∈ Ideal.span {(2:ZMod 128)}
  have he : (118:ZMod 128)=2*59 := by decide
  rw [show eval128 z=(z.re:ZMod 128)+(118:ZMod 128)*(z.im:ZMod 128) by rfl,he,hk]
  apply Ideal.mem_span_singleton'.mpr
  refine ⟨((k:ℤ):ZMod 128)+59*(z.im:ZMod 128),?_⟩
  push_cast
  ring

/-- The seventh power of the mod2-prime is contained in the
principal ideal alpha by an EXACT mod128 image-power-zero argument.
No class field / Dedekind or finite index assumption. -/
theorem prime_seven_le_alpha : P^7 ≤ Ideal.span {alpha} := by
  rw [←kernel128_eq_alpha]
  have he : (Ideal.span {(2:ZMod 128)})^7 = ⊥ := by
    rw [Ideal.span_singleton_pow]
    have hz:(2:ZMod 128)^7=0 := by decide
    rw [hz]
    exact Ideal.span_singleton_eq_bot.mpr rfl
  have hImage : (P^7).map eval128=⊥ := by
    rw [Ideal.map_pow]
    apply le_antisymm
    · calc
        (P.map eval128)^7 ≤ (Ideal.span {(2:ZMod 128)})^7 :=
          pow_le_pow_left₀ bot_le P_map_le_even 7
        _ = ⊥ := he
    · exact bot_le
  intro z hz
  have hm : eval128 z∈(P^7).map eval128 := Ideal.mem_map_of_mem eval128 hz
  rw [hImage] at hm
  exact hm

private theorem prime_seven_monomial (j:ℕ) (hj:j≤7) :
  (2:O)^(7-j)*omega^j ∈ P^7 := by
  have ht := Ideal.pow_mem_pow two_mem_p (7-j)
  have hw := Ideal.pow_mem_pow omega_mem_p j
  have hh := Ideal.mul_mem_mul ht hw
  have he : P^(7-j)*P^j=P^7 := by
    rw [←pow_add]
    congr 1
    omega
  rw [he] at hh
  exact hh

/-- IMPORTANT certified ring-valued HNF witness: alpha is a genuine
integer linear combination of the sevenfold products of 2 and omega.
No divisibility of individual coefficients is assumed. -/
theorem alpha_sevenfold_integer_identity :
  alpha =
  5*(2:O)^7 + 2*((2:O)^6*omega) -2*((2:O)^5*omega^2) +
  2*((2:O)^4*omega^3) -3*((2:O)^3*omega^4) -
  4*((2:O)^2*omega^5) -omega^7 := by
  decide +kernel

/-- EXPLICIT seventh-ideal-power membership for alpha. -/
theorem alpha_mem_prime_seven : alpha∈P^7 := by
  rw [alpha_sevenfold_integer_identity]
  have m0 := prime_seven_monomial 0 (by omega)
  have m1 := prime_seven_monomial 1 (by omega)
  have m2 := prime_seven_monomial 2 (by omega)
  have m3 := prime_seven_monomial 3 (by omega)
  have m4 := prime_seven_monomial 4 (by omega)
  have m5 := prime_seven_monomial 5 (by omega)
  have m7 := prime_seven_monomial 7 (by omega)
  simp only [Nat.sub_zero,pow_zero,mul_one,show 7-1=6 by omega,
    show 7-2=5 by omega,show 7-3=4 by omega,show 7-4=3 by omega,
    show 7-5=2 by omega,show 7-7=0 by omega,one_mul] at m0 m1 m2 m3 m4 m5 m7
  have h0 := (P^7).smul_mem (5:O) m0
  have h1 := (P^7).smul_mem (2:O) m1
  have h2 := (P^7).smul_mem (2:O) m2
  have h3 := (P^7).smul_mem (2:O) m3
  have h4 := (P^7).smul_mem (3:O) m4
  have h5 := (P^7).smul_mem (4:O) m5
  exact (P^7).sub_mem
      ((P^7).sub_mem
        ((P^7).sub_mem
          ((P^7).add_mem
            ((P^7).sub_mem ((P^7).add_mem h0 h1) h2) h3) h4) h5)
      m7

/-- GENUINE seventh-power prime-ideal principal identity in
Z[(1+sqrt(-71))/2] — the key input to an actual ClassGroup order 7. -/
theorem true_CM71_prime_seventh_power_principal :
  P^7=Ideal.span {alpha} := by
  apply le_antisymm
  · exact prime_seven_le_alpha
  · apply (Ideal.span_singleton_le_iff_mem _).mpr
    exact alpha_mem_prime_seven

#print axioms alpha_conjugate_norm
#print axioms kernel128_eq_alpha
#print axioms prime_seven_le_alpha
#print axioms alpha_sevenfold_integer_identity
#print axioms alpha_mem_prime_seven
#print axioms true_CM71_prime_seventh_power_principal
end GPT6CM71Class
