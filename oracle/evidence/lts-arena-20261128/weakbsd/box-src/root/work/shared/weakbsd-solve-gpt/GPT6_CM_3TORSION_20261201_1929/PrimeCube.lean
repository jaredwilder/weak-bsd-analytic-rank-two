import CMArithmetic31
import Mathlib
/-!
PROOF STRIKE: actual -31 CM order has nontrivial cube-principal prime
ideal above 2, constructed as an explicit mod-2 kernel. Compute
P^3=(ω) with no class group / advanced Heegner prerequisites.
-/
namespace GPT6CMClass31
open GPT6GZKFullStrike
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

private theorem cm_re_mul (x y : CMOrder31) :
    (x*y).re = x.re*y.re - 8*x.im*y.im := by
  change x.re*y.re + (-8)*x.im*y.im = x.re*y.re - 8*x.im*y.im
  ring

/-- The CM real-coordinate modulo 2 map is multiplicative because
ω²−ω+8=0 and 8 is divisible by 2. -/
def evalMod2 : CMOrder31 →+* ZMod 2 where
  toFun z := (z.re:ZMod 2)
  map_zero' := by norm_num
  map_one' := by simp [QuadraticAlgebra.re_one]
  map_add' x y := by
    change (((x+y).re:ℤ):ZMod 2) = _
    rw [QuadraticAlgebra.re_add]; push_cast; ring
  map_mul' x y := by
    change (((x*y).re:ℤ):ZMod 2) = _
    change (((x*y).re:ℤ):ZMod 2) = (x.re:ZMod 2)*(y.re:ZMod 2)
    rw [cm_re_mul]
    push_cast
    have h8 : (8:ZMod 2)=0 := by decide
    rw [h8]
    ring

/-- At modulus 4 the same map is still multiplicative. -/
def evalMod4 : CMOrder31 →+* ZMod 4 where
  toFun z := (z.re:ZMod 4)
  map_zero' := by norm_num
  map_one' := by simp [QuadraticAlgebra.re_one]
  map_add' x y := by
    change (((x+y).re:ℤ):ZMod 4) = _
    rw [QuadraticAlgebra.re_add]; push_cast; ring
  map_mul' x y := by
    change (((x*y).re:ℤ):ZMod 4) = _
    change (((x*y).re:ℤ):ZMod 4) = (x.re:ZMod 4)*(y.re:ZMod 4)
    rw [cm_re_mul]
    push_cast
    have h8 : (8:ZMod 4)=0 := by decide
    rw [h8]
    ring

/-- At modulus 8 the real-coordinate projection is multiplicative. -/
def evalMod8 : CMOrder31 →+* ZMod 8 where
  toFun z := (z.re:ZMod 8)
  map_zero' := by norm_num
  map_one' := by simp [QuadraticAlgebra.re_one]
  map_add' x y := by
    change (((x+y).re:ℤ):ZMod 8) = _
    rw [QuadraticAlgebra.re_add]; push_cast; ring
  map_mul' x y := by
    change (((x*y).re:ℤ):ZMod 8) = _
    change (((x*y).re:ℤ):ZMod 8) = (x.re:ZMod 8)*(y.re:ZMod 8)
    rw [cm_re_mul]
    push_cast
    have h8 : (8:ZMod 8)=0 := by decide
    rw [h8]
    ring

def primeTwoIdeal : Ideal CMOrder31 := RingHom.ker evalMod2
private def qFourIdeal : Ideal CMOrder31 := RingHom.ker evalMod4
private def qEightIdeal : Ideal CMOrder31 := RingHom.ker evalMod8

theorem mem_primeTwo_iff (z:CMOrder31) :
   z ∈ primeTwoIdeal ↔ (2:ℤ) ∣ z.re := by
  change ((z.re:ℤ):ZMod 2)=0 ↔ _
  exact ZMod.intCast_zmod_eq_zero_iff_dvd z.re 2
private theorem mem_qFour_iff (z:CMOrder31) :
   z ∈ qFourIdeal ↔ (4:ℤ) ∣ z.re := by
  change ((z.re:ℤ):ZMod 4)=0 ↔ _
  exact ZMod.intCast_zmod_eq_zero_iff_dvd z.re 4
private theorem mem_qEight_iff (z:CMOrder31) :
   z ∈ qEightIdeal ↔ (8:ℤ) ∣ z.re := by
  change ((z.re:ℤ):ZMod 8)=0 ↔ _
  exact ZMod.intCast_zmod_eq_zero_iff_dvd z.re 8

private theorem primeTwo_mul_le_four :
    primeTwoIdeal * primeTwoIdeal ≤ qFourIdeal := by
  rw [Ideal.mul_le]
  intro x hx y hy
  apply (mem_qFour_iff _).2
  obtain ⟨a,ha⟩ := (mem_primeTwo_iff _).1 hx
  obtain ⟨b,hb⟩ := (mem_primeTwo_iff _).1 hy
  rw [cm_re_mul,ha,hb]
  refine ⟨a*b-2*x.im*y.im, ?_⟩
  ring

private theorem primeFour_mul_two_le_eight :
    qFourIdeal * primeTwoIdeal ≤ qEightIdeal := by
  rw [Ideal.mul_le]
  intro x hx y hy
  apply (mem_qEight_iff _).2
  obtain ⟨a,ha⟩ := (mem_qFour_iff _).1 hx
  obtain ⟨b,hb⟩ := (mem_primeTwo_iff _).1 hy
  rw [cm_re_mul,ha,hb]
  refine ⟨a*b-x.im*y.im, ?_⟩
  ring

private theorem primeTwo_cube_le_eight :
    primeTwoIdeal ^ 3 ≤ qEightIdeal := by
  calc
   primeTwoIdeal ^ 3 = primeTwoIdeal ^ 2 * primeTwoIdeal := by rw [pow_succ]
   _ = (primeTwoIdeal * primeTwoIdeal)*primeTwoIdeal := by rw [pow_two]
   _ ≤ qFourIdeal * primeTwoIdeal := Ideal.mul_mono_left primeTwo_mul_le_four
   _ ≤ qEightIdeal := primeFour_mul_two_le_eight

private theorem omega_sq : (cmOmega:CMOrder31)^2 = cmOmega - 8 := by
  decide

private theorem two_mem_prime : (2:CMOrder31) ∈ primeTwoIdeal := by
  apply (mem_primeTwo_iff _).2
  exact ⟨1,by norm_num [QuadraticAlgebra.re_ofNat]⟩
private theorem omega_mem_prime : cmOmega ∈ primeTwoIdeal := by
  apply (mem_primeTwo_iff _).2
  exact ⟨0,by norm_num [cmOmega]⟩

private theorem omega_mem_prime_sq : cmOmega ∈ primeTwoIdeal ^ 2 := by
  have hw2 : cmOmega^2 ∈ primeTwoIdeal ^ 2 := Ideal.pow_mem_pow omega_mem_prime 2
  have hfour : (4:CMOrder31) ∈ primeTwoIdeal ^ 2 := by
    convert Ideal.pow_mem_pow two_mem_prime 2 using 1 <;> norm_num
  have height : (8:CMOrder31) ∈ primeTwoIdeal ^ 2 := by
    have := (primeTwoIdeal ^ 2).smul_mem (2:CMOrder31) hfour
    convert this using 1 <;> norm_num
  rw [omega_sq] at hw2
  convert (primeTwoIdeal ^ 2).add_mem hw2 height using 1 <;> ring

private theorem omega_mem_prime_cube : cmOmega ∈ primeTwoIdeal ^ 3 := by
  have hw2 : cmOmega^2 ∈ primeTwoIdeal ^ 3 := by
    have h := Ideal.mul_mem_mul omega_mem_prime_sq omega_mem_prime
    rw [← pow_succ] at h
    simpa only [pow_two] using h
  have h8 : (8:CMOrder31) ∈ primeTwoIdeal ^ 3 := by
    have h := Ideal.pow_mem_pow two_mem_prime 3
    convert h using 1 <;> norm_num
  rw [omega_sq] at hw2
  convert (primeTwoIdeal ^ 3).add_mem hw2 h8 using 1 <;> ring

private theorem omega_span_iff_re_eight (z:CMOrder31) :
    z ∈ Ideal.span {cmOmega} ↔ (8:ℤ) ∣ z.re := by
  constructor
  · intro h
    obtain ⟨u,hu⟩ := Ideal.mem_span_singleton'.1 h
    have hre := congrArg QuadraticAlgebra.re hu
    rw [cm_re_mul] at hre
    change u.re*cmOmega.re - 8*u.im*cmOmega.im=z.re at hre
    norm_num [cmOmega] at hre
    refine ⟨-u.im, ?_⟩
    omega
  · rintro ⟨k,hk⟩
    apply Ideal.mem_span_singleton'.2
    refine ⟨(⟨z.im+k,-k⟩:CMOrder31), ?_⟩
    apply QuadraticAlgebra.ext
    · simp only [QuadraticAlgebra.re_mul]
      change (z.im+k)*cmOmega.re + (-8)*(-k)*cmOmega.im = z.re
      norm_num [cmOmega] at *
      omega
    · simp only [QuadraticAlgebra.im_mul]
      change (z.im+k)*cmOmega.im + (-k)*cmOmega.re + 1*(-k)*cmOmega.im = z.im
      norm_num [cmOmega]

/-- Exact, non-numerical identity in the actual order of discriminant -31:
the cube of a prime ideal over two is the principal ideal generated by
omega=(1+sqrt(-31))/2 (norm 8). -/
theorem primeTwo_cube_is_principal :
    primeTwoIdeal ^ 3 = Ideal.span {cmOmega} := by
  apply le_antisymm
  · intro z hz
    apply (omega_span_iff_re_eight z).2
    exact (mem_qEight_iff z).1 (primeTwo_cube_le_eight hz)
  · apply (Ideal.span_singleton_le_iff_mem _).2
    exact omega_mem_prime_cube

#print axioms evalMod2
#print axioms evalMod4
#print axioms evalMod8
#print axioms primeTwo_cube_is_principal
end GPT6CMClass31
