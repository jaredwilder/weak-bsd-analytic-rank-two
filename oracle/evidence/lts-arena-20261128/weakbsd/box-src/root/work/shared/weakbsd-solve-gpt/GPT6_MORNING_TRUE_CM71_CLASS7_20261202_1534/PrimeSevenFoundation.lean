import CM71Ideal
import Mathlib
/-!
Genuine ideal-class-group strike: use the actual ring of integers
O_(-71)=Z[omega], omega²−omega+18=0. Explicit norm, domain proof,
complementary primes above 2, and true PQ=(2). This sets up the
p=3 prime-to-class-number obstruction, not a toy finite form set.
-/
namespace GPT6CM71Class
open GPT6AlternateCM71
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

abbrev O := CMOrder71
abbrev omega : O := omega71

def norm71 (z:O) : ℤ := z.re^2+z.re*z.im+18*z.im^2

theorem norm71_square (z:O) : 4*norm71 z=(2*z.re+z.im)^2+71*z.im^2 := by
  dsimp [norm71]
  ring

theorem norm71_nonnegative (z:O) : 0≤norm71 z := by
  have hh := norm71_square z
  nlinarith [sq_nonneg (2*z.re+z.im),sq_nonneg z.im]

theorem norm71_eq_zero_iff_zero (z:O) : norm71 z=0 ↔ z=0 := by
  constructor
  · intro hn
    have h := norm71_square z
    rw [hn] at h
    have him:z.im=0 := by nlinarith [sq_nonneg (2*z.re+z.im),sq_nonneg z.im]
    have hre:z.re=0 := by rw [him] at h; nlinarith
    apply QuadraticAlgebra.ext
    · simpa only [QuadraticAlgebra.re_zero] using hre
    · simpa only [QuadraticAlgebra.im_zero] using him
  · rintro rfl; norm_num [norm71]

theorem norm71_mul (x y:O) : norm71 (x*y)=norm71 x*norm71 y := by
  simp only [norm71,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul]
  ring

instance : NoZeroDivisors O where
  eq_zero_or_eq_zero_of_mul_eq_zero := by
    intro x y he
    have hh:norm71 x*norm71 y=0 := by
      rw [←norm71_mul,he]
      norm_num [norm71]
    rcases mul_eq_zero.mp hh with hx|hy
    · exact Or.inl ((norm71_eq_zero_iff_zero x).mp hx)
    · exact Or.inr ((norm71_eq_zero_iff_zero y).mp hy)
instance : IsDomain O := NoZeroDivisors.to_isDomain _

-- Root omega→0 mod 2. PRIME P=(2,omega).
def rootZero : O →+* ZMod 2 where
  toFun z := (z.re:ZMod 2)
  map_zero' := by simp
  map_one' := by simp [QuadraticAlgebra.re_one]
  map_add' x y := by
    change (((x+y).re:ℤ):ZMod 2) = _
    rw [QuadraticAlgebra.re_add]; push_cast; ring
  map_mul' x y := by
    change (((x*y).re:ℤ):ZMod 2) = _
    rw [QuadraticAlgebra.re_mul]
    push_cast
    have he : (18:ZMod 2)=0 := by decide
    rw [he]
    ring

-- Root omega→1 mod 2. PRIME Q=(2,omega−1).
def rootOne : O →+* ZMod 2 where
  toFun z := (z.re:ZMod 2)+(z.im:ZMod 2)
  map_zero' := by simp
  map_one' := by simp [QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]
  map_add' x y := by
    change ((x+y).re:ZMod 2)+((x+y).im:ZMod 2) = _
    rw [QuadraticAlgebra.re_add,QuadraticAlgebra.im_add]
    push_cast
    ring
  map_mul' x y := by
    change ((x*y).re:ZMod 2)+((x*y).im:ZMod 2) = _
    rw [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul]
    push_cast
    have he : (18:ZMod 2)=0 := by decide
    rw [he]
    ring

def P : Ideal O := RingHom.ker rootZero
def Q : Ideal O := RingHom.ker rootOne

theorem p_mem_iff (z:O) : z∈P ↔ (2:ℤ)∣z.re := by
  change ((z.re:ℤ):ZMod 2)=0 ↔ _
  exact ZMod.intCast_zmod_eq_zero_iff_dvd z.re 2
private theorem q_mem_iff (z:O) : z∈Q ↔ (2:ℤ)∣z.re+z.im := by
  change ((z.re:ZMod 2)+(z.im:ZMod 2))=0 ↔ _
  rw [←Int.cast_add]
  exact ZMod.intCast_zmod_eq_zero_iff_dvd (z.re+z.im) 2

theorem two_mem_p : (2:O)∈P := by
  apply (p_mem_iff _).mpr
  refine ⟨1,by decide⟩
theorem omega_mem_p : omega∈P := by
  apply (p_mem_iff _).mpr
  refine ⟨0,by decide⟩
private theorem two_mem_q : (2:O)∈Q := by
  apply (q_mem_iff _).mpr
  refine ⟨1,by decide⟩
private theorem omega_minus_one_mem_q : omega-1∈Q := by
  apply (q_mem_iff _).mpr
  refine ⟨0,by decide⟩

private theorem P_Q_mul_le_two :
  P*Q ≤ Ideal.span {(2:O)} := by
  rw [Ideal.mul_le]
  intro x hx y hy
  apply Ideal.mem_span_singleton'.mpr
  obtain ⟨a,ha⟩ := (p_mem_iff x).mp hx
  obtain ⟨b,hb⟩ := (q_mem_iff y).mp hy
  refine ⟨⟨a*y.re-9*x.im*y.im, a*y.im+b*x.im⟩, ?_⟩
  apply QuadraticAlgebra.ext
  · simp only [QuadraticAlgebra.re_mul,QuadraticAlgebra.re_ofNat,QuadraticAlgebra.im_ofNat]
    rw [ha]
    ring
  · simp only [QuadraticAlgebra.im_mul,QuadraticAlgebra.re_ofNat,QuadraticAlgebra.im_ofNat]
    rw [ha]
    nlinarith [congrArg (fun z:ℤ => x.im*z) hb]

private theorem two_le_P_Q_mul : Ideal.span {(2:O)} ≤ P*Q := by
  apply (Ideal.span_singleton_le_iff_mem _).mpr
  have h4 : (4:O)∈P*Q := by
    convert Ideal.mul_mem_mul two_mem_p two_mem_q using 1 <;> norm_num
  have hneg18 : (-18:O)∈P*Q := by
    have hw := Ideal.mul_mem_mul omega_mem_p omega_minus_one_mem_q
    convert hw using 1
    decide
  have hh := (P*Q).add_mem ((P*Q).smul_mem (5:O) h4) hneg18
  convert hh using 1 <;> norm_num

theorem true_CM71_prime2_factorization : P*Q=Ideal.span {(2:O)} :=
  le_antisymm P_Q_mul_le_two two_le_P_Q_mul

#print axioms norm71_square
#print axioms norm71_eq_zero_iff_zero
#print axioms norm71_mul
#print axioms rootZero
#print axioms rootOne
#print axioms true_CM71_prime2_factorization
end GPT6CM71Class
