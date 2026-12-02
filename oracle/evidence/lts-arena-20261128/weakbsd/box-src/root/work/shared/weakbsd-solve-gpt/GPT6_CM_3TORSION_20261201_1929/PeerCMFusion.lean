import Prime2RingCRT
import CMNonprincipal31
import Mathlib
/-!
CROSS-AGENT INDEPENDENT CERTIFICATE MATCH:
Our CM prime above 2 defined as the *canonical residue-field kernel*
is exactly peer GPT's explicit lattice-generator ideal (2,omega).
Thus their 2-step, 3-step integral ideal calculations and our CRT,
maximality, nonprincipality, norm2 obstruction all refer to the SAME
actual ideal, not analogous ideal computations on independent proxies.
-/
namespace GPT6CMClass31
open GPT6GZKFullStrike
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

theorem peer_generator_ideal_eq_our_kernel_prime :
  GPT6GZKFullStrike.cmPrimeTwo = primeTwoIdeal := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    intro z hz
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
    rcases hz with h2 | hω
    · subst z
      change ((2:ℤ):ZMod 2)=0
      decide
    · subst z
      change ((cmOmega.re:ℤ):ZMod 2)=0
      norm_num [cmOmega, QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]
  · intro z hz
    obtain ⟨k,hk⟩ := (mem_primeTwo_iff z).mp hz
    have heq : z = (k:CMOrder31)*2 + ((z.im:ℤ):CMOrder31)*cmOmega := by
      apply QuadraticAlgebra.ext
      · simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul,
          QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast,
          QuadraticAlgebra.re_natCast, QuadraticAlgebra.im_natCast]
        norm_num [cmOmega, QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat] at *
        omega
      · simp only [QuadraticAlgebra.im_add, QuadraticAlgebra.im_mul,
          QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast,
          QuadraticAlgebra.re_natCast, QuadraticAlgebra.im_natCast]
        norm_num [cmOmega, QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]
    rw [heq]
    exact GPT6GZKFullStrike.cmPrimeTwo.add_mem
      (GPT6GZKFullStrike.cmPrimeTwo.mul_mem_left k
        (Ideal.subset_span (by simp [GPT6GZKFullStrike.cmPrimeTwo])))
      (GPT6GZKFullStrike.cmPrimeTwo.mul_mem_left (z.im:ℤ)
        (Ideal.subset_span (by simp [GPT6GZKFullStrike.cmPrimeTwo])))

/-- The peer's genuine square and cube ideal arithmetic is now
transferred to the canonical residue-field prime ideal P. -/
theorem residue_prime_square_explicit :
  primeTwoIdeal^2 = Ideal.span {(4:CMOrder31),cmOmega} := by
  rw [←peer_generator_ideal_eq_our_kernel_prime]
  exact GPT6GZKFullStrike.cmPrimeTwo_sq_eq_primeFour

theorem peer_and_our_cube_certificates_agree :
  primeTwoIdeal^3 = Ideal.span {cmOmega} ∧
  ¬ ∃ x:CMOrder31, primeTwoIdeal=Ideal.span {x} := by
  exact ⟨primeTwo_cube_is_principal,primeTwo_not_principal⟩

#print axioms peer_generator_ideal_eq_our_kernel_prime
#print axioms residue_prime_square_explicit
#print axioms peer_and_our_cube_certificates_agree
end GPT6CMClass31
