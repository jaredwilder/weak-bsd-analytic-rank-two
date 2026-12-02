import CM71ClassOrbitSeven
import Mathlib
/-!
CERTIFY that the order-seven class comes from a TRUE prime ideal
of norm/residue cardinal two. Earlier P2^7 principal and nonprincipal
theorems use an integral ideal P2=(2,omega). We now identify P2 as
the maximal kernel of a surjective ring hom O_-71 → F2.
-/
namespace MorningCM71PrimeSeven
open GPT6AlternateCM71
set_option maxHeartbeats 10000000

/-- Actual reduction at the split prime over 2: omega → 0. -/
def evalCM71Two : CMOrder71 →+* ZMod 2 where
  toFun z := (z.re:ZMod 2)
  map_zero' := by norm_num
  map_one' := by simp [QuadraticAlgebra.re_one]
  map_add' x y := by
    change (((x+y).re:ℤ):ZMod 2)=_
    rw [QuadraticAlgebra.re_add]
    push_cast
    ring
  map_mul' x y := by
    change (((x*y).re:ℤ):ZMod 2)=_
    rw [QuadraticAlgebra.re_mul]
    push_cast
    have h18:(18:ZMod 2)=0 := by decide
    rw [h18]
    ring

theorem evalCM71Two_surj : Function.Surjective evalCM71Two := by
  intro x
  refine ⟨(x.val:CMOrder71),?_⟩
  simp [evalCM71Two]

/-- The nonprincipal seventh-order class is an actual norm-two prime
ideal, not an arbitrary fractional ideal or a symbolic form label. -/
theorem actual_CM71_prime2_kernel_eq : P2=RingHom.ker evalCM71Two := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    intro z hz
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
    rcases hz with h2|hw
    · subst z
      change ((2:ℤ):ZMod 2)=0
      decide
    · subst z
      change ((omega71.re:ℤ):ZMod 2)=0
      rfl
  · intro z hz
    have hdiv : (2:ℤ) ∣ z.re := by
      change ((z.re:ℤ):ZMod 2)=0 at hz
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hz
    obtain ⟨k,hk⟩:=hdiv
    have he : z=(k:CMOrder71)*2+(z.im:CMOrder71)*omega71 := by
      apply QuadraticAlgebra.ext <;> simp only [QuadraticAlgebra.re_add,
        QuadraticAlgebra.im_add,QuadraticAlgebra.re_mul,
        QuadraticAlgebra.im_mul]
        <;> simp [omega71,QuadraticAlgebra.re_intCast,QuadraticAlgebra.im_intCast,
           QuadraticAlgebra.re_ofNat,QuadraticAlgebra.im_ofNat] <;> omega
    rw [he]
    exact P2.add_mem
      (P2.mul_mem_left k (Ideal.subset_span (by simp [P2])))
      (P2.mul_mem_left z.im (Ideal.subset_span (by simp [P2])))

theorem actual_CM71_prime2_maximal : P2.IsMaximal := by
  rw [actual_CM71_prime2_kernel_eq]
  exact RingHom.ker_isMaximal_of_surjective evalCM71Two evalCM71Two_surj

noncomputable def actual_CM71_prime2_residue :
  CMOrder71 ⧸ P2 ≃+* ZMod 2 := by
    rw [actual_CM71_prime2_kernel_eq]
    exact RingHom.quotientKerEquivOfSurjective evalCM71Two_surj

/-- The true maximal ideal has residue field of cardinal 2. -/
theorem actual_CM71_prime2_residue_card : Nat.card (CMOrder71 ⧸ P2)=2 := by
  rw [Nat.card_congr actual_CM71_prime2_residue.toEquiv]
  simp

#print axioms actual_CM71_prime2_kernel_eq
#print axioms actual_CM71_prime2_maximal
#print axioms actual_CM71_prime2_residue_card
end MorningCM71PrimeSeven
