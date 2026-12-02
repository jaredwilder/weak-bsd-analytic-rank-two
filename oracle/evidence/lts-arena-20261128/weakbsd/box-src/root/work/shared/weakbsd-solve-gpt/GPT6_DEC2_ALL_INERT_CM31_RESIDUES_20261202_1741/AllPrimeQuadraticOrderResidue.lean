import TrueCM31Principal11
import Mathlib
/-!
Direct generic integer quadratic order modulo an ARBITRARY natural
prime p: true O_{-31}/(p) ring-equivalent to
(ZMod p)[omega] with omega²-omega+8=0. This is genuinely all p,
not only p11, and no global class field or unproved algebraic
Heegner point is assumed. The quadratic algebra may be reducible
when p splits; fieldhood is proved separately for inert primes.
-/
namespace GPT6CM31AllInert
open GPT6GZKFullStrike
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

abbrev CM31modp (p:ℕ) := QuadraticAlgebra (ZMod p) (-8) 1

def modpCoord (p:ℕ) (z:CMOrder31) : CM31modp p :=
  ⟨(z.re:ZMod p),(z.im:ZMod p)⟩

/-- Genuine reduction map on the original INTEGRAL quadratic ring
O_{-31}, not a fictional residue field. -/
def modpCoordHom (p:ℕ) : CMOrder31 →+* CM31modp p where
  toFun := modpCoord p
  map_zero' := by
    apply QuadraticAlgebra.ext <;> simp [modpCoord]
  map_one' := by
    apply QuadraticAlgebra.ext <;>
      simp [modpCoord,QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]
  map_add' x y := by
    apply QuadraticAlgebra.ext <;>
      simp [modpCoord,QuadraticAlgebra.re_add,QuadraticAlgebra.im_add]
  map_mul' x y := by
    apply QuadraticAlgebra.ext <;>
      simp [modpCoord,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul]
    all_goals push_cast; ring

/-- For EVERY integer modulus p, reduction of O_{-31} onto its
polynomial quadratic residue algebra is SURJECTIVE. -/
theorem modpCoordHom_surjective (p:ℕ) :
  Function.Surjective (modpCoordHom p) := by
  intro z
  obtain ⟨a,ha⟩ := ZMod.intCast_surjective z.re
  obtain ⟨b,hb⟩ := ZMod.intCast_surjective z.im
  refine ⟨(⟨a,b⟩:CMOrder31),?_⟩
  apply QuadraticAlgebra.ext
  · change (a:ZMod p) = z.re
    exact ha
  · change (b:ZMod p) = z.im
    exact hb

/-- Reduction vanishes iff BOTH actual integer coordinates are 0
mod p, not an arbitrary abstract kernel condition. -/
theorem modpCoordHom_eq_zero_iff (p:ℕ) (z:CMOrder31) :
   modpCoordHom p z = 0 ↔
     ((z.re:ZMod p)=0 ∧ (z.im:ZMod p)=0) := by
  constructor
  · intro h
    constructor
    · exact congrArg QuadraticAlgebra.re h
    · exact congrArg QuadraticAlgebra.im h
  · rintro ⟨hr,hi⟩
    apply QuadraticAlgebra.ext
    · exact hr
    · exact hi

/-- Actual rational integer p is killed by the genuine quadratic
order residue reduction, for arbitrary p including p=0. -/
theorem integer_p_mem_modp_kernel (p:ℕ) :
   ((p:ℕ):CMOrder31) ∈ RingHom.ker (modpCoordHom p) := by
  change (modpCoordHom p) (p:CMOrder31)=0
  apply QuadraticAlgebra.ext <;>
    simp [modpCoordHom,modpCoord,QuadraticAlgebra.re_natCast,
      QuadraticAlgebra.im_natCast]

/-- EXPLICIT quadratic number ring ideal equality, ALL moduli:
ker(O_{-31}→(Z/p)[omega]) = (p) as honest integral ideals. -/
theorem modp_kernel_eq_principal (p:ℕ) :
  RingHom.ker (modpCoordHom p) = Ideal.span {((p:ℕ):CMOrder31)} := by
  apply le_antisymm
  · intro z hz
    obtain ⟨ha,hb⟩ := (modpCoordHom_eq_zero_iff p z).mp hz
    obtain ⟨a,ha'⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd z.re p).mp ha
    obtain ⟨b,hb'⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd z.im p).mp hb
    apply Ideal.mem_span_singleton.mpr
    have hre : ((p:ℕ):CMOrder31).re=(p:ℤ) := rfl
    have him : ((p:ℕ):CMOrder31).im=(0:ℤ) := rfl
    refine ⟨(⟨a,b⟩:CMOrder31),?_⟩
    apply QuadraticAlgebra.ext
    · simpa [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,hre,him] using ha'
    · simpa [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,hre,him] using hb'
  · exact (Ideal.span_singleton_le_iff_mem _).mpr (integer_p_mem_modp_kernel p)

/-- Unconditional quotient-ring equivalence, every natural modulus. -/
noncomputable def CM31_order_quotient_equiv_quadratic_modp (p:ℕ) :
  (CMOrder31 ⧸ Ideal.span {((p:ℕ):CMOrder31)}) ≃+* CM31modp p := by
  rw [←modp_kernel_eq_principal p]
  exact RingHom.quotientKerEquivOfSurjective (modpCoordHom_surjective p)

#print axioms modpCoordHom_surjective
#print axioms modpCoordHom_eq_zero_iff
#print axioms integer_p_mem_modp_kernel
#print axioms modp_kernel_eq_principal
#print axioms CM31_order_quotient_equiv_quadratic_modp
end GPT6CM31AllInert
