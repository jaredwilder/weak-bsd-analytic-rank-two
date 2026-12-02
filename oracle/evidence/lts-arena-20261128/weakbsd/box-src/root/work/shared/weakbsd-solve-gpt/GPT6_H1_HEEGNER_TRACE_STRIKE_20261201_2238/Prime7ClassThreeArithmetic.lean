import Hecke7TrueHeegnerTrace
import PeerCMFusion
import Mathlib
/-!
PRODUCTION NEW K=Q(sqrt(-31)) CM CLASS-7 ARITHMETIC:
Actual prime (7,ω−5) is inverse to the original proven order-three
prime (2,ω), because their FULL integral ideal product is (ω+2).
This bridges p=7 Hecke split-prime classes to the peer's genuine
order-three ideal class group, not just numerical quadratic-form
representatives. All ideal arithmetic is exact in integral O_-31.
-/
namespace GPT6HardTrace
open GPT6GZKFullStrike GPT6CMClass31
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

def prime7over5 : Ideal CMOrder31 :=
    Ideal.span {(7:CMOrder31),cmOmega-5}

private theorem cm_2_7_gen1 :
 (3-cmOmega)*(cmOmega+2) = (2:CMOrder31)*7 := by
  linear_combination -cmOmega_minpoly
private theorem cm_2_7_gen2 :
 (cmOmega-1)*(cmOmega+2) = (2:CMOrder31)*(cmOmega-5) := by
  linear_combination cmOmega_minpoly
private theorem cm_2_7_gen3 :
 (cmOmega+4)*(cmOmega+2) = cmOmega*7 := by
  linear_combination cmOmega_minpoly
private theorem cm_2_7_gen4 :
 (-4:CMOrder31)*(cmOmega+2) = cmOmega*(cmOmega-5) := by
  linear_combination -cmOmega_minpoly

/-- NEW REAL SPLIT PRIME-7 ↔ CLASS-THREE factorization.
P2=(2,ω), Q7=(7,ω−5), and EXACTLY P2*Q7=(ω+2).
This is a genuine ideal equality, not formal-class or mock Heegner
numerology. P2 was independently proved nonprincipal with class order3.
-/
theorem actual_CM31_prime2_times_prime7_is_principal :
   cmPrimeTwo * prime7over5 = Ideal.span {cmOmega+2} := by
  unfold cmPrimeTwo prime7over5
  rw [Ideal.span_pair_mul_span_pair]
  apply le_antisymm
  · apply Ideal.span_le.mpr
    intro z hz
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
    rcases hz with h|h|h|h
    · subst z
      exact Ideal.mem_span_singleton'.mpr ⟨3-cmOmega,cm_2_7_gen1⟩
    · subst z
      exact Ideal.mem_span_singleton'.mpr ⟨cmOmega-1,cm_2_7_gen2⟩
    · subst z
      exact Ideal.mem_span_singleton'.mpr ⟨cmOmega+4,cm_2_7_gen3⟩
    · subst z
      exact Ideal.mem_span_singleton'.mpr ⟨-4,cm_2_7_gen4⟩
  · apply (Ideal.span_singleton_le_iff_mem _).mpr
    have h14 : ((2:CMOrder31)*7) ∈
        Ideal.span {(2:CMOrder31)*7,
          (2:CMOrder31)*(cmOmega-5),cmOmega*7,cmOmega*(cmOmega-5)} :=
      Ideal.subset_span (by simp)
    have h2ω : ((2:CMOrder31)*(cmOmega-5)) ∈
        Ideal.span {(2:CMOrder31)*7,
          (2:CMOrder31)*(cmOmega-5),cmOmega*7,cmOmega*(cmOmega-5)} :=
      Ideal.subset_span (by simp)
    have h7ω : cmOmega*7 ∈
        Ideal.span {(2:CMOrder31)*7,
          (2:CMOrder31)*(cmOmega-5),cmOmega*7,cmOmega*(cmOmega-5)} :=
      Ideal.subset_span (by simp)
    have he : cmOmega+2 =
       (-2:CMOrder31)*((2:CMOrder31)*7) +
       (-3:CMOrder31)*((2:CMOrder31)*(cmOmega-5)) + cmOmega*7 := by
      ring
    rw [he]
    exact (Ideal.span {(2:CMOrder31)*7,
          (2:CMOrder31)*(cmOmega-5),cmOmega*7,cmOmega*(cmOmega-5)}).add_mem
       ((Ideal.span {(2:CMOrder31)*7,
          (2:CMOrder31)*(cmOmega-5),cmOmega*7,cmOmega*(cmOmega-5)}).add_mem
          ((Ideal.span {(2:CMOrder31)*7,
          (2:CMOrder31)*(cmOmega-5),cmOmega*7,cmOmega*(cmOmega-5)}).mul_mem_left (-2) h14)
          ((Ideal.span {(2:CMOrder31)*7,
          (2:CMOrder31)*(cmOmega-5),cmOmega*7,cmOmega*(cmOmega-5)}).mul_mem_left (-3) h2ω)) h7ω

#print axioms actual_CM31_prime2_times_prime7_is_principal
end GPT6HardTrace
