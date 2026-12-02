import Prime7ClassThreeArithmetic
import Mathlib
/-!
Full genuine discriminant -31 CM split-prime-19 ideal factorization.
P2=(2,ω), Q19=(19,ω-6); prove P2*Q19=(6-ω) from exact
quadratic integer arithmetic, rather than guessing class groups.
A second distinct inert-for-E2605 / split-in-K prime, with genuine
p=19 Hecke arithmetic in companion modules.
-/
namespace GPT6HardTrace
open GPT6GZKFullStrike GPT6CMClass31
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

def prime19over6 : Ideal CMOrder31 :=
    Ideal.span {(19:CMOrder31),cmOmega-6}

private theorem cm_2_19_gen1 :
 (5+cmOmega)*(6-cmOmega) = (2:CMOrder31)*19 := by
  linear_combination -cmOmega_minpoly
private theorem cm_2_19_gen2 :
 (-2:CMOrder31)*(6-cmOmega) = (2:CMOrder31)*(cmOmega-6) := by
  ring
private theorem cm_2_19_gen3 :
 (3*cmOmega-4)*(6-cmOmega) = cmOmega*19 := by
  linear_combination -3*cmOmega_minpoly
private theorem cm_2_19_gen4 :
 (-cmOmega)*(6-cmOmega) = cmOmega*(cmOmega-6) := by
  ring

/-- Actual prime19 ideal lies in class of inverse to original norm2 class.
All polynomial/ideal memberships kernel-checked, no ideal-class assumption. -/
theorem actual_CM31_prime2_times_prime19_is_principal :
   cmPrimeTwo * prime19over6 = Ideal.span {6-cmOmega} := by
  unfold cmPrimeTwo prime19over6
  rw [Ideal.span_pair_mul_span_pair]
  apply le_antisymm
  · apply Ideal.span_le.mpr
    intro z hz
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
    rcases hz with h|h|h|h
    · subst z
      exact Ideal.mem_span_singleton'.mpr ⟨5+cmOmega,cm_2_19_gen1⟩
    · subst z
      exact Ideal.mem_span_singleton'.mpr ⟨-2,cm_2_19_gen2⟩
    · subst z
      exact Ideal.mem_span_singleton'.mpr ⟨3*cmOmega-4,cm_2_19_gen3⟩
    · subst z
      exact Ideal.mem_span_singleton'.mpr ⟨-cmOmega,cm_2_19_gen4⟩
  · apply (Ideal.span_singleton_le_iff_mem _).mpr
    have h38 : ((2:CMOrder31)*19) ∈
        Ideal.span {(2:CMOrder31)*19,
          (2:CMOrder31)*(cmOmega-6),cmOmega*19,cmOmega*(cmOmega-6)} :=
      Ideal.subset_span (by simp)
    have h2ω : ((2:CMOrder31)*(cmOmega-6)) ∈
        Ideal.span {(2:CMOrder31)*19,
          (2:CMOrder31)*(cmOmega-6),cmOmega*19,cmOmega*(cmOmega-6)} :=
      Ideal.subset_span (by simp)
    have hωω : cmOmega*(cmOmega-6) ∈
        Ideal.span {(2:CMOrder31)*19,
          (2:CMOrder31)*(cmOmega-6),cmOmega*19,cmOmega*(cmOmega-6)} :=
      Ideal.subset_span (by simp)
    have he : 6-cmOmega =
       ((2:CMOrder31)*19) +
       (2:CMOrder31)*((2:CMOrder31)*(cmOmega-6)) + cmOmega*(cmOmega-6) := by
      linear_combination -cmOmega_minpoly
    rw [he]
    exact (Ideal.span {(2:CMOrder31)*19,
          (2:CMOrder31)*(cmOmega-6),cmOmega*19,cmOmega*(cmOmega-6)}).add_mem
       ((Ideal.span {(2:CMOrder31)*19,
          (2:CMOrder31)*(cmOmega-6),cmOmega*19,cmOmega*(cmOmega-6)}).add_mem
          h38
          ((Ideal.span {(2:CMOrder31)*19,
          (2:CMOrder31)*(cmOmega-6),cmOmega*19,cmOmega*(cmOmega-6)}).mul_mem_left 2 h2ω)) hωω

#print axioms actual_CM31_prime2_times_prime19_is_principal
end GPT6HardTrace
