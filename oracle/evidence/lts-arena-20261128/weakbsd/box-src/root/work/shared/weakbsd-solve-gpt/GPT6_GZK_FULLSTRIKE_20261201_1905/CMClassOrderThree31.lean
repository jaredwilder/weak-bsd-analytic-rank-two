import HeegnerIdealGenerators31
import Mathlib
/-!
EXACT CUBIC CLASS-RELATION IN THE ACTUAL INTEGRAL CM ORDER O_-31.
Let p=(2,ω), ω²-ω+8=0. We prove p²=(4,ω) and
p³=(8,ω)=(ω), with ω norm eight and NO element of norm two.
This is the integral-ideal algebra behind the order-three ideal
class [p], furnishing a genuine finite CM Heegner class action.
No abstract class group is used without proof; no GZK or H1 premise.
-/
namespace GPT6GZKFullStrike
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

theorem cmOmega_minpoly :
    cmOmega^2 - cmOmega + (8:CMOrder31) = 0 := by
  apply QuadraticAlgebra.ext
  · change (-8:ℤ)-0+8=0
    norm_num
  · change (1:ℤ)-1+0=0
    norm_num

def cmPrimeTwo : Ideal CMOrder31 :=
  Ideal.span {(2:CMOrder31),cmOmega}
def cmPrimeFour : Ideal CMOrder31 :=
  Ideal.span {(4:CMOrder31),cmOmega}
def cmPrimeEight : Ideal CMOrder31 :=
  Ideal.span {(8:CMOrder31),cmOmega}

private theorem cm_span_step (m k:CMOrder31)
    (hkm : m * 2 = k)
    (h8 : ∃ t:CMOrder31, k*t=8) :
    Ideal.span {m,cmOmega} *
      Ideal.span {(2:CMOrder31),cmOmega} =
        Ideal.span {k,cmOmega} := by
  let I := Ideal.span {m,cmOmega}
  let J := Ideal.span {(2:CMOrder31),cmOmega}
  let K := Ideal.span {k,cmOmega}
  have hm : m∈I := Ideal.subset_span (by simp [I])
  have hωI : cmOmega∈I := Ideal.subset_span (by simp [I])
  have h2 : (2:CMOrder31)∈J := Ideal.subset_span (by simp [J])
  have hωJ : cmOmega∈J := Ideal.subset_span (by simp [J])
  have hk : k ∈ I*J := by
    rw [←hkm]
    exact Ideal.mul_mem_mul hm h2
  have hωsq : cmOmega*cmOmega ∈ I*J :=
    Ideal.mul_mem_mul hωI hωJ
  obtain ⟨t,ht⟩ := h8
  have h8in : (8:CMOrder31) ∈ I*J := by
    rw [←ht]
    exact (I*J).mul_mem_right t hk
  have hωin : cmOmega ∈ I*J := by
    have hh : cmOmega*cmOmega+8=cmOmega := by
      have h := cmOmega_minpoly
      linear_combination h
    rw [←hh]
    exact (I*J).add_mem hωsq h8in
  apply le_antisymm
  · rw [Ideal.span_pair_mul_span_pair]
    apply Ideal.span_le.mpr
    intro x hx
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with hx | hx | hx | hx
    · subst x
      rw [hkm]
      exact Ideal.subset_span (by simp [K])
    · subst x
      exact K.mul_mem_left m (Ideal.subset_span (by simp [K]))
    · subst x
      rw [mul_comm cmOmega (2:CMOrder31)]
      exact K.mul_mem_left (2:CMOrder31) (Ideal.subset_span (by simp [K]))
    · subst x
      have hsq : cmOmega*cmOmega = cmOmega-(8:CMOrder31) := by
        linear_combination cmOmega_minpoly
      rw [hsq]
      have hωK : cmOmega∈K := Ideal.subset_span (by simp [K])
      have h8K : (8:CMOrder31)∈K := by
        rw [←ht]
        exact K.mul_mem_right t (Ideal.subset_span (by simp [K]))
      exact K.sub_mem hωK h8K
  · apply Ideal.span_le.mpr
    intro x hx
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with hx | hx
    · simpa [hx] using hk
    · simpa [hx] using hωin

theorem cmPrimeTwo_sq_eq_primeFour :
    cmPrimeTwo^2=cmPrimeFour := by
  rw [pow_two]
  change Ideal.span {(2:CMOrder31),cmOmega}*
    Ideal.span {(2:CMOrder31),cmOmega} =
    Ideal.span {(4:CMOrder31),cmOmega}
  apply cm_span_step 2 4 (by norm_num)
  exact ⟨2,by norm_num⟩

theorem cmPrimeTwo_cu_eq_primeEight :
    cmPrimeTwo^3=cmPrimeEight := by
  rw [show (3:ℕ)=2+1 by omega, pow_succ,cmPrimeTwo_sq_eq_primeFour]
  change Ideal.span {(4:CMOrder31),cmOmega}*
    Ideal.span {(2:CMOrder31),cmOmega} =
    Ideal.span {(8:CMOrder31),cmOmega}
  apply cm_span_step 4 8 (by norm_num)
  exact ⟨1,by norm_num⟩

theorem cmPrimeEight_principal :
    cmPrimeEight=Ideal.span {cmOmega} := by
  change Ideal.span {(8:CMOrder31),cmOmega}=Ideal.span {cmOmega}
  apply Ideal.span_pair_eq_span_right_iff_dvd.mpr
  refine ⟨cmConjugate cmOmega, ?_⟩
  have hh := cmNorm_from_conjugation cmOmega
  rw [cmOmega_norm_eight] at hh
  exact hh.symm

theorem cmPrimeTwo_cube_is_principal :
    cmPrimeTwo^3=Ideal.span {cmOmega} := by
  rw [cmPrimeTwo_cu_eq_primeEight,cmPrimeEight_principal]

#print axioms cmOmega_minpoly
#print axioms cmPrimeTwo_sq_eq_primeFour
#print axioms cmPrimeTwo_cu_eq_primeEight
#print axioms cmPrimeEight_principal
#print axioms cmPrimeTwo_cube_is_principal
end GPT6GZKFullStrike
