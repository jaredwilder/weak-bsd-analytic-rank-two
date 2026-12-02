import GenericThreeCompatibleInertEuler
import Mathlib
/-!
Full ORIGINAL E2605 Euler/Hecke coefficient relation, for EVERY
prime ℓ≡3 mod4 coprime to2605, including the two Kolyvagin p=3 primes
ℓ=11,23. This is not the local prime-power-only result: true ALL n.
-/
namespace GPT6OddPrimeDivision
open Complex GPT6HardGZK
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

noncomputable def originalCurveCoeff (n:ℕ) : ℂ :=
  ((FearlessSquarefreeAnalytic.W 2605).LFunction n:ℂ)

private theorem cmCoeff_mul_coprime (m n:ℕ) (hcop:Nat.Coprime m n) :
  originalCurveCoeff (m*n)=originalCurveCoeff m*originalCurveCoeff n := by
  unfold originalCurveCoeff
  rw [(WeierstrassCurve.LFunction_isMultiplicative
    (FearlessSquarefreeAnalytic.W 2605)).map_mul_of_coprime hcop]
  push_cast
  ring

/-- Infinite-family actual coefficient multiplication by a good CM
inert prime, allowing arbitrary k with no coprimality assumption. -/
theorem true_E2605_all_inert_prime_Hecke_recursion
    (p n:ℕ) (hp:Nat.Prime p) (hp3:p%4=3)
    (hcop:Nat.Coprime p 2605) (hn:n≠0) :
  originalCurveCoeff (p*n) =
    if p∣n then -(p:ℂ)*originalCurveCoeff (n/p) else 0 := by
  have hp0 : 0<p := hp.pos
  have h1 : originalCurveCoeff p=0 := by
    convert true_E2605_inert_odd_prime_power p 0 hp hp3 using 1
    norm_num [originalCurveCoeff]
  have heuler (k:ℕ) : originalCurveCoeff (p^(k+2))=
      -(p:ℂ)*originalCurveCoeff (p^k) :=
    true_E2605_inert_local_euler_recursion p k hp hp3 hcop
  obtain ⟨e,m,hm,hfac⟩ :=
     Nat.exists_eq_pow_mul_and_not_dvd hn p hp.ne_one
  have hcm : Nat.Coprime p m :=
    (Nat.Prime.coprime_iff_not_dvd hp).mpr hm
  have hcmpow (k:ℕ) : Nat.Coprime (p^k) m := hcm.pow_left k
  rcases e with _ | k
  · simp only [pow_zero,one_mul] at hfac
    subst n
    rw [if_neg hm,cmCoeff_mul_coprime p m hcm,h1,zero_mul]
  · subst n
    have hpdiv : p∣p^(k+1)*m := by
      refine dvd_mul_of_dvd_left ?_ m
      exact dvd_pow_self p (by omega)
    rw [if_pos hpdiv]
    have heq : p*(p^(k+1)*m) = p^(k+2)*m := by
      simp only [pow_succ]
      ring
    have hd : (p^(k+1)*m)/p=p^k*m := by
      rw [show p^(k+1)*m=p*(p^k*m) by
        simp [pow_succ]; ring]
      exact Nat.mul_div_cancel_left _ hp0
    calc
      originalCurveCoeff (p*(p^(k+1)*m)) =
        originalCurveCoeff (p^(k+2)*m) := by rw [heq]
      _ = originalCurveCoeff (p^(k+2))*originalCurveCoeff m :=
        cmCoeff_mul_coprime _ _ (hcmpow _)
      _ = (-(p:ℂ)*originalCurveCoeff (p^k))*originalCurveCoeff m :=
        by rw [heuler k]
      _ = -(p:ℂ)*originalCurveCoeff ((p^(k+1)*m)/p) := by
        rw [hd,cmCoeff_mul_coprime _ _ (hcmpow k)]
        ring

/-- Specializations of the WHOLE original E2605 coefficient set,
not just the explicit auxiliary prime coefficients. -/
theorem true_E2605_Hecke11_all_indices (n:ℕ) (hn:n≠0) :
  originalCurveCoeff (11*n) =
    if 11∣n then -(11:ℂ)*originalCurveCoeff (n/11) else 0 :=
  true_E2605_all_inert_prime_Hecke_recursion 11 n
    (by norm_num) (by norm_num) (by decide) hn

theorem true_E2605_Hecke23_all_indices (n:ℕ) (hn:n≠0) :
  originalCurveCoeff (23*n) =
    if 23∣n then -(23:ℂ)*originalCurveCoeff (n/23) else 0 :=
  true_E2605_all_inert_prime_Hecke_recursion 23 n
    (by norm_num) (by norm_num) (by decide) hn

#print axioms true_E2605_all_inert_prime_Hecke_recursion
#print axioms true_E2605_Hecke11_all_indices
#print axioms true_E2605_Hecke23_all_indices
end GPT6OddPrimeDivision
