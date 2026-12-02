import GenericThreeCompatibleFullHecke
import Mathlib
/-!
Normalized ACTUAL E2605 elliptic-logarithm coefficients a_n/n
satisfy the TRUE Hecke relation at every good inert prime ℓ≡3 mod4.
This includes the p=3 Kolyvagin-valid ℓ11 and ℓ23 primes.
-/
namespace GPT6OddPrimeDivision
open Complex GPT6HardGZK
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

noncomputable def logCurveCoeff (n:ℕ) : ℂ :=
  if n=0 then 0 else originalCurveCoeff n/(n:ℂ)

/-- The nontruncated eigenvalue-zero Hecke recurrence, including
n=0 and n divisible by ℓ, for the ACTUAL normalized elliptic log. -/
theorem true_E2605_all_inert_log_coeff_recursion
    (p n:ℕ) (hp:Nat.Prime p) (hp3:p%4=3)
    (hcop:Nat.Coprime p 2605) :
  (p:ℂ)*logCurveCoeff (p*n) =
    if p∣n then -(logCurveCoeff (n/p)) else 0 := by
  have hp0 : 0<p := hp.pos
  by_cases hn:n=0
  · subst n
    simp [logCurveCoeff]
  by_cases hd:p∣n
  · obtain ⟨k,rfl⟩:=hd
    have hk:k≠0 := by
      intro hz
      exact hn (by simp [hz])
    have hfull := true_E2605_all_inert_prime_Hecke_recursion
      p (p*k) hp hp3 hcop (mul_ne_zero (Nat.ne_of_gt hp0) hk)
    have he : originalCurveCoeff (p*(p*k)) = -(p:ℂ)*originalCurveCoeff k := by
      rw [hfull,if_pos (dvd_mul_right p k)]
      rw [show (p*k)/p=k by
        exact Nat.mul_div_cancel_left _ hp0]
    rw [if_pos (dvd_mul_right p k)]
    have hpne : p≠0 := Nat.ne_of_gt hp0
    have hpk : p*k≠0 := mul_ne_zero hpne hk
    have hppk : p*(p*k)≠0 := mul_ne_zero hpne hpk
    simp only [logCurveCoeff,if_neg hppk,if_neg hk]
    rw [show (p*k)/p=k by
      exact Nat.mul_div_cancel_left _ hp0,he]
    simp only [if_neg hk]
    push_cast
    field_simp [show (p:ℂ)≠0 by exact_mod_cast (Nat.ne_of_gt hp0),
      show (k:ℂ)≠0 by exact_mod_cast hk]
  · rw [if_neg hd]
    have he := true_E2605_all_inert_prime_Hecke_recursion
      p n hp hp3 hcop hn
    rw [if_neg hd] at he
    have hpn : p*n≠0 := mul_ne_zero (Nat.ne_of_gt hp0) hn
    simp only [logCurveCoeff,if_neg hpn,he,zero_div,mul_zero]

/-- The true normalized coefficient recurrence for ℓ=11. -/
theorem true_E2605_log_coeff11 (n:ℕ) :
  (11:ℂ)*logCurveCoeff (11*n) =
    if 11∣n then -(logCurveCoeff (n/11)) else 0 :=
  true_E2605_all_inert_log_coeff_recursion 11 n
    (by norm_num) (by norm_num) (by decide)

/-- The true normalized coefficient recurrence for ℓ=23. -/
theorem true_E2605_log_coeff23 (n:ℕ) :
  (23:ℂ)*logCurveCoeff (23*n) =
    if 23∣n then -(logCurveCoeff (n/23)) else 0 :=
  true_E2605_all_inert_log_coeff_recursion 23 n
    (by norm_num) (by norm_num) (by decide)

#print axioms true_E2605_all_inert_log_coeff_recursion
#print axioms true_E2605_log_coeff11
#print axioms true_E2605_log_coeff23
end GPT6OddPrimeDivision
