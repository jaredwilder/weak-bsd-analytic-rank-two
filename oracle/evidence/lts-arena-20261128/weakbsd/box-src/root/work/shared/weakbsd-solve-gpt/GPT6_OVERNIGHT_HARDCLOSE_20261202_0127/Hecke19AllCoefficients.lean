import Hecke19LocalEuler
import Hecke7AllCoefficients
import Mathlib
/-!
This is the actual full Hecke relation for E2605 at inert prime 19,
not just the local Euler prime-power identity. 19*n for EVERY natural
n gets expressed through n/19 by exact CM multiplicativity and the
factorization n=19^e*m. It is the necessary arithmetic input for a
true finite Hecke correspondence on the elliptic logarithm.
-/
namespace GPT6HardTrace
open Complex GPT6HardGZK
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

private theorem a_mul_of_coprime (m n:ℕ) (hcop:Nat.Coprime m n) :
  a (m*n) = a m * a n := by
  unfold a
  rw [(WeierstrassCurve.LFunction_isMultiplicative
       (FearlessSquarefreeAnalytic.W 2605)).map_mul_of_coprime hcop]
  push_cast
  ring

private theorem a_nineteen_zero : a 19=0 := by
  convert actual_E2605_nineteen_odd_prime_power 0 using 1
  norm_num [a]

private theorem a_nineteen_local (k:ℕ) : a (19^(k+2))=(-19:ℂ)*(a (19^k)) :=
  actual_E2605_nineteen_local_euler_recursion k

/-- Genuine original E2605 Fourier coefficient satisfies the inert
Hecke recurrence for every n≠0; the bad divisor case is separated
rather than silently dropped. This is the exact a19=0 Hecke operator. -/
theorem actual_E2605_full_Hecke19_coefficient_recursion (n:ℕ) (hn:n≠0) :
  a (19*n) = if 19 ∣ n then (-19:ℂ)*(a (n/19)) else 0 := by
  obtain ⟨e,m,hm,hfac⟩ :=
    Nat.exists_eq_pow_mul_and_not_dvd hn 19 (by norm_num)
  have hcm : Nat.Coprime 19 m :=
    (Nat.Prime.coprime_iff_not_dvd (by norm_num : Nat.Prime 19)).mpr hm
  have hcmpow (k:ℕ) : Nat.Coprime (19^k) m := hcm.pow_left k
  rcases e with _ | k
  · simp only [pow_zero, one_mul] at hfac
    subst n
    rw [if_neg hm,a_mul_of_coprime 19 m hcm,a_nineteen_zero,zero_mul]
  · subst n
    have h19dvd : 19 ∣ 19^(k+1)*m := by
      refine dvd_mul_of_dvd_left ?_ m
      exact dvd_pow_self 19 (by omega)
    rw [if_pos h19dvd]
    have hp : (19*(19^(k+1)*m)) = (19^(k+2))*m := by
      simp only [pow_succ]
      ring
    have hd : (19^(k+1)*m)/19 = 19^k*m := by
      rw [show 19^(k+1)*m=19*(19^k*m) by
        simp [pow_succ]; ring]
      exact Nat.mul_div_cancel_left _ (by norm_num)
    calc
      a (19*(19^(k+1)*m)) = a (19^(k+2)*m) := by rw [hp]
      _ = a (19^(k+2))*a m := a_mul_of_coprime _ _ (hcmpow _)
      _ = ((-19:ℂ)*(a (19^k)))*(a m) := by rw [a_nineteen_local k]
      _ = (-19:ℂ)*(a ((19^(k+1)*m)/19)) := by
        rw [hd,a_mul_of_coprime _ _ (hcmpow k)]
        ring

#print axioms actual_E2605_full_Hecke19_coefficient_recursion
end GPT6HardTrace
