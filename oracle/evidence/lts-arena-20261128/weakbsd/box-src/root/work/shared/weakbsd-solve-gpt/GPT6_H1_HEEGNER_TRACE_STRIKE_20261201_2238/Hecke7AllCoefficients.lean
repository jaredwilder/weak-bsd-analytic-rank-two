import Hecke7LocalEuler
import Mathlib
/-!
This is the actual full Hecke relation for E2605 at inert prime 7,
not just the local Euler prime-power identity. 7*n for EVERY natural
n gets expressed through n/7 by exact CM multiplicativity and the
factorization n=7^e*m. It is the necessary arithmetic input for a
true finite Hecke correspondence on the elliptic logarithm.
-/
namespace GPT6HardTrace
open Complex GPT6HardGZK
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

noncomputable def a (n:ℕ) : ℂ :=
  ((FearlessSquarefreeAnalytic.W 2605).LFunction n:ℂ)

private theorem a_mul_of_coprime (m n:ℕ) (hcop:Nat.Coprime m n) :
  a (m*n) = a m * a n := by
  unfold a
  rw [(WeierstrassCurve.LFunction_isMultiplicative
       (FearlessSquarefreeAnalytic.W 2605)).map_mul_of_coprime hcop]
  push_cast
  ring

private theorem a_seven_zero : a 7=0 := by
  convert actual_E2605_seven_odd_prime_power 0 using 1
  norm_num [a]

private theorem a_seven_local (k:ℕ) : a (7^(k+2))=(-7:ℂ)*(a (7^k)) :=
  actual_E2605_seven_local_euler_recursion k

/-- Genuine original E2605 Fourier coefficient satisfies the inert
Hecke recurrence for every n≠0; the bad divisor case is separated
rather than silently dropped. This is the exact a7=0 Hecke operator. -/
theorem actual_E2605_full_Hecke7_coefficient_recursion (n:ℕ) (hn:n≠0) :
  a (7*n) = if 7 ∣ n then (-7:ℂ)*(a (n/7)) else 0 := by
  obtain ⟨e,m,hm,hfac⟩ :=
    Nat.exists_eq_pow_mul_and_not_dvd hn 7 (by norm_num)
  have hcm : Nat.Coprime 7 m :=
    (Nat.Prime.coprime_iff_not_dvd (by norm_num : Nat.Prime 7)).mpr hm
  have hcmpow (k:ℕ) : Nat.Coprime (7^k) m := hcm.pow_left k
  rcases e with _ | k
  · simp only [pow_zero, one_mul] at hfac
    subst n
    rw [if_neg hm,a_mul_of_coprime 7 m hcm,a_seven_zero,zero_mul]
  · subst n
    have h7dvd : 7 ∣ 7^(k+1)*m := by
      refine dvd_mul_of_dvd_left ?_ m
      exact dvd_pow_self 7 (by omega)
    rw [if_pos h7dvd]
    have hp : (7*(7^(k+1)*m)) = (7^(k+2))*m := by
      simp only [pow_succ]
      ring
    have hd : (7^(k+1)*m)/7 = 7^k*m := by
      rw [show 7^(k+1)*m=7*(7^k*m) by
        simp [pow_succ]; ring]
      exact Nat.mul_div_cancel_left _ (by norm_num)
    calc
      a (7*(7^(k+1)*m)) = a (7^(k+2)*m) := by rw [hp]
      _ = a (7^(k+2))*a m := a_mul_of_coprime _ _ (hcmpow _)
      _ = ((-7:ℂ)*(a (7^k)))*(a m) := by rw [a_seven_local k]
      _ = (-7:ℂ)*(a ((7^(k+1)*m)/7)) := by
        rw [hd,a_mul_of_coprime _ _ (hcmpow k)]
        ring

#print axioms actual_E2605_full_Hecke7_coefficient_recursion
end GPT6HardTrace
