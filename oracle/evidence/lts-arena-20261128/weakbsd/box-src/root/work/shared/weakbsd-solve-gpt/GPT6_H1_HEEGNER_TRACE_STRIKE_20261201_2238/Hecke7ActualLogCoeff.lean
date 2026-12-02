import Hecke7InfiniteSeries
import Mathlib
/-!
PRODUCTION weight-two p=7 Hecke recurrence for the ORIGINAL actual
normalized elliptic LOG coefficient a_n/n. Distinguishes n=0,
indices divisible by7, and all other n. This closes the missing
normalization between Euler factor and Eichler integral.
-/
namespace GPT6HardTrace
open Complex GPT6HardGZK
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

noncomputable def logc (n:ℕ) : ℂ :=
  if n=0 then 0 else a n / (n:ℂ)

theorem true_E2605_log_coeff_seven_recursion (n:ℕ) :
  (7:ℂ)*logc (7*n) = if 7∣n then -(logc (n/7)) else 0 := by
  by_cases hn:n=0
  · subst n
    simp [logc]
  by_cases hd : 7∣n
  · obtain ⟨k,rfl⟩:=hd
    have hk:k≠0 := by
      intro hz
      exact hn (by simp [hz])
    have hfull := actual_E2605_full_Hecke7_coefficient_recursion
      (7*k) (mul_ne_zero (by norm_num) hk)
    have he : a (7*(7*k)) = (-7:ℂ)*a k := by
      rw [hfull,if_pos (dvd_mul_right 7 k)]
      rw [show (7*k)/7=k by
        exact Nat.mul_div_cancel_left _ (by norm_num)]
    rw [if_pos (dvd_mul_right 7 k)]
    simp only [logc,show 7*(7*k)≠0 by omega,show k≠0 by exact hk,if_false]
    rw [show (7*k)/7=k by
      exact Nat.mul_div_cancel_left _ (by norm_num),he]
    simp only [if_neg hk]
    push_cast
    field_simp [show (k:ℂ)≠0 by exact_mod_cast hk]
  · rw [if_neg hd]
    have he := actual_E2605_full_Hecke7_coefficient_recursion n hn
    rw [if_neg hd] at he
    simp only [logc,show 7*n≠0 by omega,if_false,he]
    ring

#print axioms true_E2605_log_coeff_seven_recursion
end GPT6HardTrace
