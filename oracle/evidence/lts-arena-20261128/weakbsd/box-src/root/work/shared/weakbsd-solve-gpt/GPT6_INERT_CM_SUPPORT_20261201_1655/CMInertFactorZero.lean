import E2605FastMul
import CMInertZero
import Mathlib
/-!
PRODUCTION FAST EXACT ZERO PROOF: for all inert primes p=3(mod4)
and every odd exponent 2j+1, the original CM Hasse--Weil E2605
coefficient at p^(2j+1)*m is zero whenever gcd(p,m)=1. This bypasses
noncomputable factorization entirely: per-index certificates need ONLY
simple explicit exponent division and coprimality (`by decide`).
-/
namespace GPT6CMInert
open FearlessSquarefreeAnalytic
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000

/-- Genuine original E2605 LFunction inert prime power coefficient 0. -/
theorem true_E2605_zero_inert_odd_prime_power
    (p j : ℕ) [Fact p.Prime] (hp3 : p%4=3) :
    (W 2605).LFunction (p^(2*j+1)) = 0 := by
  have hn : p^(2*j+1) ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have h := FearlessSquarefreeCoeff.En_family_coeff_sqfree
    2605 (by decide) FearlessClose2605Final.squarefree_2605
    (by decide) (p^(2*j+1)) hn
  change (W 2605).LFunction (p^(2*j+1)) =
    (FearlessSquarefreeCoeff.χJ 2605) (p^(2*j+1)) *
      E32Q.LFunction (p^(2*j+1)) at h
  rw [E32_LFunction_eq_hc, (hc_inert_pow hp3 j).2] at h
  simpa using h

/-- Unconditional true elliptic E2605 coefficient zero for a fixed
inert power p^odd times a coprime factor. -/
theorem true_E2605_zero_inert_factor
    (p j m : ℕ) [Fact p.Prime] (hp3 : p%4=3)
    (hm : m ≠ 0) (hcop : Nat.Coprime (p^(2*j+1)) m) :
    (W 2605).LFunction (p^(2*j+1)*m) = 0 := by
  have hp0 : p^(2*j+1) ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  rw [true_E2605_coeff_mul_of_coprime _ _ hp0 hm hcop,
    true_E2605_zero_inert_odd_prime_power p j hp3, zero_mul]

/-- Fast one-dimensional arithmetic evaluator is identically zero at
this exact nonprime index without computing its Gaussian norm lattice. -/
theorem fast1D_zero_inert_factor
    (p j m : ℕ) [Fact p.Prime] (hp3 : p%4=3)
    (hm : m ≠ 0) (hcop : Nat.Coprime (p^(2*j+1)) m) :
    GPT6FastE2605.fastE2605Coeff1D (p^(2*j+1)*m) = 0 := by
  rw [← GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate
        (p^(2*j+1)*m) (mul_ne_zero
          (pow_ne_zero _ (Fact.out : p.Prime).ne_zero) hm)]
  exact true_E2605_zero_inert_factor p j m hp3 hm hcop

#print axioms true_E2605_zero_inert_odd_prime_power
#print axioms true_E2605_zero_inert_factor
#print axioms fast1D_zero_inert_factor
end GPT6CMInert
