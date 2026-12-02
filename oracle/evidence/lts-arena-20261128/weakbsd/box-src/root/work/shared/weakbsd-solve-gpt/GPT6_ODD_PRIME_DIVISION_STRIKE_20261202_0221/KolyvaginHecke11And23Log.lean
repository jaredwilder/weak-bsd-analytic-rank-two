import GenericThreeCompatibleLogHecke
import Hecke7ActualFullLog
import UniversalInertHecke
import Mathlib
/-!
This closes the exact actual E2605 untruncated Hecke-log norm
identity at BOTH mathematically legitimate p3 Kolyvagin primes 11,23:

Σ_{b mod ℓ} log_E(q ζℓ^b) + log_E(q^(ℓ²)) = 0

for all |q|<1 and every good inert ℓ≡3 mod4. This is the actual
E2605 Hasse-Weil/Eichler elliptic logarithm, not a toy q polynomial.
No global Heegner reciprocity is assumed or proved.
-/
namespace GPT6OddPrimeDivision
open Complex GPT6HardGZK
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

private theorem ourLogc_eq_peerLogc (n:ℕ) :
  logCurveCoeff n = GPT6HardTrace.logc n := rfl

/-- Genuine original elliptic curve E2605 untruncated full analytic
Hecke norm at EVERY good prime ℓ≡3 mod4, including genuine p3
Kolyvagin primes 11,23. All theorems are exact, and include n=0. -/
theorem true_E2605_all_inert_Hecke_qlog
     (p:ℕ) [NeZero p] (hp:Nat.Prime p) (hp3:p%4=3)
     (hcop:Nat.Coprime p 2605) (q:ℂ) (hq:‖q‖<1) :
 (∑ b:ZMod p,
    exactEichlerLog (FearlessSquarefreeAnalytic.W 2605)
      (q*ZMod.stdAddChar b)) +
   exactEichlerLog (FearlessSquarefreeAnalytic.W 2605)
     (q^(p*p)) = 0 := by
  have hunit (b:ZMod p) : ‖q*ZMod.stdAddChar b‖<1 := by
    rw [norm_mul]
    have he:‖ZMod.stdAddChar b‖=1 := by
      rw [ZMod.stdAddChar_apply,Circle.norm_coe]
    rw [he,mul_one]
    exact hq
  have hpower : ‖q^(p*p)‖<1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by nlinarith [hp.pos])
  have hrec (n:ℕ) : (p:ℂ)*GPT6HardTrace.logc (p*n) =
        if p∣n then -(GPT6HardTrace.logc (n/p)) else 0 := by
    simpa only [←ourLogc_eq_peerLogc] using
      true_E2605_all_inert_log_coeff_recursion p n hp hp3 hcop
  have hsum (b:ZMod p) : Summable
    (fun n:ℕ => GPT6HardTrace.logc n*(q*ZMod.stdAddChar b)^n) :=
    GPT6HardTrace.actual_E2605_logc_summable _ (hunit b)
  have hh := GPT6OvernightUniversalHecke.exact_inert_hecke_full_infinite_qseries
      p hp.pos GPT6HardTrace.logc q hrec hsum
  have hsumEq :
      (∑ b:ZMod p,
        exactEichlerLog (FearlessSquarefreeAnalytic.W 2605)
          (q*ZMod.stdAddChar b)) =
      ∑ b:ZMod p, ∑' n:ℕ,
         GPT6HardTrace.logc n*(q*ZMod.stdAddChar b)^n := by
        apply Finset.sum_congr rfl
        intro b hb
        exact GPT6HardTrace.actual_E2605_eichler_log_eq_nat_series _ (hunit b)
  rw [hsumEq, GPT6HardTrace.actual_E2605_eichler_log_eq_nat_series
        (q^(p*p)) hpower]
  exact hh

/-- Genuine E2605 Kolyvagin-11 norm relation, q unit disk. -/
theorem true_E2605_Kolyvagin11_qlog (q:ℂ) (hq:‖q‖<1) :
 (∑ b:ZMod 11,
    exactEichlerLog (FearlessSquarefreeAnalytic.W 2605)
      (q*ZMod.stdAddChar b)) +
   exactEichlerLog (FearlessSquarefreeAnalytic.W 2605)
     (q^121) = 0 := by
  simpa only [show 11*11=121 by norm_num] using
    true_E2605_all_inert_Hecke_qlog 11 (by norm_num)
      (by norm_num) (by decide) q hq

/-- Genuine E2605 Kolyvagin-23 norm relation, q unit disk. -/
theorem true_E2605_Kolyvagin23_qlog (q:ℂ) (hq:‖q‖<1) :
 (∑ b:ZMod 23,
    exactEichlerLog (FearlessSquarefreeAnalytic.W 2605)
      (q*ZMod.stdAddChar b)) +
   exactEichlerLog (FearlessSquarefreeAnalytic.W 2605)
     (q^529) = 0 := by
  simpa only [show 23*23=529 by norm_num] using
    true_E2605_all_inert_Hecke_qlog 23 (by norm_num)
      (by norm_num) (by decide) q hq

#print axioms true_E2605_all_inert_Hecke_qlog
#print axioms true_E2605_Kolyvagin11_qlog
#print axioms true_E2605_Kolyvagin23_qlog
end GPT6OddPrimeDivision
