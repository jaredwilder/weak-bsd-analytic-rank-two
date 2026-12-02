import KolyvaginPrime11And23
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib
/-!
INFINITELY MANY GENUINE ELIGIBLE p=3 KOLYVAGIN SELECTION PRIMES
for original E2605 and K=Q(sqrt(-31)), not merely sample 11 and 23.
All primes in one Dirichlet progression 11 (mod 372) are simultaneously
good for the elliptic curve, inert in K, satisfy 3|(p+1), and have
ACTUAL a_p(E2605)=0. True global Selmer, Heegner reciprocity and
Euler-system nonzero seed remain separate major open obligations.
-/
namespace BSDInfiniteKolyvagin
open FearlessSquarefreeAnalytic
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000

private theorem h11_inert : jacobiSym (-31:ℤ) 11 = -1 := by
  decide +kernel

/-- Arithmetic progression 11 mod 372 has all REQUIRED inertial signs;
372=4*3*31, simultaneously realizing p=3 Selmer congruence and
CM discriminant -31 residue arithmetic. -/
theorem true_kolyvagin_congruences (p:ℕ) (hmod:p ≡ 11 [MOD 372]) :
  p%4=3 ∧ p%3=2 ∧ p%124=11 ∧ p≠2 ∧ p≠5 ∧ p≠521 := by
  have he : p%372=11 := by simpa [Nat.ModEq] using hmod
  omega

/-- True Heegner quadratic field K=-31 inertness for an ENTIRE
infinite Dirichlet arithmetic progression, not just finite tests. -/
theorem true_inert31_for_progression (p:ℕ) (hmod:p ≡ 11 [MOD 372]) :
    jacobiSym (-31:ℤ) p = -1 := by
  have hp := true_kolyvagin_congruences p hmod
  have hodd : Odd p := Nat.odd_iff.mpr (by omega)
  rw [jacobiSym.mod_right (-31:ℤ) hodd]
  have he : p%(4*(-31:ℤ).natAbs)=11 := by
    change p%124=11
    exact hp.2.2.1
  rw [he]
  exact h11_inert

/-- Original full E2605 Fourier and arithmetic candidate constraints,
true for ALL primes in the progression. No surrogate CM form. -/
theorem every_prime_11_mod_372_is_true_Kolyvagin3_candidate
    (p:ℕ) (hp:Nat.Prime p) (hmod:p ≡ 11 [MOD 372]) :
    GPT6OddPrimeDivision.isTrueKolyvagin3Candidate p := by
  obtain ⟨hp4,hp3,hp124,hp2,hp5,hp521⟩ := true_kolyvagin_congruences p hmod
  have hbad : ¬p∣(2*5*521:ℕ) := by
    intro h
    have hor : p∣(2:ℕ) ∨ p∣5 ∨ p∣521 := by
      simpa only [hp.dvd_mul, or_assoc] using h
    rcases hor with h2|h5|h521
    · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 2)).mp h2)
    · exact hp5 ((Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 5)).mp h5)
    · exact hp521 ((Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 521)).mp h521)
  have h3 : 3∣p+1 := by omega
  have hcoeff : (W 2605).LFunction p=0 :=
    GPT6CM.E2605_LFunction_support_one_mod_four p hp.ne_zero (by omega)
  exact ⟨hp,hbad,h3,true_inert31_for_progression p hmod,hcoeff⟩

/-- Infinite supply of ACTUAL Kolyvagin arithmetic selection primes.
This eliminates finite-search/prime-supply as an obstacle to the
p=3 Heegner Euler-system programme, but not the deep descent theorem. -/
theorem infinitely_many_TRUE_E2605_Kolyvagin3_primes :
    Set.Infinite {p:ℕ | GPT6OddPrimeDivision.isTrueKolyvagin3Candidate p} := by
  have hdir : Set.Infinite {p:ℕ | p.Prime ∧ p ≡ 11 [MOD 372]} :=
    Nat.infinite_setOfPred_prime_and_modEq (by norm_num : 372≠0)
      (by decide : Nat.Coprime 11 372)
  apply hdir.mono
  intro p hp
  exact every_prime_11_mod_372_is_true_Kolyvagin3_candidate p hp.1 hp.2

/-- Arbitrarily large, independently selected genuine Kolyvagin
p=3 auxiliary primes for actual E2605, formalized using Dirichlet. -/
theorem always_larger_TRUE_E2605_Kolyvagin3_prime (N:ℕ) :
    ∃p>N, GPT6OddPrimeDivision.isTrueKolyvagin3Candidate p := by
  obtain ⟨p,hp,hprime,hmod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq N (q:=372) (a:=11)
      (by norm_num) (by decide : Nat.Coprime 11 372)
  exact ⟨p,hp,every_prime_11_mod_372_is_true_Kolyvagin3_candidate p hprime hmod⟩

#print axioms true_kolyvagin_congruences
#print axioms true_inert31_for_progression
#print axioms every_prime_11_mod_372_is_true_Kolyvagin3_candidate
#print axioms infinitely_many_TRUE_E2605_Kolyvagin3_primes
#print axioms always_larger_TRUE_E2605_Kolyvagin3_prime
end BSDInfiniteKolyvagin
