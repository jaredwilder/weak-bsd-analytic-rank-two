import InfiniteTrueKolyvaginLocalTorsion
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib
/-!
Real prime supply simultaneously satisfying: E2605 good reduction,
Gaussian CM inertia, K=Q(sqrt(-31)) inertia, K'=Q(sqrt(-71)) inertia,
3 || #E2605(F_p) and the true original Hasse–Weil a_p=0.
Exact modulus M=lcm(4*3*31,9,4*71)=237708.
This verifies auxiliary selection without pretending it supplies
Kolyvagin global Galois classes, reciprocity, or Gross–Zagier.
-/
namespace MorningCM71Selection
open BSDInfiniteKolyvagin FearlessSquarefreeAnalytic
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000

private theorem h11_inert71 : jacobiSym (-71 : ℤ) 11 = -1 := by
  decide +kernel

/-- Strong CM71 prime progression refines the true CM31 Heegner prime
selection, and has exactly one factor of 3 in p+1. -/
theorem progression_refines_old (p:ℕ) (hmod:p ≡ 11 [MOD 237708]) :
  p ≡ 11 [MOD 372] ∧ p % 284=11 ∧ p%9=2 ∧
  3∣p+1 ∧ ¬9∣p+1 := by
  have h : p%237708=11 := by simpa [Nat.ModEq] using hmod
  constructor
  · change p%372=11
    omega
  constructor
  · omega
  constructor
  · omega
  constructor
  · omega
  · omega

/-- True quadratic CM71 symbol, not merely a table of residue classes. -/
theorem true_CM71_inertness (p:ℕ) (hmod:p ≡ 11 [MOD 237708]) :
    jacobiSym (-71:ℤ) p = -1 := by
  have h := progression_refines_old p hmod
  have hodd: Odd p := Nat.odd_iff.mpr (by omega)
  rw [jacobiSym.mod_right (-71:ℤ) hodd]
  have he : p%(4*(-71:ℤ).natAbs)=11 := by
    change p%284=11
    exact h.2.1
  rw [he]
  exact h11_inert71

/-- Genuine original E2605 Kolyvagin p3 arithmetic, now for BOTH
CM quadratic fields and *exactly* a single factor of 3 in p+1. -/
theorem true_two_field_p3_local_selection (p:ℕ) (hp:p.Prime)
    (hmod:p ≡ 11 [MOD 237708]) :
  GPT6OddPrimeDivision.isTrueKolyvagin3Candidate p ∧
  jacobiSym (-71:ℤ) p = -1 ∧
  3∣p+1 ∧ ¬9∣p+1 := by
  obtain ⟨h372,_,_,h3,h9⟩ := progression_refines_old p hmod
  exact ⟨every_prime_11_mod_372_is_true_Kolyvagin3_candidate p hp h372,
    true_CM71_inertness p hmod, h3, h9⟩

/-- Infinite true E2605 prime supply satisfying ALL three independent
selection constraints (Gaussian, CM31, CM71) and v3(p+1)=1. -/
theorem infinitely_many_two_field_p3_local_primes :
  Set.Infinite {p:ℕ | p.Prime ∧
    GPT6OddPrimeDivision.isTrueKolyvagin3Candidate p ∧
    jacobiSym (-71:ℤ) p = -1 ∧ 3∣p+1 ∧ ¬9∣p+1} := by
  have hdir : Set.Infinite {p:ℕ | p.Prime ∧ p ≡ 11 [MOD 237708]} :=
    Nat.infinite_setOfPred_prime_and_modEq (by norm_num : 237708≠0)
       (by decide : Nat.Coprime 11 237708)
  apply hdir.mono
  intro p h
  exact ⟨h.1, true_two_field_p3_local_selection p h.1 h.2⟩

/-- Actual reduced elliptic group cardinal is p+1, in particular
3 divides its cardinal but 9 does not. This is stronger than merely
proving existence of a reduced point of order three. -/
theorem true_CM71_E2605_reduced_order_exact_three (p:ℕ) (hp:p.Prime)
    (hmod:p ≡ 11 [MOD 237708]) :
    let v := (Rat.HeightOneSpectrum.primesEquiv
      (R := NumberField.RingOfIntegers ℚ)).symm (⟨p,hp⟩:Nat.Primes)
    let R := v.adicCompletionIntegers ℚ
    let W := ((FearlessSquarefreeCoeff.EnQ 2605).baseChange (v.adicCompletion ℚ)).minimal R
    Nat.card ((W.reduction R).toAffine.Point)=p+1 ∧
    3∣Nat.card ((W.reduction R).toAffine.Point) ∧
    ¬9∣Nat.card ((W.reduction R).toAffine.Point) := by
  let v := (Rat.HeightOneSpectrum.primesEquiv
    (R := NumberField.RingOfIntegers ℚ)).symm (⟨p,hp⟩:Nat.Primes)
  let R := v.adicCompletionIntegers ℚ
  let W := ((FearlessSquarefreeCoeff.EnQ 2605).baseChange (v.adicCompletion ℚ)).minimal R
  have h372 := (progression_refines_old p hmod).1
  have hcard := true_E2605_local_Fp_group_order p hp h372
  have h3 := (progression_refines_old p hmod).2.2.2.1
  have h9 := (progression_refines_old p hmod).2.2.2.2
  change Nat.card (W.reduction R).toAffine.Point=p+1 at hcard
  exact ⟨hcard,by rw [hcard]; exact h3,by rw [hcard]; exact h9⟩

/-- Arbitrarily large true E2605 p3 Heegner selection primes with
CM71 inertness and exactly one local 3 factor. -/
theorem always_larger_two_field_p3_local_prime (B:ℕ) :
  ∃p>B, p.Prime ∧ GPT6OddPrimeDivision.isTrueKolyvagin3Candidate p ∧
    jacobiSym (-71:ℤ) p = -1 ∧ 3∣p+1 ∧ ¬9∣p+1 := by
  obtain ⟨p,hp,hprime,hmod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq B (q:=237708) (a:=11)
      (by norm_num) (by decide : Nat.Coprime 11 237708)
  exact ⟨p,hp,hprime,true_two_field_p3_local_selection p hprime hmod⟩

#print axioms progression_refines_old
#print axioms true_CM71_inertness
#print axioms true_two_field_p3_local_selection
#print axioms infinitely_many_two_field_p3_local_primes
#print axioms true_CM71_E2605_reduced_order_exact_three
#print axioms always_larger_two_field_p3_local_prime
end MorningCM71Selection
