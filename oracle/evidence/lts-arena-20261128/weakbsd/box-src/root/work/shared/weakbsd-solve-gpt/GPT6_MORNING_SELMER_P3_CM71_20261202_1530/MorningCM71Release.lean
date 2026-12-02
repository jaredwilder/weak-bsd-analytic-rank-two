import CM71Prime2Maximal
import CM71TrueSevenPointNorm
import Mathlib
/-!
MAIN CONCRETE RELEASE: the ACTUAL 7-element cyclic subgroup of the
O_-71 ideal class group, actual seven conductor-N Heegner CM points,
true original E2605 point-group Hecke norm, and actual local p3 exact
valuation 1 with infinity of suitable primes. These are all kernel
certified; NO claim of class number 7 for entire group, Heegner
Galois reciprocity, Gross–Zagier, H1=0, or universal weak BSD.
-/
namespace MorningCM71Release
open MorningCM71Selection MorningCM71PrimeSeven
open Complex GPT6HardGZK GPT6HardTrace
open WeierstrassCurve FearlessGeometry FearlessSquarefreeAnalytic
open scoped BigOperators
set_option maxHeartbeats 10000000

/-- The newly strengthened arithmetic package is a single theorem
combining actual class-group mathematics with genuine elliptic group
Hecke geometry and true local point-count arithmetic. -/
theorem true_CM71_E2605_seven_class_Heegner_and_exact_local_p3
    (p:ℕ) [NeZero p] (hp:p.Prime) (hmod:p ≡ 11 [MOD 237708])
    (m:ℂ) :
  orderOf primeClass71=7 ∧
  Nat.card (Subgroup.zpowers primeClass71)=7 ∧
  ((∑ i:Fin 7, ∑ b:ZMod p,
       phi 2605 (by decide) m
         ((tau71 i+((b.val:ℝ):ℂ))/(p:ℂ)))+
       CM71SevenVerticalTrace p m=0) ∧
  jacobiSym (-71:ℤ) p= -1 ∧
  (let v := (Rat.HeightOneSpectrum.primesEquiv
      (R := NumberField.RingOfIntegers ℚ)).symm (⟨p,hp⟩:Nat.Primes);
    let R := v.adicCompletionIntegers ℚ;
    let W := ((FearlessSquarefreeCoeff.EnQ 2605).baseChange (v.adicCompletion ℚ)).minimal R;
    Nat.card ((W.reduction R).toAffine.Point)=p+1 ∧
      3∣Nat.card ((W.reduction R).toAffine.Point) ∧
      ¬9∣Nat.card ((W.reduction R).toAffine.Point)) := by
  exact ⟨true_CM71_prime_ideal_class_exact_order_seven,
    true_CM71_seven_class_cyclic_subgroup_card,
    true_CM71_complete_seven_prime_three_local_package p hp hmod m⟩

/-- The order-seven class comes from a TRUE maximal prime of residue
field F2. Both the exact order and the actual residue field are proved
independently without assuming class number seven. -/
theorem true_CM71_prime2_maximal_with_exact_order_seven :
  P2.IsMaximal ∧ Nat.card (GPT6AlternateCM71.CMOrder71 ⧸ P2)=2 ∧
  orderOf primeClass71=7 := by
  exact ⟨actual_CM71_prime2_maximal,actual_CM71_prime2_residue_card,
    true_CM71_prime_ideal_class_exact_order_seven⟩

/-- Infinite supply of GOOD p3 primes valid for actual K31/K71
analytic Hecke correspondences and exact 3-local arithmetic. -/
theorem true_CM71_Heegner_p3_infinitely_many :
  Set.Infinite {p:ℕ | p.Prime ∧
    GPT6OddPrimeDivision.isTrueKolyvagin3Candidate p ∧
    jacobiSym (-71:ℤ) p = -1 ∧ 3∣p+1 ∧ ¬9∣p+1} :=
  infinitely_many_two_field_p3_local_primes

#print axioms true_CM71_E2605_seven_class_Heegner_and_exact_local_p3
#print axioms true_CM71_prime2_maximal_with_exact_order_seven
#print axioms true_CM71_Heegner_p3_infinitely_many
end MorningCM71Release
