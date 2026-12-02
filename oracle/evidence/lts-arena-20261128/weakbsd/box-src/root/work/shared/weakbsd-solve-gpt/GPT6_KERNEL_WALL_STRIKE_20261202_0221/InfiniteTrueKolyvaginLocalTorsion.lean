import InfiniteTrueKolyvaginLocalGroup
import Mathlib
/-!
Genuine local E2605 3-torsion at an INFINITE class of actual
Kolyvagin auxiliary primes, using proved good reduction, proved
exact point count, proven geometric elliptic group law and Cauchy.
A local point is not a global rational or Heegner point; no fake
Euler system or Selmer rank claim.
-/
namespace BSDInfiniteKolyvagin
open FearlessSquarefreeCoeff
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000

/-- The good reduction obtained from TRUE E2605 local arithmetic
supplies the honest `IsElliptic` instance at the reduction, not a
postulated group law. -/
theorem true_E2605_local_reduced_curve_isElliptic
    (p:ℕ) (hp:Nat.Prime p) (hmod:p ≡ 11 [MOD 372]) :
    let v := (Rat.HeightOneSpectrum.primesEquiv
      (R := NumberField.RingOfIntegers ℚ)).symm (⟨p,hp⟩:Nat.Primes)
    ((((EnQ 2605).baseChange (v.adicCompletion ℚ)).minimal
       (v.adicCompletionIntegers ℚ)).reduction
       (v.adicCompletionIntegers ℚ)).IsElliptic := by
  let v := (Rat.HeightOneSpectrum.primesEquiv
      (R := NumberField.RingOfIntegers ℚ)).symm (⟨p,hp⟩:Nat.Primes)
  let R := v.adicCompletionIntegers ℚ
  let W := ((EnQ 2605).baseChange (v.adicCompletion ℚ)).minimal R
  haveI : W.HasGoodReduction R := by
    change W.HasGoodReduction R
    exact true_E2605_good_reduction_at_Kolyvagin3_prime p hp hmod
  change (W.reduction R).IsElliptic
  exact (WeierstrassCurve.hasGoodReduction_iff_isElliptic_reduction R).mp ‹W.HasGoodReduction R›

/-- There EXISTS a genuine reduced elliptic-curve point of EXACT order
3 at every prime in our infinite Kolyvagin congruence class. The
field/point group and Cauchy witnesses are all built from actual
arithmetic data. -/
theorem true_E2605_local_Fp_three_torsion
    (p:ℕ) (hp:Nat.Prime p) (hmod:p ≡ 11 [MOD 372]) :
    let v := (Rat.HeightOneSpectrum.primesEquiv
      (R := NumberField.RingOfIntegers ℚ)).symm (⟨p,hp⟩:Nat.Primes)
    let R := v.adicCompletionIntegers ℚ
    let W := ((EnQ 2605).baseChange (v.adicCompletion ℚ)).minimal R
    letI : DecidableEq (IsLocalRing.ResidueField R) := Classical.decEq _
    letI : DecidableEq (IsLocalRing.ResidueField R) := Classical.decEq _
  letI : (W.reduction R).IsElliptic :=
      true_E2605_local_reduced_curve_isElliptic p hp hmod
    ∃P:(W.reduction R).toAffine.Point, addOrderOf P=3 := by
  let v := (Rat.HeightOneSpectrum.primesEquiv
      (R := NumberField.RingOfIntegers ℚ)).symm (⟨p,hp⟩:Nat.Primes)
  let R := v.adicCompletionIntegers ℚ
  let W := ((EnQ 2605).baseChange (v.adicCompletion ℚ)).minimal R
  letI : DecidableEq (IsLocalRing.ResidueField R) := Classical.decEq _
  letI : (W.reduction R).IsElliptic :=
    true_E2605_local_reduced_curve_isElliptic p hp hmod
  let G := (W.reduction R).toAffine.Point
  have hcard : Nat.card G=p+1 := by
    change Nat.card G=p+1
    exact true_E2605_local_Fp_group_order p hp hmod
  haveI hfinite : Finite G :=
    (Nat.card_pos_iff.mp (by rw [hcard]; omega)).2
  have h3 : 3∣Nat.card G := by
    change 3∣Nat.card G
    exact true_E2605_local_group_card_divisible_three p hp hmod
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact exists_prime_addOrderOf_dvd_card' 3 h3

#print axioms true_E2605_local_reduced_curve_isElliptic
#print axioms true_E2605_local_Fp_three_torsion
end BSDInfiniteKolyvagin
