import InfiniteTrueKolyvaginLocalGroup
import Mathlib
/-!
Cauchy local group consequence at infinitely many true E2605
p=3 auxiliary primes: actual Fp reduction contains a NONZERO point
of EXACT additive order 3. This is a true rational reduction group,
not an assumed Frobenius eigenspace or nonexistent global descent.
-/
namespace BSDInfiniteKolyvagin
open FearlessSquarefreeCoeff
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000

/-- The arithmetic reduction at a Kolyvagin3 prime truly contains a
nonzero point of exact order 3: one local ingredient of the Selmer
construction is thus proved rather than postulated. -/
theorem true_E2605_local_Fp_three_torsion (p:ℕ)
    (hp:Nat.Prime p) (hmod:p ≡ 11 [MOD 372]) :
    let v := (Rat.HeightOneSpectrum.primesEquiv
      (R := NumberField.RingOfIntegers ℚ)).symm (⟨p,hp⟩:Nat.Primes)
    ∃ P : ((((EnQ 2605).baseChange (v.adicCompletion ℚ)).minimal
       (v.adicCompletionIntegers ℚ)).reduction
       (v.adicCompletionIntegers ℚ)).toAffine.Point,
       addOrderOf P = 3 := by
  let v := (Rat.HeightOneSpectrum.primesEquiv
      (R := NumberField.RingOfIntegers ℚ)).symm (⟨p,hp⟩:Nat.Primes)
  let R := v.adicCompletionIntegers ℚ
  let W := ((EnQ 2605).baseChange (v.adicCompletion ℚ)).minimal R
  let G := (W.reduction R).toAffine.Point
  haveI hgood : W.HasGoodReduction R := by
    change W.HasGoodReduction R
    exact true_E2605_good_reduction_at_Kolyvagin3_prime p hp hmod
  haveI hell : (W.reduction R).IsElliptic :=
    (WeierstrassCurve.hasGoodReduction_iff_isElliptic_reduction R).mp hgood
  have hcard : Nat.card G = p+1 := by
    change Nat.card G = p+1
    exact true_E2605_local_Fp_group_order p hp hmod
  haveI hfinite : Finite G :=
    (Nat.card_pos_iff.mp (by rw [hcard]; omega)).2
  have h3 : 3∣Nat.card G := by
    change 3∣Nat.card G
    exact true_E2605_local_group_card_divisible_three p hp hmod
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact exists_prime_addOrderOf_dvd_card' 3 h3


#print axioms true_E2605_local_Fp_three_torsion
end BSDInfiniteKolyvagin
