import FullCoreProbe
/-! DIRECT FULL BIRCH--SWINNERTON-DYER KERNEL STRIKE.
NOT A SUPPORT LEMMA. Try to prove the exact missing nonconditional
analytic moment, special BSD, and UNIVERSAL original formal target.
Negative file, no sorry, no custom axiom. Exit1 is truthful. -/
namespace FullBSDDirect
open CrossCloseMorning CrossCloseKummerFp CrossCloseKrull
open WeierstrassCurve WeierstrassCurve.Affine
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

-- ORIGINAL concrete arithmetic-to-analytic theorem.
theorem E2605_first_Mellin_moment_vanishes :
    FearlessExplicitClose.H 1=0 := by
  have hRank := FearlessClose2605Final.rank_exact
  have hAux := GPT6ActualAuxProduct.true_aux80755_zero_order
  have hKummer := CrossCloseCM3.actualH71Kummer_injective
  have hPrimes := CrossCloseFixedField.actual_E2605_one_field_infinitely_many_distinct_rational_primes
  have hLoc := GPT6ActualAuxProduct.actual_E2605_E80755_twist_product_full_analytic_gate
  first | exact? | aesop | simp_all

-- Original actual E2605 BSD theorem, NOT a new restricted surrogate.
theorem E2605_original_WeakBSD :
    WeierstrassCurve.Affine.NumberField.WeakBSD
      (FearlessSquarefreeAnalytic.W 2605).toAffine := by
  apply FearlessExplicitClose.rank3_of_first_third
  · exact E2605_first_Mellin_moment_vanishes
  · exact GPT6HardClose.E2605_third_moment_ne_zero

-- EXACT original universal conjecture: for arbitrary elliptic E/Q.
theorem UNIVERSAL_original_weakBSD :
    type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  intro E hE
  first | exact? | aesop

#print axioms E2605_first_Mellin_moment_vanishes
#print axioms E2605_original_WeakBSD
#print axioms UNIVERSAL_original_weakBSD
end FullBSDDirect
