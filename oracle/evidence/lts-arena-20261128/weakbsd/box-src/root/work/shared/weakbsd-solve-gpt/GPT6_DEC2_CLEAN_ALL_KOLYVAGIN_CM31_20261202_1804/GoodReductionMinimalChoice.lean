import TrueCM31LocalCompletedGoodReduction
import Mathlib
/-!
Native Hasse-Weil LFunction chooses an arbitrary minimal model W.minimal R.
This lemma proves that when an ACTUAL model has unit discriminant and
already minimal, EVERY competing minimal model also has unit discriminant
and good reduction; no accidental identification of chosen minimal model
with the original curve is assumed.
-/
namespace GPT6CM31TrueMaximalOrderBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

/-- Genuine unit-discriminant good reduction is preserved by an
arbitrary chosen minimum of the Mathlib MaximalFor valuation order.
This removes the gap between a convenient known integral model and
the potentially different model selected in native LFunction. -/
theorem true_good_reduction_of_minimal_choice
  {R F:Type*} [CommRing R] [IsDomain R]
  [IsDiscreteValuationRing R] [Field F] [Algebra R F]
  [IsFractionRing R F] (W:WeierstrassCurve F)
  [W.HasGoodReduction R]
  (C:WeierstrassCurve.VariableChange F)
  [hCM : (C • W).IsMinimal R] :
  (C • W).HasGoodReduction R := by
  have hWint : W.IsIntegral R := inferInstance
  have hWval : ((IsDiscreteValuationRing.maximalIdeal R).valuation F) W.Δ=1 :=
    WeierstrassCurve.HasGoodReduction.goodReduction
  have heq : C⁻¹ • (C • W) = W := by
    rw [←mul_smul, inv_mul_cancel, one_smul]
  have hCA : (C⁻¹ • (C • W)).IsIntegral R := by
    rwa [heq]
  have hAux : WeierstrassCurve.valuation_Δ_aux R W =
      ⟨1,le_refl 1⟩ := by
    apply Subtype.ext
    rw [WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral]
    exact hWval
  have hle : WeierstrassCurve.valuation_Δ_aux R (C • W) ≤
      WeierstrassCurve.valuation_Δ_aux R (C⁻¹ • (C • W)) := by
    rw [heq, hAux]
    exact (WeierstrassCurve.valuation_Δ_aux R (C • W)).property
  have hrev : WeierstrassCurve.valuation_Δ_aux R
      (C⁻¹ • (C • W)) ≤ WeierstrassCurve.valuation_Δ_aux R (C • W) := by
    simpa only [one_smul] using
      (hCM.val_Δ_maximal.2 hCA (by simpa only [one_smul] using hle))
  have heqAux : WeierstrassCurve.valuation_Δ_aux R (C • W) =
      ⟨1,le_refl 1⟩ := by
    apply le_antisymm
    · exact (WeierstrassCurve.valuation_Δ_aux R (C • W)).property
    · rw [←hAux]
      rwa [heq] at hrev
  apply WeierstrassCurve.HasGoodReduction.mk
  have hV : ((IsDiscreteValuationRing.maximalIdeal R).valuation F) (C • W).Δ =1 := by
    rw [←WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral R (C • W)]
    exact congrArg Subtype.val heqAux
  exact hV

/-- The actual, CHOSEN Mathlib minimal model (used in the native
Hasse-Weil local Euler polynomial) has genuine HasGoodReduction if
the curve has any native good minimal model. -/
theorem true_good_reduction_of_mathlib_chosen_minimal_model
  {R F:Type*} [CommRing R] [IsDomain R]
  [IsDiscreteValuationRing R] [Field F] [Algebra R F]
  [IsFractionRing R F] (W:WeierstrassCurve F)
  [W.HasGoodReduction R] :
  (W.minimal R).HasGoodReduction R := by
  haveI : ((W.exists_isMinimal R).choose • W).IsMinimal R :=
    (W.exists_isMinimal R).choose_spec
  change ((W.exists_isMinimal R).choose • W).HasGoodReduction R
  exact true_good_reduction_of_minimal_choice W
    (W.exists_isMinimal R).choose

#print axioms true_good_reduction_of_minimal_choice
#print axioms true_good_reduction_of_mathlib_chosen_minimal_model
end GPT6CM31TrueMaximalOrderBridge
