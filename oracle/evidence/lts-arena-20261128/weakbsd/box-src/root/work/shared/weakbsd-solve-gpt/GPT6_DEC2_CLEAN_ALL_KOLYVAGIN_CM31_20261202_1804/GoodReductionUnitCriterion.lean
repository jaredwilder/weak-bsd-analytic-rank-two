import TrueCM31LocalCompletedValue
import Mathlib
/-!
Native Mathlib Weierstrass good-reduction theorem: an integral
Weierstrass model whose actual local DVR discriminant has valuation
ONE is automatically MINIMAL (no smaller discriminant valuation is
possible), and thus it is a genuine `HasGoodReduction` model.
No external assumptions beyond honest integral model and val Δ=1.
-/
namespace GPT6CM31TrueMaximalOrderBridge
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

/-- Missing `IsMinimal` bridge: a model with integral coefficients and
locally unit discriminant is already a minimal model. The real
formal `MaximalFor` definition is discharged here, not postulated. -/
theorem true_integral_model_unit_discriminant_is_minimal
  {R F:Type*} [CommRing R] [IsDomain R]
  [IsDiscreteValuationRing R] [Field F] [Algebra R F]
  [IsFractionRing R F] (W:WeierstrassCurve F)
  [W.IsIntegral R]
  (hv : ((IsDiscreteValuationRing.maximalIdeal R).valuation F) W.Δ=1) :
  W.IsMinimal R := by
  apply WeierstrassCurve.IsMinimal.mk
  constructor
  · simpa only [one_smul] using
       (inferInstance : W.IsIntegral R)
  · intro C hC _
    have he : WeierstrassCurve.valuation_Δ_aux R W =
        ⟨1,le_refl 1⟩ := by
      apply Subtype.ext
      rw [WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral]
      exact hv
    simp only [one_smul,he]
    exact (WeierstrassCurve.valuation_Δ_aux R (C • W)).property

/-- The actual mathlib `HasGoodReduction` from honest integral model
and unit discriminant in the complete DVR. This is the exact class
used in `WeierstrassCurve.localPolynomial` definition. -/
theorem true_integral_model_unit_discriminant_HAS_GOOD_REDUCTION
  {R F:Type*} [CommRing R] [IsDomain R]
  [IsDiscreteValuationRing R] [Field F] [Algebra R F]
  [IsFractionRing R F] (W:WeierstrassCurve F)
  [W.IsIntegral R]
  (hv : ((IsDiscreteValuationRing.maximalIdeal R).valuation F) W.Δ=1) :
  W.HasGoodReduction R := by
  letI : W.IsMinimal R :=
    true_integral_model_unit_discriminant_is_minimal W hv
  exact WeierstrassCurve.HasGoodReduction.mk hv

#print axioms true_integral_model_unit_discriminant_is_minimal
#print axioms true_integral_model_unit_discriminant_HAS_GOOD_REDUCTION
end GPT6CM31TrueMaximalOrderBridge
