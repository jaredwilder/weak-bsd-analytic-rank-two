import Mathlib

/-! /solve run 2, step 1 (/impossible) shot at the next wall: Mathlib's `minimal` is a `choose`, so to
use the a_p bridge on an explicit curve we must know when a given equation is ALREADY minimal.
Rung: an integral equation whose discriminant has valuation 1 is minimal (and so has good reduction). -/

namespace WeierstrassCurve

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

open IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum

theorem isMinimal_of_valuation_Δ_eq_one (W : WeierstrassCurve K) [hW : IsIntegral R W]
    (hΔ : IsDedekindDomain.HeightOneSpectrum.valuation K
      (IsDiscreteValuationRing.maximalIdeal R) W.Δ = 1) : IsMinimal R W := by
  refine ⟨⟨by simpa using hW, fun j _ _ => ?_⟩⟩
  have h1 : valuation_Δ_aux R ((1 : VariableChange K) • W) = ⟨1, le_rfl⟩ := by
    rw [one_smul]; ext; rw [valuation_Δ_aux_eq_of_isIntegral, hΔ]
  show valuation_Δ_aux R (j • W) ≤ valuation_Δ_aux R ((1 : VariableChange K) • W)
  rw [h1]
  exact (valuation_Δ_aux R (j • W)).2

theorem hasGoodReduction_of_valuation_Δ_eq_one (W : WeierstrassCurve K) [IsIntegral R W]
    (hΔ : IsDedekindDomain.HeightOneSpectrum.valuation K
      (IsDiscreteValuationRing.maximalIdeal R) W.Δ = 1) :
    @HasGoodReduction R _ _ _ K _ _ _ W := by
  haveI := isMinimal_of_valuation_Δ_eq_one R W hΔ
  exact ⟨hΔ⟩


/-- Mathlib's chosen minimal model of a curve whose given equation already has unit discriminant
also has unit discriminant: the `choose` cannot pick a worse model. -/
theorem valuation_Δ_minimal_eq_one (W : WeierstrassCurve K) [hW : IsIntegral R W]
    (hΔ : IsDedekindDomain.HeightOneSpectrum.valuation K
      (IsDiscreteValuationRing.maximalIdeal R) W.Δ = 1) :
    IsDedekindDomain.HeightOneSpectrum.valuation K
      (IsDiscreteValuationRing.maximalIdeal R) (W.minimal R).Δ = 1 := by
  obtain ⟨C, hC⟩ := W.exists_isMinimal R
  have hmin : IsMinimal R (W.minimal R) := inferInstance
  have hint : IsIntegral R (W.minimal R) := inferInstance
  have hle : IsDedekindDomain.HeightOneSpectrum.valuation K
      (IsDiscreteValuationRing.maximalIdeal R) (W.minimal R).Δ ≤ 1 := by
    have := (valuation_Δ_aux R (W.minimal R)).2
    rwa [valuation_Δ_aux_eq_of_isIntegral] at this
  -- W itself is integral, reachable from W.minimal by the inverse change of variables
  set D := (W.exists_isMinimal R).choose with hD
  have hWm : W.minimal R = D • W := rfl
  have hback : D⁻¹ • W.minimal R = W := by rw [hWm, smul_smul, inv_mul_cancel, one_smul]
  have hge := hmin.val_Δ_maximal.2 (j := D⁻¹) (by show IsIntegral R (D⁻¹ • W.minimal R); rw [hback]; exact hW)
  have h1 : valuation_Δ_aux R ((D⁻¹) • W.minimal R) = ⟨1, le_rfl⟩ := by
    rw [hback]; ext; rw [valuation_Δ_aux_eq_of_isIntegral, hΔ]
  have h2 : valuation_Δ_aux R ((1 : VariableChange K) • W.minimal R) =
      ⟨IsDedekindDomain.HeightOneSpectrum.valuation K
        (IsDiscreteValuationRing.maximalIdeal R) (W.minimal R).Δ, hle⟩ := by
    rw [one_smul]; ext; rw [valuation_Δ_aux_eq_of_isIntegral]
  have key : valuation_Δ_aux R ((D⁻¹) • W.minimal R) ≤
      valuation_Δ_aux R ((1 : VariableChange K) • W.minimal R) := by
    by_contra hcon
    push_neg at hcon
    have := hge hcon.le
    exact absurd (lt_of_lt_of_le hcon this) (lt_irrefl _)
  rw [h1, h2] at key
  exact le_antisymm hle (by simpa using key)

end WeierstrassCurve
