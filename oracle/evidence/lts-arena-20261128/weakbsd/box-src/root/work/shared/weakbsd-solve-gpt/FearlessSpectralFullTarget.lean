import FearlessTwoSpectralTests
open FearlessUniversalCloseV3 FearlessUniversalFricke
open FearlessTwoSpectralTests FearlessAnalyticDivisionSeries
open Complex Filter Set Asymptotics
set_option maxHeartbeats 80000

theorem fearless_spectral_full_target :
    type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  intro E hE
  have hf : ∃ (c:ℝ) (ε:ℂ), 0<c ∧ ε≠0 ∧ FrickeLaw E c ε := by
    exact?
  obtain ⟨c,ε,hc,he,hf⟩ := hf
  obtain ⟨L,r,hL,hr,hp,hvan,hne⟩ := fricke_finite_jets E c hc ε he hf
  have hOrder : analyticOrderAt L 1 = r := by
    rw [(hL.1 1).meromorphicOrderAt_eq] at hr
    change (analyticOrderAt L 1).map (Nat.cast : ℕ → ℤ) =
      ((r:ℤ):WithTop ℤ) at hr
    rw [← ENat.map_natCast (Nat.cast : ℕ → ℤ) r,ENat.map_natCast_inj] at hr
    exact hr
  have hLower : lowerTest E L := by
    unfold lowerTest
    have hArithmetic :
        ¬ LSeriesSummable (FearlessDivisionZeta.coeff E.toAffine.Point)
          ((Module.finrank ℤ E.toAffine.Point:ℂ)+1) := by
      rw [FearlessDivisionZeta.elliptic_arithmetic_series]
      simp [add_comm]
    intro hAnalytic
    apply hArithmetic
    -- Required comparison: arithmetic quotient weights dominated by
    -- sampled inverse actual L-values at the lower critical exponent.
    apply summable_of_isBigO_nat hAnalytic.norm
    exact?
  have hUpper : upperTest E L := by
    unfold upperTest
    have hArithmetic :
        LSeriesSummable (FearlessDivisionZeta.coeff E.toAffine.Point)
          ((Module.finrank ℤ E.toAffine.Point:ℂ)+2) := by
      rw [FearlessDivisionZeta.elliptic_arithmetic_series]
      norm_num
      <;> linarith
    apply summable_of_isBigO_nat hArithmetic.norm
    -- Required comparison in the other direction.
    exact?
  exact close E L r hL hOrder hLower hUpper

#print axioms fearless_spectral_full_target
